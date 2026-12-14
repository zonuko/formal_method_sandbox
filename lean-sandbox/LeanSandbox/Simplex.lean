/-!
# 線形計画問題 (Linear Programming) のためのシンプレクス法

厳密な有理数 (`Rat`) 演算を用いた二段階シンプレクス法 (Two-Phase Simplex Method) の実装です。
各操作を純粋関数（`Array.ofFn` および構造的再帰）で構成しており、
`LeanSandbox/SimplexProof.lean` にて健全性（最適性・非有界性・実行不能性）を形式証明しています。

## 特徴
- **有理数による厳密計算**: 浮動小数点誤差が発生しないため、ピボット判定や最適値の誤差がありません。
- **一般形式の制約に対応**: `≤` (`le`), `≥` (`ge`), `=` (`eq`)、および負の右辺値 (`rhs < 0`) に対応しています。
- **最大化・最小化の両対応**: `maximize` / `minimize` を指定できます（変数はすべて非負 $x_j \ge 0$）。
- **二段階シンプレクス法**: 初期実行可能基底が自明でない場合でも、Phase 1 で実行可能解の探索・実行不能性の判定を行います。
- **Bland の規則 (Bland's rule)**: 退化による巡回 (cycling) を防ぐため、入る変数・出る変数の選択に最小添字規則を採用しています。
-/

namespace Simplex

/-- 制約式の不等号・等号の種類 -/
inductive Relation where
  | le -- ≤
  | ge -- ≥
  | eq -- =
  deriving Repr, BEq, DecidableEq

/-- 線形制約: `∑ coeffs[j] * x[j] (rel) rhs` -/
structure Constraint where
  coeffs : Array Rat
  rel : Relation
  rhs : Rat
  deriving Repr, BEq, DecidableEq

/-- 目的関数の最適化方向 -/
inductive ObjectiveSense where
  | maximize
  | minimize
  deriving Repr, BEq, DecidableEq

/--
線形計画問題の定義（すべての決定変数は非負 `x_j ≥ 0` とする）:
- `sense`: 最大化 / 最小化
- `objective`: 目的関数の係数ベクトル `c`
- `constraints`: 線形制約の配列
-/
structure LPProblem where
  sense : ObjectiveSense := .maximize
  objective : Array Rat
  constraints : Array Constraint
  deriving Repr, BEq, DecidableEq

/-- シンプレクス法の求解結果 -/
inductive SimplexResult where
  | optimal (solution : Array Rat) (objectiveValue : Rat)
  | unbounded
  | infeasible
  | maxIterationsExceeded
  deriving Repr, BEq, DecidableEq

/-- 有理数を読みやすい文字列に整形する -/
def formatRat (q : Rat) : String :=
  if q.den == 1 then
    s!"{q.num}"
  else
    s!"{q.num}/{q.den}"

instance : ToString SimplexResult where
  toString
    | .optimal sol val =>
      let solStr := String.intercalate ", " (sol.toList.map formatRat)
      s!"Optimal: value = {formatRat val}, x = [{solStr}]"
    | .unbounded => "Unbounded (目的関数は非有界)"
    | .infeasible => "Infeasible (実行可能解が存在しません)"
    | .maxIterationsExceeded => "MaxIterationsExceeded (最大反復回数に到達しました)"

/-! ## 内部タブロー構造とピボット操作 -/

/--
シンプレクス・タブロー。

各行は長さ `numVars + 1` の配列で、末尾の要素が右辺値 (RHS) を表す:
- `constraints[i]`: 制約式 `∑_{j} A_{i,j} v_j = b_i`（ただし `b_i ≥ 0`）
- `objRow`: 目的式 `z + ∑_{j} r_j v_j = z_0`
  - 基底変数 `b = basis[i]` については `objRow[b] = 0`、制約列は単位ベクトル `e_i` を維持する。
  - すべての `j < numVars` で `objRow[j] ≥ 0` なら最適解に到達。
  - 現在の基底解での目的関数値は `objRow[numVars]`。
-/
structure Tableau where
  numVars : Nat
  constraints : Array (Array Rat)
  objRow : Array Rat
  basis : Array Nat
  deriving Repr

/-- 行ベクトルを定数 `c` で割る -/
def scaleRow (row : Array Rat) (c : Rat) : Array Rat :=
  Array.ofFn fun (j : Fin row.size) => row[j] / c

/-- 行ベクトル操作: `row - factor * refRow` -/
def subScaledRow (row refRow : Array Rat) (factor : Rat) : Array Rat :=
  Array.ofFn fun (j : Fin row.size) => row[j] - factor * refRow.getD j.val 0

/--
タブローの `(pivotRow, pivotCol)` でピボット操作（掃き出し）を行う。
`pivotVal ≠ 0` を前提とする。
-/
def pivot (tab : Tableau) (pivotRow pivotCol : Nat) : Tableau :=
  let pRow := tab.constraints.getD pivotRow #[]
  let pivotVal := pRow.getD pivotCol 0
  let normRow := scaleRow pRow pivotVal
  let newConstraints := Array.ofFn fun (i : Fin tab.constraints.size) =>
    if i.val == pivotRow then
      normRow
    else
      let row := tab.constraints[i]
      subScaledRow row normRow (row.getD pivotCol 0)
  let newObjRow := subScaledRow tab.objRow normRow (tab.objRow.getD pivotCol 0)
  let newBasis := Array.ofFn fun (i : Fin tab.basis.size) =>
    if i.val == pivotRow then pivotCol else tab.basis[i]
  { tab with
    constraints := newConstraints
    objRow := newObjRow
    basis := newBasis }

/-- `findEnteringCol` の再帰補助関数（添字 `j` から `limit` 未満まで走査） -/
def findEnteringColAux (objRow : Array Rat) (j remaining : Nat) : Option Nat :=
  match remaining with
  | 0 => none
  | rem + 1 =>
    if objRow.getD j 0 < 0 then
      some j
    else
      findEnteringColAux objRow (j + 1) rem

/--
入る変数 (entering variable) を Bland の規則で選択する。
`objRow[j] < 0` となる最小の列インデックス `j < numVars` を返す。
存在しなければ最適解に到達している (`none`)。
-/
def findEnteringCol (tab : Tableau) : Option Nat :=
  findEnteringColAux tab.objRow 0 tab.numVars

/-- `findLeavingRow` の再帰補助関数 -/
def findLeavingRowAux
    (tab : Tableau) (pivotCol : Nat) (i remaining : Nat)
    (best : Option (Nat × Rat × Nat)) : Option Nat :=
  match remaining with
  | 0 => best.map (·.1)
  | rem + 1 =>
    let row := tab.constraints.getD i #[]
    let a := row.getD pivotCol 0
    let nextBest :=
      if a > 0 then
        let ratio := row.getD tab.numVars 0 / a
        let bVar := tab.basis.getD i 0
        match best with
        | none => some (i, ratio, bVar)
        | some (_, bestRatio, bestBasisVar) =>
          if ratio < bestRatio || (ratio == bestRatio && bVar < bestBasisVar) then
            some (i, ratio, bVar)
          else
            best
      else
        best
    findLeavingRowAux tab pivotCol (i + 1) rem nextBest

/--
出る変数 (leaving variable) を最小比テスト + Bland の規則で選択する。
- `constraints[i][pivotCol] > 0` の行の中から `rhs / a_ij` が最小の行を選ぶ。
- 比が等しい場合は、基底変数番号 `basis[i]` が最小の行を選ぶ（巡回防止）。
- 正の係数を持つ行が存在しなければ `none`（非有界）。
-/
def findLeavingRow (tab : Tableau) (pivotCol : Nat) : Option Nat :=
  findLeavingRowAux tab pivotCol 0 tab.constraints.size none

/-- タブロー反復の内部結果 -/
inductive LoopStatus where
  | optimal (tab : Tableau)
  | unbounded
  | maxIterationsExceeded

/-- シンプレクス法のメイン反復ループ -/
def simplexLoop (tab : Tableau) (maxIter : Nat) : LoopStatus :=
  match maxIter with
  | 0 =>
    match findEnteringCol tab with
    | none => .optimal tab
    | some _ => .maxIterationsExceeded
  | fuel + 1 =>
    match findEnteringCol tab with
    | none => .optimal tab
    | some pivotCol =>
      match findLeavingRow tab pivotCol with
      | none => .unbounded
      | some pivotRow =>
        simplexLoop (pivot tab pivotRow pivotCol) fuel

/-! ## 前処理・二段階シンプレクス法の構築 -/

/-- 右辺が負の制約に対して両辺に -1 を掛け、`rhs ≥ 0` に正規化する -/
def normalizeConstraint (n : Nat) (c : Constraint) : Constraint :=
  let padded := Array.ofFn (n := n) fun i => c.coeffs.getD i.val 0
  if c.rhs < 0 then
    let flippedRel := match c.rel with
      | .le => .ge
      | .ge => .le
      | .eq => .eq
    { coeffs := padded.map (- ·), rel := flippedRel, rhs := -c.rhs }
  else
    { coeffs := padded, rel := c.rel, rhs := c.rhs }

/-- 制約がスラック/サープラス変数を持つか -/
def hasSlack (rel : Relation) : Bool :=
  match rel with
  | .le => true
  | .ge => true
  | .eq => false

/-- 制約が人為変数を持つか -/
def hasArt (rel : Relation) : Bool :=
  match rel with
  | .le => false
  | .ge => true
  | .eq => true

/-- `0 .. k-1` 番目の制約のうちスラック/サープラス変数を持つものの個数 -/
def countSlackBefore (cs : Array Constraint) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    countSlackBefore cs k +
      if h : k < cs.size then (if hasSlack cs[k].rel then 1 else 0) else 0

/-- `0 .. k-1` 番目の制約のうち人為変数を持つものの個数 -/
def countArtBefore (cs : Array Constraint) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    countArtBefore cs k +
      if h : k < cs.size then (if hasArt cs[k].rel then 1 else 0) else 0

/-- 目的行から現在の基底変数の係数を掃き出す（`k` 個の行 `0 .. k-1` を順に処理） -/
def priceObjAux (rows : Array (Array Rat)) (basis : Array Nat) (objRow : Array Rat) : Nat → Array Rat
  | 0 => objRow
  | k + 1 =>
    let acc := priceObjAux rows basis objRow k
    let row := rows.getD k #[]
    let bVar := basis.getD k 0
    subScaledRow acc row (acc.getD bVar 0)

/-- 目的行からすべての基底変数の係数を掃き出す -/
def priceObj (rows : Array (Array Rat)) (basis : Array Nat) (objRow : Array Rat) : Array Rat :=
  priceObjAux rows basis objRow rows.size

/-- 初期タブローの構築情報 -/
structure InitialSetup where
  tableau : Tableau
  numDecisionVars : Nat
  numRealVars : Nat -- 決定変数 + スラック/サープラス変数の個数
  hasArtificial : Bool

/--
正規化された制約から初期タブローを構築する。
列の配置:
`[0 .. n-1]` 決定変数 | `[n .. numRealVars-1]` スラック/サープラス変数 |
`[numRealVars .. totalVars-1]` 人為変数 | `[totalVars]` RHS
-/
def buildInitialSetup (prob : LPProblem) : InitialSetup :=
  let n := prob.objective.size
  let normConstraints := prob.constraints.map (normalizeConstraint n)
  let numSlack := countSlackBefore normConstraints normConstraints.size
  let numArt := countArtBefore normConstraints normConstraints.size
  let numRealVars := n + numSlack
  let totalVars := numRealVars + numArt
  let hasArtFlag := numArt > 0

  let rows : Array (Array Rat) := Array.ofFn fun (i : Fin normConstraints.size) =>
    let c := normConstraints[i]
    let sCol := n + countSlackBefore normConstraints i.val
    let aCol := numRealVars + countArtBefore normConstraints i.val
    Array.ofFn fun (j : Fin (totalVars + 1)) =>
      if j.val == totalVars then
        c.rhs
      else if j.val < n then
        c.coeffs.getD j.val 0
      else
        match c.rel with
        | .le => if j.val == sCol then 1 else 0
        | .ge => if j.val == sCol then -1 else if j.val == aCol then 1 else 0
        | .eq => if j.val == aCol then 1 else 0

  let basis : Array Nat := Array.ofFn fun (i : Fin normConstraints.size) =>
    let c := normConstraints[i]
    match c.rel with
    | .le => n + countSlackBefore normConstraints i.val
    | .ge => numRealVars + countArtBefore normConstraints i.val
    | .eq => numRealVars + countArtBefore normConstraints i.val

  let rawObjRow : Array Rat :=
    if hasArtFlag then
      Array.ofFn fun (j : Fin (totalVars + 1)) =>
        if numRealVars ≤ j.val && j.val < totalVars then 1 else 0
    else
      let sign : Rat := match prob.sense with
        | .maximize => 1
        | .minimize => -1
      Array.ofFn fun (j : Fin (totalVars + 1)) =>
        if j.val < n then -(sign * prob.objective.getD j.val 0) else 0

  let objRow := priceObj rows basis rawObjRow

  { tableau := {
      numVars := totalVars
      constraints := rows
      objRow := objRow
      basis := basis
    }
    numDecisionVars := n
    numRealVars := numRealVars
    hasArtificial := hasArtFlag }

/-- 実変数列 `0 .. numRealVars-1` の中で非ゼロ係数を持つ最初の列を探す -/
def findNonZeroColAux (row : Array Rat) (j remaining : Nat) : Option Nat :=
  match remaining with
  | 0 => none
  | rem + 1 =>
    if row.getD j 0 != 0 then
      some j
    else
      findNonZeroColAux row (j + 1) rem

/-- タブローから指定行 `idx` を削除する（冗長な制約行の除去用） -/
def dropRow (tab : Tableau) (idx : Nat) : Tableau :=
  let newConstraints := Array.ofFn fun (i : Fin (tab.constraints.size - 1)) =>
    let src := if i.val < idx then i.val else i.val + 1
    tab.constraints.getD src #[]
  let newBasis := Array.ofFn fun (i : Fin (tab.basis.size - 1)) =>
    let src := if i.val < idx then i.val else i.val + 1
    tab.basis.getD src 0
  { tab with constraints := newConstraints, basis := newBasis }

/-- 基底に人為変数が残っている最初の行インデックスを探す -/
def findArtBasisRowAux (basis : Array Nat) (numRealVars : Nat) (i remaining : Nat) : Option Nat :=
  match remaining with
  | 0 => none
  | rem + 1 =>
    if basis.getD i 0 ≥ numRealVars then
      some i
    else
      findArtBasisRowAux basis numRealVars (i + 1) rem

/--
基底に残っている人為変数をすべて除去する。
- 実変数列に非ゼロ係数があればピボットして追い出す。
- 実変数列がすべて 0 の行は冗長行として削除する。
-/
def eliminateArtificials (tab : Tableau) (numRealVars : Nat) : Nat → Tableau
  | 0 => tab
  | fuel + 1 =>
    match findArtBasisRowAux tab.basis numRealVars 0 tab.basis.size with
    | none => tab
    | some i =>
      let row := tab.constraints.getD i #[]
      match findNonZeroColAux row 0 numRealVars with
      | some pCol => eliminateArtificials (pivot tab i pCol) numRealVars fuel
      | none => eliminateArtificials (dropRow tab i) numRealVars fuel

/-- タブローから人為変数の列を切り落とし、元の目的関数を設定する -/
def buildPhase2Tableau (tab : Tableau) (prob : LPProblem) (numRealVars : Nat) : Tableau :=
  let oldRhsIdx := tab.numVars
  let newRows : Array (Array Rat) := Array.ofFn fun (i : Fin tab.constraints.size) =>
    let oldRow := tab.constraints[i]
    Array.ofFn fun (j : Fin (numRealVars + 1)) =>
      if j.val == numRealVars then
        oldRow.getD oldRhsIdx 0
      else
        oldRow.getD j.val 0

  let sign : Rat := match prob.sense with
    | .maximize => 1
    | .minimize => -1
  let rawObjRow : Array Rat := Array.ofFn fun (j : Fin (numRealVars + 1)) =>
    if j.val < prob.objective.size then -(sign * prob.objective.getD j.val 0) else 0
  let objRow := priceObj newRows tab.basis rawObjRow

  { numVars := numRealVars
    constraints := newRows
    objRow := objRow
    basis := tab.basis }

/--
Phase 1 の最適タブローから人為変数を取り除き、Phase 2 の初期タブローを構築する。
-/
def transitionToPhase2
    (tab : Tableau) (prob : LPProblem) (numRealVars : Nat) : Tableau :=
  let cleaned := eliminateArtificials tab numRealVars tab.basis.size
  buildPhase2Tableau cleaned prob numRealVars

/-- 基底の中から変数 `j` に対応する右辺値を取り出す（非基底なら 0） -/
def lookupBasicValAux (tab : Tableau) (j i remaining : Nat) : Rat :=
  match remaining with
  | 0 => 0
  | rem + 1 =>
    if tab.basis.getD i 0 == j then
      (tab.constraints.getD i #[]).getD tab.numVars 0
    else
      lookupBasicValAux tab j (i + 1) rem

/-- 現在のタブローの基底解における変数 `j` の値 -/
def basicSolution (tab : Tableau) (j : Nat) : Rat :=
  lookupBasicValAux tab j 0 tab.basis.size

/-- 最適タブローから決定変数の解ベクトルと目的関数値を抽出する -/
def extractSolution
    (tab : Tableau) (numDecisionVars : Nat) (sense : ObjectiveSense) : SimplexResult :=
  let sol := Array.ofFn (n := numDecisionVars) fun j => basicSolution tab j.val
  let rawVal := tab.objRow.getD tab.numVars 0
  let objVal := match sense with
    | .maximize => rawVal
    | .minimize => -rawVal
  .optimal sol objVal

/-! ## 公開 API -/

/--
線形計画問題を二段階シンプレクス法で解く。

- `prob`: 解くべき線形計画問題
- `maxIter`: 各フェーズの最大ピボット反復回数（デフォルト: 10000）
-/
def solve (prob : LPProblem) (maxIter : Nat := 10000) : SimplexResult :=
  let setup := buildInitialSetup prob
  if setup.hasArtificial then
    -- Phase 1: 実行可能基底解の探索
    match simplexLoop setup.tableau maxIter with
    | .maxIterationsExceeded => .maxIterationsExceeded
    | .unbounded => .infeasible -- w ≤ 0 なので理論上発生しない
    | .optimal p1Tab =>
      let p1ObjVal := p1Tab.objRow.getD p1Tab.numVars 0
      if p1ObjVal < 0 then
        .infeasible
      else
        -- Phase 2: 元の目的関数の最適化
        let p2Tab := transitionToPhase2 p1Tab prob setup.numRealVars
        match simplexLoop p2Tab maxIter with
        | .maxIterationsExceeded => .maxIterationsExceeded
        | .unbounded => .unbounded
        | .optimal p2Opt => extractSolution p2Opt setup.numDecisionVars prob.sense
  else
    -- Phase 1 不要な標準形（すべての制約が正規化後に ≤）
    match simplexLoop setup.tableau maxIter with
    | .maxIterationsExceeded => .maxIterationsExceeded
    | .unbounded => .unbounded
    | .optimal optTab => extractSolution optTab setup.numDecisionVars prob.sense

/-! ## 解の検算用ユーティリティ -/

/-- 目的関数値 `c · x` を計算する -/
def evalObjective (prob : LPProblem) (x : Array Rat) : Rat := Id.run do
  let mut total : Rat := 0
  for j in [0:prob.objective.size] do
    total := total + prob.objective[j]! * x.getD j 0
  return total

/-- 解 `x` が非負条件とすべての制約条件を満たすか検証する -/
def isFeasible (prob : LPProblem) (x : Array Rat) : Bool := Id.run do
  if x.size != prob.objective.size then
    return false
  for v in x do
    if v < 0 then
      return false
  for c in prob.constraints do
    let mut lhs : Rat := 0
    for j in [0:c.coeffs.size] do
      lhs := lhs + c.coeffs[j]! * x.getD j 0
    let ok := match c.rel with
      | .le => lhs <= c.rhs
      | .ge => lhs >= c.rhs
      | .eq => lhs == c.rhs
    if !ok then
      return false
  return true

/-! ## 動作確認とテストケース -/

section Examples

/--
例1: 基本的な2変数最大化問題（生産計画問題）
  max  3 x₁ + 2 x₂
  s.t.   x₁ +   x₂ ≤ 4
       2 x₁ +   x₂ ≤ 5
       x₁, x₂ ≥ 0
最適解: x₁ = 1, x₂ = 3, 最適値 = 9
-/
def example1 : LPProblem := {
  sense := .maximize
  objective := #[3, 2]
  constraints := #[
    { coeffs := #[1, 1], rel := .le, rhs := 4 },
    { coeffs := #[2, 1], rel := .le, rhs := 5 }
  ]
}

/--
例2: 3変数最大化問題
  max  5 x₁ + 4 x₂ + 3 x₃
  s.t. 2 x₁ + 3 x₂ +   x₃ ≤ 5
       4 x₁ +   x₂ + 2 x₃ ≤ 11
       3 x₁ + 4 x₂ + 2 x₃ ≤ 8
       x₁, x₂, x₃ ≥ 0
最適解: x₁ = 2, x₂ = 0, x₃ = 1, 最適値 = 13
-/
def example2 : LPProblem := {
  sense := .maximize
  objective := #[5, 4, 3]
  constraints := #[
    { coeffs := #[2, 3, 1], rel := .le, rhs := 5 },
    { coeffs := #[4, 1, 2], rel := .le, rhs := 11 },
    { coeffs := #[3, 4, 2], rel := .le, rhs := 8 }
  ]
}

/--
例3: 二段階シンプレクス法が必要な最小化問題（`≥` と `=` 制約を含む）
  min  2 x₁ + 3 x₂
  s.t.   x₁ +   x₂ ≥ 4
       2 x₁ +   x₂ = 6
       x₁, x₂ ≥ 0
最適解: x₁ = 2, x₂ = 2, 最適値 = 10
-/
def example3 : LPProblem := {
  sense := .minimize
  objective := #[2, 3]
  constraints := #[
    { coeffs := #[1, 1], rel := .ge, rhs := 4 },
    { coeffs := #[2, 1], rel := .eq, rhs := 6 }
  ]
}

/--
例4: 負の右辺を含む最小化問題
  min  x₁ + 2 x₂
  s.t. -x₁ - 2 x₂ ≤ -3   (つまり x₁ + 2 x₂ ≥ 3)
        3 x₁ + x₂ ≥ 4
        x₁, x₂ ≥ 0
最適値 = 3
-/
def example4 : LPProblem := {
  sense := .minimize
  objective := #[1, 2]
  constraints := #[
    { coeffs := #[-1, -2], rel := .le, rhs := -3 },
    { coeffs := #[3, 1], rel := .ge, rhs := 4 }
  ]
}

/--
例5: 非有界 (Unbounded) 問題
  max  2 x₁ + x₂
  s.t.   x₁ - x₂ ≤ 1
       x₁, x₂ ≥ 0
-/
def example5 : LPProblem := {
  sense := .maximize
  objective := #[2, 1]
  constraints := #[
    { coeffs := #[1, -1], rel := .le, rhs := 1 }
  ]
}

/--
例6: 実行不可能 (Infeasible) 問題
  max  x₁ + x₂
  s.t. x₁ + x₂ ≤ 2
       x₁ + x₂ ≥ 5
       x₁, x₂ ≥ 0
-/
def example6 : LPProblem := {
  sense := .maximize
  objective := #[1, 1]
  constraints := #[
    { coeffs := #[1, 1], rel := .le, rhs := 2 },
    { coeffs := #[1, 1], rel := .ge, rhs := 5 }
  ]
}

/--
例7: 退化 (Degenerate) ケース（Beale の巡回問題として知られる古典例）
Bland の規則により巡回せず最適解に到達することを確認する。
  max  (3/4) x₁ - 20 x₂ + (1/2) x₃ - 6 x₄
  s.t. (1/4) x₁ -  8 x₂ -       x₃ + 9 x₄ ≤ 0
       (1/2) x₁ - 12 x₂ - (1/2) x₃ + 3 x₄ ≤ 0
                                x₃        ≤ 1
       x₁, x₂, x₃, x₄ ≥ 0
最適解: x₁ = 1, x₂ = 0, x₃ = 1, x₄ = 0, 最適値 = 5/4
-/
def example7 : LPProblem := {
  sense := .maximize
  objective := #[(3 : Rat) / 4, -20, (1 : Rat) / 2, -6]
  constraints := #[
    { coeffs := #[(1 : Rat) / 4, -8, -1, 9], rel := .le, rhs := 0 },
    { coeffs := #[(1 : Rat) / 2, -12, -(1 : Rat) / 2, 3], rel := .le, rhs := 0 },
    { coeffs := #[0, 0, 1, 0], rel := .le, rhs := 1 }
  ]
}

/--
例8: 冗長な等式制約（Phase 1 終了時に人為変数が 0 のまま基底に残るケース）
  max  x₁ + 2 x₂
  s.t. x₁ + x₂ = 3
       2 x₁ + 2 x₂ = 6
       x₁, x₂ ≥ 0
最適解: x₁ = 0, x₂ = 3, 最適値 = 6
-/
def example8 : LPProblem := {
  sense := .maximize
  objective := #[1, 2]
  constraints := #[
    { coeffs := #[1, 1], rel := .eq, rhs := 3 },
    { coeffs := #[2, 2], rel := .eq, rhs := 6 }
  ]
}

/--
例9: 解も目的関数値も分数になる2変数最大化問題（有理数演算の厳密性確認）
  max  3 x₁ + 5 x₂
  s.t. 2 x₁ +   x₂ ≤ 5
         x₁ + 3 x₂ ≤ 6
       x₁, x₂ ≥ 0
最適解: x₁ = 9/5, x₂ = 7/5, 最適値 = 62/5
-/
def example9 : LPProblem := {
  sense := .maximize
  objective := #[3, 5]
  constraints := #[
    { coeffs := #[2, 1], rel := .le, rhs := 5 },
    { coeffs := #[1, 3], rel := .le, rhs := 6 }
  ]
}

#eval s!"Example 1: {solve example1}"
#eval s!"Example 2: {solve example2}"
#eval s!"Example 3: {solve example3}"
#eval s!"Example 4: {solve example4}"
#eval s!"Example 5: {solve example5}"
#eval s!"Example 6: {solve example6}"
#eval s!"Example 7: {solve example7}"
#eval s!"Example 8: {solve example8}"
#eval s!"Example 9: {solve example9}"

-- アサーションによる動作検証
#guard solve example1 == .optimal #[1, 3] 9
#guard solve example2 == .optimal #[2, 0, 1] 13
#guard solve example3 == .optimal #[2, 2] 10
#guard
  match solve example4 with
  | .optimal sol val => isFeasible example4 sol && val == 3 && evalObjective example4 sol == 3
  | _ => false
#guard solve example5 == .unbounded
#guard solve example6 == .infeasible
#guard solve example7 == .optimal #[1, 0, 1, 0] ((5 : Rat) / 4)
#guard solve example8 == .optimal #[0, 3] 6
#guard solve example9 == .optimal #[(9 : Rat) / 5, (7 : Rat) / 5] ((62 : Rat) / 5)

end Examples

end Simplex
