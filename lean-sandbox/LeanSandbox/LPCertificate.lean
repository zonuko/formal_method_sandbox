import LeanSandbox.Farkas

/-!
# 証明書検証 (Certifying Algorithm / Result Checking) による線形計画検証器

このモジュールでは、形式検証の 3 つ目の主要アプローチである
**証明書検証 (Certifying Algorithm / Result Checking)** を実装します。

## 3 つの形式検証アプローチの対比
1. **事後検証 (Extrinsic Verification)** — `Simplex.lean` + `SimplexProof.lean` (~3,200 行)
   - ソルバー実装全体に対して、ループ不変条件やピボット保存性をすべて手作業で証明する。
2. **構成的証明 (Correct-by-Construction)** — `Farkas.lean` (~1,600 行)
   - 証明そのものを実行可能なアルゴリズム（Fourier–Motzkin 消去）として構成する。
3. **証明書検証 (Certifying Algorithm)** — **本ファイル**
   - **未検証の高速・命令型ソルバー**に「答え＋数学的証明書 (`LPCert`)」を出させ、
     **ごく小さな検証器 (`verifyCert`) だけを形式証明する**。
   - ソルバー本体は信頼計算基盤 (TCB: Trusted Computing Base) から完全に追い出されるため、
     ソルバーにバグがあっても「誤った解に証明を与える」ことは数学的に起こり得ない。

## 構成
1. **TCB (検証対象)**: 証明書型 `LPCert` と証明生成検証器 `verifyCert`（+ `Bool` チェッカー `checkCert`）
2. **Untrusted (未検証)**: 命令型二段階シンプレクス法 `untrustedSimplexCert`（証明 0 行）
3. **結合**: `solveWithCert`（未検証ソルバーの出力を検証器に通して `LPSolution` を得る）
4. **検証デモ**: 正常ケース・退化ケース・故意に壊した偽証明書が拒否されることの確認
-/

namespace LPCertificate

open Simplex Farkas

/-! ## 1. 信頼計算基盤 (TCB): 証明書データ型と極小の形式検証器 -/

/--
外部ソルバーや未検証アルゴリズムが出力する **純粋データの証明書** (`Prop` を含まない)。
`max cᵀx  s.t.  Ax ≤ b, x ≥ 0` に対する 3 種類の答えと証拠を保持する。
-/
inductive LPCert (m n : Nat) : Type where
  /-- 最適性証明書: 主解 `x` と双対解 `y`（`cᵀx = bᵀy` で大域的最適性を保証） -/
  | optimal (x : Fin n → Rat) (y : Fin m → Rat)
  /-- 実行不能性証明書: Farkas ベクトル `y`（`y ≥ 0, Aᵀy ≥ 0, bᵀy < 0`） -/
  | infeasible (y : Fin m → Rat)
  /-- 非有界性証明書: 実行可能点 `x0` と改善半直線 `d`（`d ≥ 0, Ad ≤ 0, cᵀd > 0`） -/
  | unbounded (x0 : Fin n → Rat) (d : Fin n → Rat)

/-! ### `Fin` 上の全称量化に対する決定可能性 (`Decidable`) -/

/-- `∀ i : Fin k, P i` の計算可能な決定手続き -/
def decForallFinAux {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)] :
    (k : Nat) → (hk : k ≤ n) → Decidable (∀ i : Fin n, i.val < k → P i)
  | 0, _ => isTrue (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | k + 1, hk =>
    match decForallFinAux P k (Nat.le_of_lt hk) with
    | isFalse hnot =>
      isFalse (fun hall => hnot (fun i hi => hall i (Nat.lt_succ_of_lt hi)))
    | isTrue hprev =>
      match inferInstanceAs (Decidable (P ⟨k, hk⟩)) with
      | isFalse hk_false =>
        isFalse (fun hall => hk_false (hall ⟨k, hk⟩ (Nat.lt_succ_self k)))
      | isTrue hk_true =>
        isTrue fun i hi => by
          by_cases heq : i.val = k
          · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
            rw [hfin]; exact hk_true
          · exact hprev i (by omega)

instance instDecidableForallFin {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)] :
    Decidable (∀ i : Fin n, P i) :=
  match decForallFinAux P n (Nat.le_refl n) with
  | isTrue h => isTrue (fun i => h i i.isLt)
  | isFalse h => isFalse (fun hall => h (fun i _ => hall i))

/-! ### 3 種類の証明書の健全性補題（ここだけが数学的証明の核心！） -/

/-- **最適性証明書の健全性**: 主実行可能・双対実行可能・強双対性があれば大域的最適 -/
theorem cert_optimal_sound {m n : Nat}
    {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat}
    {x : Fin n → Rat} {y : Fin m → Rat}
    (hy : IsDualFeasible A c y) (hstrong : dotFin c x = dotFin b y) :
    ∀ x', IsPrimalFeasible A b x' → dotFin c x' ≤ dotFin c x := by
  intro x' hx'
  rw [hstrong]
  exact weak_duality hx' hy

/-- **実行不能性証明書の健全性**: `y ≥ 0, Aᵀy ≥ 0, bᵀy < 0` なら主実行可能解は存在しない -/
theorem cert_infeasible_sound {m n : Nat}
    {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {y : Fin m → Rat}
    (hy_nn : ∀ i : Fin m, 0 ≤ y i)
    (hy_AT : ∀ j : Fin n, 0 ≤ sumFin (fun i => y i * A i j))
    (hy_b : dotFin b y < 0) :
    ∀ x, ¬ IsPrimalFeasible A b x := by
  intro x ⟨hx_nn, hAx⟩
  -- 0 ≤ ∑_j (∑_i y_i A_{ij}) x_j
  have h1 : 0 ≤ sumFin (fun j => sumFin (fun i => y i * A i j) * x j) :=
    sumFin_nonneg (fun j => Rat.mul_nonneg (hy_AT j) (hx_nn j))
  -- ∑_j (∑_i y_i A_{ij}) x_j = ∑_i y_i (A_i · x)
  have h2 : sumFin (fun j => sumFin (fun i => y i * A i j) * x j) =
      sumFin (fun i => y i * dotFin (A i) x) := by
    have hL : (fun j => sumFin (fun i => y i * A i j) * x j) =
        fun j => sumFin (fun i => y i * (A i j * x j)) := by
      funext j; rw [← sumFin_mul_right]; apply sumFin_congr; intro i; grind
    have hR : (fun i => y i * dotFin (A i) x) =
        fun i => sumFin (fun j => y i * (A i j * x j)) := by
      funext i; unfold dotFin; rw [← sumFin_mul_left]
    rw [hL, hR, sumFin_comm]
  -- ∑_i y_i (A_i · x) ≤ ∑_i y_i b_i = bᵀy
  have h3 : sumFin (fun i => y i * dotFin (A i) x) ≤ dotFin b y := by
    rw [dotFin_comm]
    exact sumFin_le_sumFin (fun i => Rat.mul_le_mul_of_nonneg_left (hAx i) (hy_nn i))
  have h0_le_by : 0 ≤ dotFin b y := Rat.le_trans h1 (by rw [h2]; exact h3)
  exact rat_lt_irrefl (rat_lt_of_le_of_lt h0_le_by hy_b)

/-- **非有界性証明書の健全性**: 実行可能点 `x0` と半直線 `d` から任意の上界 `M` を超える解を構成 -/
theorem cert_unbounded_sound {m n : Nat}
    {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat}
    {x0 d : Fin n → Rat}
    (hx0 : IsPrimalFeasible A b x0)
    (hd_nn : ∀ j : Fin n, 0 ≤ d j)
    (hAd : ∀ i : Fin m, dotFin (A i) d ≤ 0)
    (hcd : 0 < dotFin c d) :
    ∀ M : Rat, ∃ x, IsPrimalFeasible A b x ∧ M < dotFin c x := by
  intro M
  let z0 := dotFin c x0
  let cd := dotFin c d
  let t : Rat := (if M < z0 then 0 else (M - z0) / cd) + 1
  have ht_nn : 0 ≤ t := by
    have hbase : 0 ≤ (if M < z0 then (0 : Rat) else (M - z0) / cd) := by
      by_cases hMz : M < z0
      · simp only [hMz, ↓reduceIte]; exact Rat.le_refl
      · simp only [hMz, ↓reduceIte]
        exact rat_div_nonneg (rat_sub_nonneg.mpr (rat_le_of_not_lt hMz)) hcd
    exact rat_add_nonneg hbase (by decide)
  refine ⟨fun j => x0 j + t * d j, ?_, ?_⟩
  · refine ⟨fun j => rat_add_nonneg (hx0.1 j) (Rat.mul_nonneg ht_nn (hd_nn j)), fun i => ?_⟩
    rw [dotFin_add_right, dotFin_scale_right]
    have hprod : t * dotFin (A i) d ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left (hAd i) ht_nn
      rw [Rat.mul_zero] at this; exact this
    have := rat_add_le_add (hx0.2 i) hprod
    rw [Rat.add_zero] at this; exact this
  · rw [dotFin_add_right, dotFin_scale_right]
    change M < z0 + t * cd
    by_cases hMz : M < z0
    · have ht1 : t = 1 := by simp only [t, hMz, ↓reduceIte, Rat.zero_add]
      rw [ht1, Rat.one_mul]
      have h1 := rat_add_lt_add_left (c := z0) hcd
      rw [Rat.add_zero] at h1
      exact rat_lt_trans hMz h1
    · have ht2 : t = (M - z0) / cd + 1 := by simp only [t, hMz, ↓reduceIte]
      rw [ht2, Rat.add_mul, Rat.one_mul, rat_div_mul_cancel (rat_ne_of_gt hcd)]
      have hsimp : z0 + ((M - z0) + cd) = M + cd := by grind
      rw [hsimp]
      have h1 := rat_add_lt_add_left (c := M) hcd
      rw [Rat.add_zero] at h1; exact h1

/-! ### 証明生成検証器 `verifyCert` (Proof-Producing Validator) -/

/--
**形式証明付き LP 証明書検証器 (`verifyCert`)**。

任意の未検証ソルバー・外部ツール・手計算から受け取った証明書 `cert : LPCert m n` を
多項式時間で検算し、すべての不等式・等式が成立すれば
**Lean カーネルが保証する完全な証明オブジェクト `LPSolution A b c`** を返す。
条件を 1 つでも満たさなければ `none` を返して拒否する。
-/
def verifyCert {m n : Nat}
    (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat)
    (cert : LPCert m n) : Option (LPSolution A b c) :=
  match cert with
  | .optimal x y =>
    if hx_nn : ∀ j : Fin n, 0 ≤ x j then
      if hx_Ax : ∀ i : Fin m, dotFin (A i) x ≤ b i then
        if hy_nn : ∀ i : Fin m, 0 ≤ y i then
          if hy_AT : ∀ j : Fin n, c j ≤ sumFin (fun i => y i * A i j) then
            if hstrong : dotFin c x = dotFin b y then
              let hx : IsPrimalFeasible A b x := ⟨hx_nn, hx_Ax⟩
              let hy : IsDualFeasible A c y := ⟨hy_nn, hy_AT⟩
              some (.optimal x y hx (cert_optimal_sound hy hstrong) hy hstrong)
            else none
          else none
        else none
      else none
    else none
  | .infeasible y =>
    if hy_nn : ∀ i : Fin m, 0 ≤ y i then
      if hy_AT : ∀ j : Fin n, 0 ≤ sumFin (fun i => y i * A i j) then
        if hy_b : dotFin b y < 0 then
          some (.infeasible y (cert_infeasible_sound hy_nn hy_AT hy_b))
        else none
      else none
    else none
  | .unbounded x0 d =>
    if hx_nn : ∀ j : Fin n, 0 ≤ x0 j then
      if hx_Ax : ∀ i : Fin m, dotFin (A i) x0 ≤ b i then
        if hd_nn : ∀ j : Fin n, 0 ≤ d j then
          if hAd : ∀ i : Fin m, dotFin (A i) d ≤ 0 then
            if hcd : 0 < dotFin c d then
              let hx0 : IsPrimalFeasible A b x0 := ⟨hx_nn, hx_Ax⟩
              some (.unbounded x0 d hx0 (cert_unbounded_sound hx0 hd_nn hAd hcd))
            else none
          else none
        else none
      else none
    else none

/--
`Bool` 版の簡易チェッカー（外部との連携やテストで成否だけ見たいとき用）。
`checkCert A b c cert = true` ならば `verifyCert` は必ず `some _` を返し、
その中に完全な数学的証明が入っている。
-/
def checkCert {m n : Nat}
    (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat)
    (cert : LPCert m n) : Bool :=
  (verifyCert A b c cert).isSome

/-- `checkCert` が `true` を返せば、必ず正当な `LPSolution` が存在する -/
theorem checkCert_sound {m n : Nat}
    {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat}
    {cert : LPCert m n} (h : checkCert A b c cert = true) :
    Nonempty (LPSolution A b c) := by
  unfold checkCert at h
  cases hv : verifyCert A b c cert with
  | none => rw [hv] at h; contradiction
  | some sol => exact ⟨sol⟩


/-! ## 2. 未検証ソルバー (Untrusted): 証明ゼロの命令型シンプレクス法

ここから下は **一切の形式証明を行わない**。
`Id.run do`、`mut`、`for`、`Array.set!` などの命令的スタイルで自由に書き、
最適タブロー／Phase 1 タブローのスラック変数列から証明書 `LPCert` を抽出する。

**ポイント**:
- 元の制約 `A_i x + s_i = b_i` のスラック変数列 `s_0, ..., s_{m-1}` をそのまま保持すると、
  - Phase 1 終了時（`w_0 < 0`）の `objRow[n + i]` がそのまま **Farkas 証明書 `y`**
  - Phase 2 終了時の `objRow[n + i]` がそのまま **双対最適解 `y`**
  - Phase 2 非有界時の基底解と入る列 `p` の符号反転がそのまま **半直線 `(x0, d)`**
  として直接読み取れる。
-/

section UntrustedSolver

private structure ImpTableau where
  numVars : Nat
  rows : Array (Array Rat)
  obj : Array Rat
  basis : Array Nat

private def impPivot (tab : ImpTableau) (pRow pCol : Nat) : ImpTableau := Id.run do
  let mut rows := tab.rows
  let mut obj := tab.obj
  let mut basis := tab.basis
  let pv := rows[pRow]![pCol]!
  let mut normRow := rows[pRow]!
  for j in [0:normRow.size] do
    normRow := normRow.set! j (normRow[j]! / pv)
  rows := rows.set! pRow normRow
  for i in [0:rows.size] do
    if i != pRow then
      let mut r := rows[i]!
      let factor := r[pCol]!
      if factor != 0 then
        for j in [0:r.size] do
          r := r.set! j (r[j]! - factor * normRow[j]!)
        rows := rows.set! i r
  let objFactor := obj[pCol]!
  if objFactor != 0 then
    for j in [0:obj.size] do
      obj := obj.set! j (obj[j]! - objFactor * normRow[j]!)
  basis := basis.set! pRow pCol
  return { tab with rows := rows, obj := obj, basis := basis }

private inductive ImpLoopOutcome where
  | optimal (tab : ImpTableau)
  | unbounded (tab : ImpTableau) (enteringCol : Nat)
  | maxIter

private def impSimplexLoop (initTab : ImpTableau) (maxIter : Nat) : ImpLoopOutcome := Id.run do
  let mut tab := initTab
  for _ in [0:maxIter] do
    -- Bland の規則: 目的行係数が負の最小列を選ぶ
    let mut enterOpt : Option Nat := none
    for j in [0:tab.numVars] do
      if enterOpt.isNone && tab.obj[j]! < 0 then
        enterOpt := some j
    match enterOpt with
    | none => return .optimal tab
    | some pCol =>
      -- Bland の規則: 最小比（同率なら基底変数番号が最小）の行を選ぶ
      let mut best : Option (Nat × Rat × Nat) := none
      for i in [0:tab.rows.size] do
        let a := tab.rows[i]![pCol]!
        if a > 0 then
          let ratio := tab.rows[i]![tab.numVars]! / a
          let bVar := tab.basis[i]!
          match best with
          | none => best := some (i, ratio, bVar)
          | some (_, bRatio, bVarBest) =>
            if ratio < bRatio || (ratio == bRatio && bVar < bVarBest) then
              best := some (i, ratio, bVar)
      match best with
      | none => return .unbounded tab pCol
      | some (pRow, _, _) =>
        tab := impPivot tab pRow pCol
  return .maxIter

private def impBasicVal (tab : ImpTableau) (varIdx : Nat) : Rat := Id.run do
  for i in [0:tab.basis.size] do
    if tab.basis[i]! == varIdx then
      return tab.rows[i]![tab.numVars]!
  return 0

private def impPriceObj (rows : Array (Array Rat)) (basis : Array Nat) (rawObj : Array Rat) : Array Rat := Id.run do
  let mut obj := rawObj
  for i in [0:rows.size] do
    let bVar := basis[i]!
    let coeff := obj[bVar]!
    if coeff != 0 then
      let r := rows[i]!
      for j in [0:obj.size] do
        obj := obj.set! j (obj[j]! - coeff * r[j]!)
  return obj

/--
**未検証の命令型二段階シンプレクス法**。
`max cᵀx  s.t.  Ax ≤ b, x ≥ 0` を解き、証明書 `LPCert m n` を返す。
この関数の内部実装は一切形式証明されていない。
-/
def untrustedSimplexCert {m n : Nat}
    (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat)
    (maxIter : Nat := 10000) : Option (LPCert m n) := Id.run do
  -- b_i < 0 の行には人為変数を導入する
  let mut artRowMap : Array (Option Nat) := Array.replicate m none
  let mut numArt : Nat := 0
  for i in [0:m] do
    if h : i < m then
      if b ⟨i, h⟩ < 0 then
        artRowMap := artRowMap.set! i (some numArt)
        numArt := numArt + 1
  let numReal := n + m
  let totalVars := numReal + numArt

  -- 初期タブロー構築:
  -- 列 [0..n-1]: 決定変数 x
  -- 列 [n..n+m-1]: スラック変数 s (常に元の制約 A_i x + s_i = b_i に対応)
  -- 列 [n+m..totalVars-1]: 人為変数 a
  -- 列 [totalVars]: RHS
  let mut rows : Array (Array Rat) := #[]
  let mut basis : Array Nat := #[]
  for i in [0:m] do
    if hi : i < m then
      let bi := b ⟨i, hi⟩
      let mut row := Array.replicate (totalVars + 1) (0 : Rat)
      match artRowMap[i]! with
      | none =>
        -- b_i ≥ 0: A_i x + s_i = b_i（基底: s_i）
        for j in [0:n] do
          if hj : j < n then
            row := row.set! j (A ⟨i, hi⟩ ⟨j, hj⟩)
        row := row.set! (n + i) 1
        row := row.set! totalVars bi
        rows := rows.push row
        basis := basis.push (n + i)
      | some aIdx =>
        -- b_i < 0: -A_i x - s_i + a_k = -b_i（基底: a_k）
        for j in [0:n] do
          if hj : j < n then
            row := row.set! j (-(A ⟨i, hi⟩ ⟨j, hj⟩))
        row := row.set! (n + i) (-1)
        row := row.set! (numReal + aIdx) 1
        row := row.set! totalVars (-bi)
        rows := rows.push row
        basis := basis.push (numReal + aIdx)

  -- Phase 1（人為変数がある場合）
  let mut phase2Tab : ImpTableau := { numVars := numReal, rows := rows, obj := #[], basis := basis }
  if numArt > 0 then
    let mut rawObj1 := Array.replicate (totalVars + 1) (0 : Rat)
    for k in [0:numArt] do
      rawObj1 := rawObj1.set! (numReal + k) 1
    let obj1 := impPriceObj rows basis rawObj1
    let p1Init : ImpTableau := { numVars := totalVars, rows := rows, obj := obj1, basis := basis }
    match impSimplexLoop p1Init maxIter with
    | .maxIter => return none
    | .unbounded _ _ => return none
    | .optimal p1Opt =>
      if p1Opt.obj[totalVars]! < 0 then
        -- 実行不能: スラック列の被約費用がそのまま Farkas 証明書 y になる！
        let y : Fin m → Rat := fun i => p1Opt.obj[n + i.val]!
        return some (.infeasible y)
      -- 基底に残った人為変数を除去（実変数列とピボット、または冗長行を削除）
      let mut cleaned := p1Opt
      for _ in [0:m] do
        let mut artRowOpt : Option Nat := none
        for r in [0:cleaned.basis.size] do
          if artRowOpt.isNone && cleaned.basis[r]! ≥ numReal then
            artRowOpt := some r
        match artRowOpt with
        | none => pure ()
        | some r =>
          let mut pivotColOpt : Option Nat := none
          for j in [0:numReal] do
            if pivotColOpt.isNone && cleaned.rows[r]![j]! != 0 then
              pivotColOpt := some j
          match pivotColOpt with
          | some pCol =>
            cleaned := impPivot cleaned r pCol
          | none =>
            -- 冗長行を削除
            let mut newRows : Array (Array Rat) := #[]
            let mut newBasis : Array Nat := #[]
            for idx in [0:cleaned.rows.size] do
              if idx != r then
                newRows := newRows.push cleaned.rows[idx]!
                newBasis := newBasis.push cleaned.basis[idx]!
            cleaned := { cleaned with rows := newRows, basis := newBasis }
      -- 人為変数列を切り落として Phase 2 タブローを構築
      let mut p2Rows : Array (Array Rat) := #[]
      for r in [0:cleaned.rows.size] do
        let oldRow := cleaned.rows[r]!
        let mut newRow := Array.replicate (numReal + 1) (0 : Rat)
        for j in [0:numReal] do
          newRow := newRow.set! j oldRow[j]!
        newRow := newRow.set! numReal oldRow[totalVars]!
        p2Rows := p2Rows.push newRow
      let mut rawObj2 := Array.replicate (numReal + 1) (0 : Rat)
      for j in [0:n] do
        if hj : j < n then
          rawObj2 := rawObj2.set! j (-(c ⟨j, hj⟩))
      let obj2 := impPriceObj p2Rows cleaned.basis rawObj2
      phase2Tab := { numVars := numReal, rows := p2Rows, obj := obj2, basis := cleaned.basis }
  else
    let mut rawObj2 := Array.replicate (numReal + 1) (0 : Rat)
    for j in [0:n] do
      if hj : j < n then
        rawObj2 := rawObj2.set! j (-(c ⟨j, hj⟩))
    let obj2 := impPriceObj rows basis rawObj2
    phase2Tab := { numVars := numReal, rows := rows, obj := obj2, basis := basis }

  -- Phase 2: 元の目的関数の最大化
  match impSimplexLoop phase2Tab maxIter with
  | .maxIter => return none
  | .optimal p2Opt =>
    -- 最適解 x と双対最適解 y（スラック列の被約費用）を抽出！
    let x : Fin n → Rat := fun j => impBasicVal p2Opt j.val
    let y : Fin m → Rat := fun i => p2Opt.obj[n + i.val]!
    return some (.optimal x y)
  | .unbounded p2Tab pCol =>
    -- 非有界: 現在の基底解 x0 と、入る列 pCol に対する改善方向 d を抽出！
    let x0 : Fin n → Rat := fun j => impBasicVal p2Tab j.val
    let d : Fin n → Rat := fun j =>
      if j.val == pCol then
        1
      else
        Id.run do
          for i in [0:p2Tab.basis.size] do
            if p2Tab.basis[i]! == j.val then
              return -(p2Tab.rows[i]![pCol]!)
          return 0
    return some (.unbounded x0 d)

end UntrustedSolver


/-! ## 3. 未検証ソルバー + 形式証明済み検証器の結合 -/

/--
**証明書検証アーキテクチャによる LP ソルバー (`solveWithCert`)**。

1. 未検証の命令型シンプレクス法 `untrustedSimplexCert` で高速に解＋証明書を計算する（証明 0 行）。
2. 極小の形式証明済み検証器 `verifyCert` で証明書を検算する。
3. 検算を通過すれば、**Lean カーネルが数学的に保証する `LPSolution A b c`** が返る。
-/
def solveWithCert {m n : Nat}
    (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat)
    (maxIter : Nat := 10000) : Option (LPSolution A b c) :=
  match untrustedSimplexCert A b c maxIter with
  | none => none
  | some cert => verifyCert A b c cert

/-- 任意の外部証明書ジェネレータ `oracle` を差し替えて安全に検証する汎用ラッパー -/
def solveWithOracle {m n : Nat}
    (oracle : (Fin m → Fin n → Rat) → (Fin m → Rat) → (Fin n → Rat) → LPCert m n)
    (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat) :
    Option (LPSolution A b c) :=
  verifyCert A b c (oracle A b c)


/-! ## 4. 実行デモ & 不正証明書の拒否テスト (`#eval` / `#guard`) -/

section Examples

/-- 例 5 (Simplex.example7 と同じ Beale の退化・巡回問題):
  max  (3/4) x₁ - 20 x₂ + (1/2) x₃ - 6 x₄
  s.t. (1/4) x₁ -  8 x₂ -       x₃ + 9 x₄ ≤ 0
       (1/2) x₁ - 12 x₂ - (1/2) x₃ + 3 x₄ ≤ 0
                                x₃        ≤ 1
       x₁, x₂, x₃, x₄ ≥ 0
  最適解: x = [1, 0, 1, 0], 最適値 = 5/4
-/
def bealeA : Fin 3 → Fin 4 → Rat
  | ⟨0, _⟩, ⟨0, _⟩ => (1 : Rat) / 4 | ⟨0, _⟩, ⟨1, _⟩ => -8
  | ⟨0, _⟩, ⟨2, _⟩ => -1            | ⟨0, _⟩, ⟨3, _⟩ => 9
  | ⟨1, _⟩, ⟨0, _⟩ => (1 : Rat) / 2 | ⟨1, _⟩, ⟨1, _⟩ => -12
  | ⟨1, _⟩, ⟨2, _⟩ => -(1 : Rat) / 2| ⟨1, _⟩, ⟨3, _⟩ => 3
  | ⟨2, _⟩, ⟨0, _⟩ => 0             | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 1             | ⟨2, _⟩, ⟨3, _⟩ => 0

def bealeB : Fin 3 → Rat
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1

def bealeC : Fin 4 → Rat
  | ⟨0, _⟩ => (3 : Rat) / 4 | ⟨1, _⟩ => -20
  | ⟨2, _⟩ => (1 : Rat) / 2 | ⟨3, _⟩ => -6

def formatVerifiedResult {m n : Nat}
    {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat} :
    Option (LPSolution A b c) → String
  | some sol => s!"[VERIFIED] {formatLPSolution sol}"
  | none => "[REJECTED] 証明書が検証を通過しませんでした"

#eval s!"Cert LP 1: {formatVerifiedResult (solveWithCert lp1A lp1b lp1c)}"
#eval s!"Cert LP 2: {formatVerifiedResult (solveWithCert lp2A lp2b lp2c)}"
#eval s!"Cert LP 3: {formatVerifiedResult (solveWithCert lp3A lp3b lp3c)}"
#eval s!"Cert LP 4: {formatVerifiedResult (solveWithCert lp4A lp4b lp4c)}"
#eval s!"Cert Beale: {formatVerifiedResult (solveWithCert bealeA bealeB bealeC)}"

-- 正常系: 最適・分数解・非有界・実行不能・退化問題がすべて検証を通過する
#guard
  match solveWithCert lp1A lp1b lp1c with
  | some (.optimal x y _ _ _ _) => dotFin lp1c x == 9 && dotFin lp1b y == 9
  | _ => false

#guard
  match solveWithCert lp2A lp2b lp2c with
  | some (.optimal x y _ _ _ _) => dotFin lp2c x == (62 : Rat) / 5 && dotFin lp2b y == (62 : Rat) / 5
  | _ => false

#guard
  match solveWithCert lp3A lp3b lp3c with
  | some (.unbounded _ _ _ _) => true
  | _ => false

#guard
  match solveWithCert lp4A lp4b lp4c with
  | some (.infeasible _ _) => true
  | _ => false

#guard
  match solveWithCert bealeA bealeB bealeC with
  | some (.optimal x y _ _ _ _) => dotFin bealeC x == (5 : Rat) / 4 && dotFin bealeB y == (5 : Rat) / 4
  | _ => false

-- 異常系: バグのある／悪意のある未検証ソルバーが嘘の証明書を返しても必ず拒否 (none) される！

/-- 嘘の最適解（実行可能だが最適でない点 x = [0, 0] と適当な y = [0, 0]） -/
def fakeOptimalCert : LPCert 2 2 := .optimal (fun _ => 0) (fun _ => 0)

/-- 嘘の実行不能証明書（lp1 は実行可能なので、どんな y を出しても必ず弾かれる） -/
def fakeInfeasibleCert : LPCert 2 2 := .infeasible (fun _ => 1)

/-- 嘘の非有界証明書（方向 d = [1, 0] は A d ≤ 0 を満たさない） -/
def fakeUnboundedCert : LPCert 2 2 :=
  .unbounded (fun _ => 0) (fun j => if j.val == 0 then 1 else 0)

#guard checkCert lp1A lp1b lp1c fakeOptimalCert == false
#guard checkCert lp1A lp1b lp1c fakeInfeasibleCert == false
#guard checkCert lp1A lp1b lp1c fakeUnboundedCert == false

end Examples

end LPCertificate
