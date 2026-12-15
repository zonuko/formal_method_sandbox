# 第 1 章：シンプレクス法と健全性証明の徹底解説（`Simplex.lean` / `SimplexProof.lean`）

この章では、以下の 2 つのファイルについて **数学の仕組み・具体的な手計算・Lean コードの 1 行ずつの意味** まで徹底的に解説します。

- アルゴリズム本体: [LeanSandbox/Simplex.lean](../LeanSandbox/Simplex.lean)（664 行）
- 正しさの証明: [LeanSandbox/SimplexProof.lean](../LeanSandbox/SimplexProof.lean)（3,201 行）

> **Lean の記号やタクティクに迷ったら**: 先に [準備編：このプロジェクトで使う Lean 4 文法・タクティク完全ガイド](guide-00b-lean-syntax.md) を手元に開いておくとスムーズに読めます。

---

## 第 1 部：数学の仕組みを高校〜大学 1 年レベルで完全理解する

### 1.1 シンプレクス法の直感：「頂点をたどる山登り」

高校数学Ⅱ「領域と最大・最小」で、連立一次不等式が作る塗りつぶされた図形（多角形／高次元では**多面体**）の上で、1 次式 $z = c_1 x_1 + c_2 x_2$ を最大化する問題を解きました。

重要な性質は 2 つです：
1. 最大値が存在するなら、必ず多面体の **角（頂点）** のどれかで達成される。
2. 多面体は **凸（へこみがない）** なので、「どの隣の頂点へ行っても $z$ が増えない（上り坂がない）」頂点にたどり着いたら、そこが **全体の山頂（大域的最適解）** である。

シンプレクス法は、**「ある頂点からスタートして、利益 $z$ が増える隣の頂点へ次々と移動（ピボット）していき、上り坂がなくなったら止まる」** アルゴリズムです。

---

### 1.2 不等式を「等式」に直す 3 種類の補助変数

大学 1 年の線形代数で習う「掃き出し法（ガウスの消去法）」は **連立一次方程式（$=$）** にしか使えません。
そこで、制約式のタイプ（`≤`, `≥`, `=`）に応じて **0 以上の補助変数** を足し引きして、すべてを等式に変えます。

| 元の制約（右辺 $b_i \ge 0$ に正規化後） | 導入する変数（すべて $\ge 0$） | 等式への書き換え | 初期基底変数（最初に右辺を受け持つ変数） |
|---|---|---|---|
| $a_1 x_1 + a_2 x_2 \le b_i$ | **スラック変数** $s_i$（「余り」） | $a_1 x_1 + a_2 x_2 + s_i = b_i$ | $s_i$（$x=0$ で $s_i = b_i \ge 0$！） |
| $a_1 x_1 + a_2 x_2 \ge b_i$ | **サープラス変数** $s_i$（「超過分」）<br>＋**人為変数** $a_i$（「仮の助っ人」） | $a_1 x_1 + a_2 x_2 - s_i + a_i = b_i$ | $a_i$（$-s_i$ は符号が負なので基底にできない！） |
| $a_1 x_1 + a_2 x_2 = b_i$ | **人為変数** $a_i$（「仮の助っ人」） | $a_1 x_1 + a_2 x_2 + a_i = b_i$ | $a_i$（最初から余りがないため） |

> **なぜ「右辺 $b_i < 0$」のときに両辺に $-1$ を掛けるの？**
> $x = 0$ と置いたとき、初期基底変数の値がそのまま $b_i$ になります。すべての変数は $\ge 0$ でなければならないため、最初に右辺を必ず $b_i \ge 0$ にそろえる必要があるからです（これが `normalizeConstraint`）。
> 例: $-x_1 - 2x_2 \le -3$ の両辺に $-1$ を掛けると $x_1 + 2x_2 \ge 3$（不等号がひっくり返る！）。

---

### 1.3 手計算トレース①：標準形（`Simplex.lean` の `example1`）

パン屋さんの問題で、タブローがどう変化するか 1 ステップずつ追ってみましょう。

$$\max\; z = 3x_1 + 2x_2 \quad \text{s.t.} \quad \begin{cases} x_1 + x_2 \le 4 \\ 2x_1 + x_2 \le 5 \\ x_1, x_2 \ge 0 \end{cases}$$

スラック変数 $s_1, s_2 \ge 0$ を導入すると：
$$\begin{cases} x_1 + x_2 + s_1 = 4 \\ 2x_1 + x_2 + s_2 = 5 \\ z - 3x_1 - 2x_2 = 0 \end{cases}$$

#### 初期タブロー（頂点 $(x_1, x_2) = (0, 0)$、利益 $z = 0$）

| 行 | 基底 (`basis`) | $x_1$ (列0) | $x_2$ (列1) | $s_1$ (列2) | $s_2$ (列3) | RHS (列4) |
|---|---|---:|---:|---:|---:|---:|
| 行 0 | $s_1$ (2) | 1 | 1 | **1** | 0 | **4** |
| 行 1 | $s_2$ (3) | 2 | 1 | 0 | **1** | **5** |
| 目的行 | — | **-3** | **-2** | 0 | 0 | **0** |

タブローの読み方：
- **基底変数**の列は、自分の行だけ `1`、それ以外の行（目的行も含む！）はすべて `0` の **単位ベクトル** になっています。
- **現在の頂点（基底解 `basicSolution`）** は、「非基底変数を全部 `0` にし、基底変数にはその行の RHS を入れる」だけで即座に読めます：
  $$x_1 = 0,\; x_2 = 0,\; s_1 = 4,\; s_2 = 5,\; z = 0$$

#### ピボット 1 回目：入る列 `0` ($x_1$)、出る行 `1` ($s_2$)

1. **入る列の選択 (`findEnteringCol`)**:
   目的行 `[-3, -2, 0, 0 | 0]` の中で、負の数を持つ最小の列は **列 0 ($x_1$)**（係数 $-3 < 0$）。
   - なぜ負の係数を選ぶの？ 目的行は $z + (-3)x_1 + (-2)x_2 = 0 \iff z = 3x_1 + 2x_2$ だから、**係数が負 ＝ 増やすと $z$ が増える変数** です！
2. **出る行の選択 (`findLeavingRow` — 最小比テスト)**:
   $x_2 = 0$ のまま $x_1$ を増やすと、各行の基底変数はこう変化します：
   - 行 0: $s_1 = 4 - 1 \cdot x_1 \ge 0 \implies x_1 \le 4 / 1 = 4$
   - 行 1: $s_2 = 5 - 2 \cdot x_1 \ge 0 \implies x_1 \le 5 / 2 = 2.5$
   
   $x_1 = 4$ まで増やすと $s_2 = 5 - 8 = -3 < 0$ になって領域から飛び出してしまう！
   だから **比 `RHS / a` が最小の行 1（比 $5/2$）** が限界です。ここで $s_2$ が $0$ になって基底から出ていき、代わりに $x_1$ が基底に入ります。
3. **掃き出し (`pivot tab 1 0`)**:
   - ピボット要素は `tab.constraints[1][0] = 2`。
   - **行 1 を 2 で割る (`scaleRow`)**: `[1, 1/2, 0, 1/2 | 5/2]`
   - **行 0 から (1 × 新行 1) を引く (`subScaledRow`)**: `[0, 1/2, 1, -1/2 | 3/2]`
   - **目的行から (-3 × 新行 1) を引く (`subScaledRow`)**: `[0, -1/2, 0, 3/2 | 15/2]`

| 行 | 基底 | $x_1$ | $x_2$ | $s_1$ | $s_2$ | RHS |
|---|---|---:|---:|---:|---:|---:|
| 行 0 | $s_1$ | 0 | **1/2** | **1** | -1/2 | **3/2** |
| 行 1 | $x_1$ | **1** | 1/2 | 0 | 1/2 | **5/2** |
| 目的行 | — | 0 | **-1/2** | 0 | 3/2 | **15/2** |

頂点が $(0, 0) \to (5/2, 0)$ に移動し、利益が $0 \to 15/2$ に上がりました！

#### ピボット 2 回目：入る列 `1` ($x_2$)、出る行 `0` ($s_1$)

1. **入る列**: 目的行で負なのは **列 1 ($x_2$)**（係数 $-1/2 < 0$）。
2. **最小比テスト**:
   - 行 0: $(3/2) / (1/2) = 3$
   - 行 1: $(5/2) / (1/2) = 5$
   → 最小の **行 0** が出る！
3. **掃き出し (`pivot tab 0 1`)**:
   - 行 0 を $1/2$ で割る（＝2 倍）: `[0, 1, 2, -1 | 3]`
   - 行 1 から ($1/2 \times$ 新行 0) を引く: `[1, 0, -1, 1 | 1]`
   - 目的行から ($-1/2 \times$ 新行 0) を引く: `[0, 0, 1, 1 | 9]`

| 行 | 基底 | $x_1$ | $x_2$ | $s_1$ | $s_2$ | RHS |
|---|---|---:|---:|---:|---:|---:|
| 行 0 | $x_2$ | 0 | **1** | 2 | -1 | **3** |
| 行 1 | $x_1$ | **1** | 0 | -1 | 1 | **1** |
| 目的行 | — | **0** | **0** | **1** | **1** | **9** |

目的行に負の数がなくなったので終了！
解は $x_1 = 1,\; x_2 = 3$、最適値は $z = 9$。

---

### 1.4 手計算トレース②：二段階法（`Simplex.lean` の `example3`）

$\ge$ や $=$ があるとき、Phase 1 と Phase 2 がどう動くかも見ておきましょう。

$$\min\; 2x_1 + 3x_2 \quad \text{s.t.} \quad \begin{cases} x_1 + x_2 \ge 4 \\ 2x_1 + x_2 = 6 \\ x_1, x_2 \ge 0 \end{cases}$$

1. **補助変数の導入**:
   - 制約 0 ($\ge$): サープラス変数 $s_0$ と人為変数 $a_0$ を入れて $x_1 + x_2 - s_0 + a_0 = 4$（基底: $a_0$）
   - 制約 1 ($=$): 人為変数 $a_1$ を入れて $2x_1 + x_2 + a_1 = 6$（基底: $a_1$）
2. **Phase 1 の目的関数**:
   人為変数をゼロにしたいので、$w = -(a_0 + a_1)$ を最大化します（つまり $w + a_0 + a_1 = 0$）。
   - ただし、初期状態では $a_0, a_1$ が基底変数なので、目的行の $a_0, a_1$ の係数が `1` のままだと「基底変数の目的行係数は `0`」というルール（`CanonicalBasis`）に違反します！
   - そこで、目的行から行 0 と行 1 を引いて $a_0, a_1$ の列を `0` に掃き出します（これが **`priceObj`**！）：
     $$w + a_0 + a_1 - (x_1 + x_2 - s_0 + a_0) - (2x_1 + x_2 + a_1) = 0 - 4 - 6$$
     $$\Longrightarrow \quad w - 3x_1 - 2x_2 + s_0 = -10$$
3. **Phase 1 実行**:
   `simplexLoop` を回すと $w = 0$（つまり $a_0 = a_1 = 0$）で終了します。
   - もし元の問題に解が 1 つもない場合（例：`example6`）、$w$ の最大値が **負**（たとえば $-3 < 0$）になり、「$a_0 = a_1 = 0$ にできない＝実行不能」と分かります。
4. **Phase 1 → Phase 2 の移行 (`transitionToPhase2`)**:
   - もし $w = 0$ なのに「値が $0$ の人為変数」が基底に居残っていたら（`example8` のような冗長な等式制約のとき起きます！）、実変数列に非ゼロがあればピボットして追い出し、実変数列が全部 $0$ の冗長行なら行ごと削除します（`eliminateArtificials`）。
   - 人為変数の列を切り落とし、元の目的関数を設定して再び `priceObj` で基底列を `0` にしてから Phase 2 を回します。
   - ※最小化問題（`minimize`）は、目的関数を $-1$ 倍（$\max\; -(2x_1 + 3x_2)$）して解き、最後に符号を戻すだけで最大化と同じ仕組みで解けます！

---

## 第 2 部：`Simplex.lean` のコードを 1 つずつ読む

[Simplex.lean](../LeanSandbox/Simplex.lean) は、**「あとで証明しやすいように、わざと `for` ループや破壊的代入を使わず、すべて純粋関数と再帰で書く」** という方針で作られています。

### 2.1 タブロー構造体と `pivot`（[L86-L121](../LeanSandbox/Simplex.lean#L86-L121)）

```lean
structure Tableau where
  numVars : Nat
  constraints : Array (Array Rat)
  objRow : Array Rat
  basis : Array Nat
```

- `numVars`: 右辺 (RHS) を除いた変数の総数（決定変数＋スラック＋人為変数）。
- `constraints`: 制約行の配列。各行の長さは `numVars + 1` で、**添字 `numVars`（最後の要素）が右辺値 RHS** です。
- `objRow`: 目的行（長さ `numVars + 1`、最後の要素が現在の目的関数値 $z_0$）。
- `basis`: 行 `i` の基底変数が何番の列か（例：`basis[0] = 2` なら行 0 の基底は列 2）。

次にピボットの 3 関数を見ます：

```lean
def scaleRow (row : Array Rat) (c : Rat) : Array Rat :=
  Array.ofFn fun (j : Fin row.size) => row[j] / c

def subScaledRow (row refRow : Array Rat) (factor : Rat) : Array Rat :=
  Array.ofFn fun (j : Fin row.size) => row[j] - factor * refRow.getD j.val 0
```

- **`Array.ofFn fun (j : Fin n) => ...`**: 「長さ `n` の新しい配列を作り、`j` 番目の要素をこの式で決める」という Lean の関数です。
  - `for` ループで `arr := arr.set! j ...` と書くより、**「新しい配列のサイズが変わらないこと」「`j` 番目の値が必ずこの式になること」が証明で `simp` 1 発で取り出せる** という大きなメリットがあります。
- **`arr.getD j 0`**: 「`j` が配列の範囲内なら `arr[j]`、範囲外ならデフォルト値 `0` を返す」安全なアクセス関数です。範囲外チェックの証明を毎回書かずに済むように多用しています。

`pivot` 本体（[L105-L121](../LeanSandbox/Simplex.lean#L105-L121)）は、手計算トレースと完全に同じ 4 ステップです：
1. `normRow := scaleRow pRow pivotVal`（ピボット行をピボット要素で割る）
2. `newConstraints`: `i == pivotRow` なら `normRow`、それ以外の行は `subScaledRow` で列 `pivotCol` を 0 に掃き出す
3. `newObjRow`: 目的行も `subScaledRow` で列 `pivotCol` を 0 に掃き出す
4. `newBasis`: 行 `pivotRow` の基底番号を `pivotCol` に書き換える

---

### 2.2 Bland の規則と構造的再帰（[L124-L194](../LeanSandbox/Simplex.lean#L124-L194)）

```lean
def findEnteringColAux (objRow : Array Rat) (j remaining : Nat) : Option Nat :=
  match remaining with
  | 0 => none
  | rem + 1 =>
    if objRow.getD j 0 < 0 then
      some j
    else
      findEnteringColAux objRow (j + 1) rem
```

- **なぜ `j` だけでなく `remaining`（残り回数）も引数に持つの？**
  Lean は「関数が必ず止まること」をコンパイル時にチェックします。`j` は `j + 1` と増えるので一見止まるか分かりにくいですが、`remaining` は `rem + 1` → `rem` と確実に 1 ずつ減って `0` に着くため、Lean が自動で停止性を認めてくれます！
- **なぜ `findEnteringCol` は先頭から探して最初に見つけた負の列を返すの？**
  「係数が負の中で一番添字が小さい列を選ぶ」＋「`findLeavingRow` で最小比が同率なら、基底変数番号 `bVar` が一番小さい行を選ぶ」という組み合わせが **Bland の規則** です。退化（右辺に `0` がある頂点）で同じ頂点をぐるぐる無限ループ（巡回 / cycling）するのを防ぎます（`example7` の Beale の問題で実際に効果を確認しています）。

メインループ `simplexLoop`（[L181-L194](../LeanSandbox/Simplex.lean#L181-L194)）：

```lean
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
```

- ここでも `maxIter`（通称 **fuel＝燃料**）を 1 ずつ減らして再帰させています。
  - 「Bland の規則なら有限回で必ず止まる」こと自体を Lean で証明するのは大仕事なので、まず `maxIter` 回で打ち切る設計にし、「打ち切られずに `.optimal` や `.unbounded` を返したなら 100% 正しい（健全性）」を証明する方針を採っています。

---

### 2.3 前処理・二段階法の組み立て（[L198-L450](../LeanSandbox/Simplex.lean#L198-L450)）

`buildInitialSetup`（[L264-L316](../LeanSandbox/Simplex.lean#L264-L316)）が作るタブローの列配置は、図にするとこうなっています：

```text
列番号:  [ 0 .. n-1 ]   [ n .. numRealVars-1 ]   [ numRealVars .. totalVars-1 ]   [ totalVars ]
中身:      決定変数 x     スラック/サープラス s            人為変数 a                 右辺 RHS
```

- `countSlackBefore` / `countArtBefore`: 制約 `i` の前にスラックや人為変数が何個あったかを数えることで、各行の `1` や `-1` を置く列番号を計算します。
- `priceObjAux` / `priceObj`（[L239-L249](../LeanSandbox/Simplex.lean#L239-L249)）: 行 `0, 1, ..., m-1` を順に見て、目的行から基底変数の係数を掃き出して `0` にします。
- `eliminateArtificials`（[L353-L362](../LeanSandbox/Simplex.lean#L353-L362)）: Phase 1 終了後、基底に人為変数が残っている行 `i` を探し、
  - 実変数列 `0 .. numRealVars-1` に非ゼロ要素があれば `pivot` して人為変数を追い出す。
  - 実変数列が全部 `0` なら（元の制約の冗長な式なので）`dropRow` で行を削除する。
- `solve`（[L427-L450](../LeanSandbox/Simplex.lean#L427-L450)）:
  - 人為変数あり → Phase 1 (`simplexLoop`) → `p1ObjVal < 0` なら `.infeasible`、そうでなければ `transitionToPhase2` → Phase 2 (`simplexLoop`) → `extractSolution`。
  - 人為変数なし → いきなり `simplexLoop` → `extractSolution`。

---

## 第 3 部：`SimplexProof.lean`（3,201 行）の証明の骨格を読む

3,201 行すべてを暗記する必要はまったくありません。**証明全体の設計図（6 つの柱）** さえ分かれば、どの定理を見ても「ああ、この部品か！」と読めるようになります。

### 柱 1：内積 `dot` の定義（[L185-L187](../LeanSandbox/SimplexProof.lean#L185-L187)）

```lean
def dot (coeffs : Array Rat) (x : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => dot coeffs x k + coeffs.getD k 0 * x k
```

数式で書くと $\text{dot}(a, x, n) = \sum_{j=0}^{n-1} a_j x_j$ です。
セクション 2 では、高校数学でおなじみの線形性：
- `dot_scaleRow`: $\text{dot}(a / c, x) = \text{dot}(a, x) / c$
- `dot_subScaledRow`: $\text{dot}(a - f \cdot r, x) = \text{dot}(a, x) - f \cdot \text{dot}(r, x)$
- `dot_nonneg`: すべての $a_j \ge 0$ かつ $x_j \ge 0$ なら $\text{dot}(a, x) \ge 0$
- `dot_single`: $k$ 番目以外の項が全部 $0$ なら $\text{dot}(a, x) = a_k x_k$

を `n` の数学的帰納法（`induction n`）で証明しておきます。これが以降のすべての計算の土台になります。

---

### 柱 2：タブローの仕様と不変条件 `ValidTableau`（[L318-L351](../LeanSandbox/SimplexProof.lean#L318-L351)）

```lean
structure WellFormed (tab : Tableau) : Prop where
  basis_size : tab.basis.size = tab.constraints.size
  obj_size : tab.objRow.size = tab.numVars + 1
  row_size : ∀ i < tab.constraints.size, (tab.constraints.getD i #[]).size = tab.numVars + 1
  basis_lt : ∀ i < tab.basis.size, tab.basis.getD i 0 < tab.numVars

structure CanonicalBasis (tab : Tableau) : Prop where
  unit_col : ∀ i < tab.constraints.size, ∀ k < tab.constraints.size,
    (tab.constraints.getD k #[]).getD (tab.basis.getD i 0) 0 = if k = i then 1 else 0
  obj_zero : ∀ i < tab.constraints.size,
    tab.objRow.getD (tab.basis.getD i 0) 0 = 0

def PrimalFeasible (tab : Tableau) : Prop :=
  ∀ i < tab.constraints.size, 0 ≤ (tab.constraints.getD i #[]).getD tab.numVars 0

structure ValidTableau (tab : Tableau) : Prop where
  wf : WellFormed tab
  canon : CanonicalBasis tab
  primal : PrimalFeasible tab
```

1 つずつ日本語に訳すとこうなります：
- **`WellFormed`**: 配列の長さにズレがなく、`basis[i]` がちゃんと `0 .. numVars-1` の範囲内に収まっている。
- **`CanonicalBasis`**: 行 `i` の基底変数の列を見ると、行 `i` だけ `1` で他の行 `k ≠ i` は `0`（単位ベクトル）、さらに目的行でも `0`。
  - これだけから **`basis_nodup`**（[L353-L365](../LeanSandbox/SimplexProof.lean#L353-L365)：「異なる 2 つの行が同じ基底変数を持つことは絶対にない」）が背理法で出ます！もし `basis[i] = basis[k]` ($i \neq k$) なら、同じマス目が `1` かつ `0` になって `1 = 0` の矛盾になるからです。
- **`PrimalFeasible`**: すべての制約行の右辺値 RHS が $0$ 以上。

さらにタブローの「意味」を表す 2 つの定義（[L337-L344](../LeanSandbox/SimplexProof.lean#L337-L344)）：
- **`SatisfiesTableau tab v`**: ベクトル $v$ がタブローの全制約行 $\sum a_{ij} v_j = b_i$ を満たす。
- **`tableauObjVal tab v`**: $z(v) = z_0 - \sum_{j=0}^{n-1} r_j v_j$（目的行が表す目的関数値）。

---

### 柱 3：ピボット 1 回の 4 大保存定理（[L693-L908](../LeanSandbox/SimplexProof.lean#L693-L908)）

`pivot tab r c` を 1 回実行しても、タブローの「正しさ」が一切壊れないことを証明します。

1. **`pivot_canonical`（[L746](../LeanSandbox/SimplexProof.lean#L746)）**:
   - 新しく基底になった列 `c` は、行 `r` を `pv` で割って `1` にし、他の行と目的行から引いたので単位ベクトルになる。
   - もともと基底だった他の列 `basis[i]` ($i \neq r$) は、行 `r` での成分が `0` だったので、行 `r` を何倍して引いても 1 ミリも変わらない！
2. **`pivot_satisfies_iff`（[L796](../LeanSandbox/SimplexProof.lean#L796)）**:
   $$\text{SatisfiesTableau } (\text{pivot } tab\; r\; c)\; v \;\Longleftrightarrow\; \text{SatisfiesTableau } tab\; v$$
   - 連立方程式の「ある行を非ゼロ定数で割る」「他の行からある行の定数倍を引く」という **基本行変形は同値変形（逆操作で元に戻せる）** なので、解集合が完全に一致します。
3. **`pivot_obj_invariant`（[L836](../LeanSandbox/SimplexProof.lean#L836)）**:
   ピボット前の制約を満たす任意の $v$（`hsat : SatisfiesTableau tab v`）に対して、
   $$\text{tableauObjVal } (\text{pivot } tab\; r\; c)\; v = \text{tableauObjVal } tab\; v$$
   - **なぜ成り立つ？** ピボット後の目的行は、元の目的行からピボット行の定数倍 $f \cdot (\sum a_{rj} v_j = b_r)$ を引いたものです。$v$ がピボット行の等式 $\sum a_{rj} v_j = b_r$ を満たしていれば、引いた差は $f \cdot (b_r - \sum a_{rj} v_j) = 0$ だから値がまったく変わらないのです！
4. **`pivot_primalFeasible_of_leaving`（[L856](../LeanSandbox/SimplexProof.lean#L856)）**:
   最小比テストで選んだ行 `r` でピボットすると、新しい右辺も全部 $\ge 0$ になります。
   - 行 `r`: $b_r / a_{rc} \ge 0$（非負 $\div$ 正）。
   - 他の行 `i`: 新右辺は $b_i - a_{ic} \cdot (b_r / a_{rc})$。
     - $a_{ic} > 0$ のとき: 最小比テストより $b_r / a_{rc} \le b_i / a_{ic}$ なので両辺に $a_{ic}$ を掛けて $a_{ic}(b_r / a_{rc}) \le b_i$、よって差は $\ge 0$！
     - $a_{ic} \le 0$ のとき: マイナスを引く＝プラスを足すので当然 $\ge 0$！

---

### 柱 4：最適性と非有界性の証明（[L912-L1113](../LeanSandbox/SimplexProof.lean#L912-L1113)）

#### ① 最適性定理 `tableau_optimal`（[L912-L930](../LeanSandbox/SimplexProof.lean#L912-L930)）

実際の Lean コードを見てみましょう。驚くほど短く、手計算とそっくりです！

```lean
  intro v hv_nonneg _
  unfold tableauObjVal
  have hobj_nonneg : ∀ j < tab.numVars, 0 ≤ tab.objRow.getD j 0 := findEnteringCol_none hopt
  have hdot : 0 ≤ dot tab.objRow v tab.numVars := dot_nonneg hobj_nonneg hv_nonneg
  have hsub : 0 ≤ tab.objRow.getD tab.numVars 0 -
      (tab.objRow.getD tab.numVars 0 - dot tab.objRow v tab.numVars) := by
    ...
  exact rat_sub_nonneg.mp hsub
```

1. `findEnteringCol tab = none` より、目的行の全係数 $r_j \ge 0$（`hobj_nonneg`）。
2. $v_j \ge 0$ との内積なので $\sum r_j v_j \ge 0$（`hdot`）。
3. よって $z(v) = z_0 - \sum r_j v_j \le z_0$！

#### ② 非有界性定理 `tableau_unbounded`（[L992-L1113](../LeanSandbox/SimplexProof.lean#L992-L1113)）

入る列 `col` の目的行係数が $r_{\text{col}} < 0$ で、制約行の列 `col` がすべて $a_{i, \text{col}} \le 0$ のとき、方向ベクトル `rayDir` を次のように作ります（[L945](../LeanSandbox/SimplexProof.lean#L945)）：
- 列 `col`: $+1$
- 基底変数 `basis[i]`: $-a_{i, \text{col}}$（$a_{i, \text{col}} \le 0$ なので **$\ge 0$**！）
- その他の非基底変数: $0$

すると、`v(t) = basicSolution tab + t * rayDir` は：
1. 任意の $t \ge 0$ で全成分 $\ge 0$。
2. 制約行 `i` に代入すると、列 `col` からの寄与 $+a_{i,\text{col}}$ と基底変数からの寄与 $1 \cdot (-a_{i,\text{col}})$ が **ぴったり打ち消し合って $0$**（`hray_null`）！つまり $t$ をいくら増やしても制約を満たしたまま！
3. 目的関数値は $z(v(t)) = z_0 + t \cdot (-r_{\text{col}})$。ここで $-r_{\text{col}} > 0$ なので、どんな目標値 $M$ に対しても $t = \max(0, (M - z_0)/(-r_{\text{col}})) + 1$ と選べば必ず $M < z(v(t))$ になります！

---

### 柱 5：ループの帰納法 `simplexLoop_optimal`（[L1115-L1168](../LeanSandbox/SimplexProof.lean#L1115-L1168)）

```lean
theorem simplexLoop_optimal {tab optTab : Tableau} {maxIter : Nat}
    (hv : ValidTableau tab)
    (hloop : simplexLoop tab maxIter = .optimal optTab) : ... := by
  induction maxIter generalizing tab with
  | zero => ...
  | succ fuel ih => ...
```

ここでの注目ポイントは **`induction maxIter generalizing tab`** です。
- 1 回ピボットするとタブローは `tab` から `pivot tab row col` に変化します。
- もし `generalizing tab` を付けないと、帰納法の仮定 `ih` が「元の `tab` にしか使えない」状態になってしまいます。
- `generalizing tab` を付けることで「**任意の** `ValidTableau` に対して `fuel` 回のループで成り立つ」という強い仮定になり、`hv_next : ValidTableau (pivot tab row col)` を渡して `ih hv_next hloop` でゴールまで一直線に証明できます！

---

### 柱 6：Phase 1→2 と初期タブロー、そしてエンドツーエンド 3 定理（[L1209-L3201](../LeanSandbox/SimplexProof.lean#L1209-L3201)）

残りの約 2,000 行は、「タブローの世界」と「元の問題 `LPProblem` の世界」を橋渡しする翻訳作業です：

1. **セクション 8（L1209–L1810）**: `priceObj` が解集合と目的関数値を変えないこと、Phase 1 で $w = 0$ のとき人為変数がすべて $0$ であり `eliminateArtificials` と `buildPhase2Tableau` が「人為変数 $= 0$ の解集合」を完全に保存すること。
2. **セクション 9（L1811–L2703）**: `buildInitialSetup prob` が作る初期タブローが `ValidTableau` であること（`buildInitialSetup_valid`）、さらに：
   - 元の問題 `prob` の実行可能解 $x$ → スラックを足し人為変数を $0$ にしてタブローの解 $v$ へ拡張できる（`buildInitialSetup_extend_feasible`）
   - タブローの解 $v$（人為変数 $= 0$） → 決定変数部分を取り出すと元の問題 `prob` の実行可能解になる（`buildInitialSetup_project_feasible`）
3. **セクション 10（L2704–L3201）**: これらをすべて繋ぎ合わせて、次の 3 大定理を完成させます！
   - **`solve_optimal_sound`**（[L2769](../LeanSandbox/SimplexProof.lean#L2769)）: `.optimal sol val` なら大域的最適
   - **`solve_unbounded_sound`**（[L2966](../LeanSandbox/SimplexProof.lean#L2966)）: `.unbounded` なら任意の上界を超える実行可能解が存在
   - **`solve_infeasible_sound`**（[L3121](../LeanSandbox/SimplexProof.lean#L3121)）: `.infeasible` なら実行可能解は 1 つも存在しない（背理法：もし元の解 $x$ があれば人為変数 $0$ で $w = 0$ を達成するはずだが、Phase 1 の最適値 $w_0 < 0$ より $w \le w_0 < 0$ となり $0 < 0$ で矛盾！）

---

## 振り返りまとめ

- **シンプレクス法**は、スラック／サープラス／人為変数で不等式を等式に変え、掃き出し法（`pivot`）で頂点を移動するアルゴリズム。
- `Simplex.lean` は証明しやすくするため、`Array.ofFn` と `remaining` / `fuel` を使った純粋関数・構造的再帰で書かれている。
- `SimplexProof.lean` は **「不変条件 `ValidTableau`＋解集合保存＋目的関数値保存」** をピボット 1 回で証明し、ループの帰納法と初期/移行の翻訳を繋いでエンドツーエンドの健全性を証明している。
- 3,201 行のうち大半は配列サイズや Phase 1→2 移行の細かい橋渡しであり、これが「ソルバー丸ごと証明（事後検証）」の大変さそのものになっている。

次は [第 2 章：Farkas の補題・Fourier–Motzkin 消去法・双対性（`Farkas.lean`）](guide-02-farkas.md) へ進みましょう！
