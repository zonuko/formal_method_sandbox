# 第 2 章：Farkas の補題・Fourier–Motzkin 消去法・双対性の徹底解説（`Farkas.lean`）

この章では、[LeanSandbox/Farkas.lean](../LeanSandbox/Farkas.lean)（1,634 行）について、**数学の仕組み・手計算トレース・Lean コードの 1 行ずつの意味** まで徹底的に解説します。

`Farkas.lean` の最大の特徴は、**「アルゴリズムを書いて後から証明する」のではなく、「数学の定理の証明そのものを動くプログラムとして書く（構成的証明）」** ことです。

---

## 第 1 部：基礎ツール — `Fin n → Rat` でベクトルを扱う（L23–L236）

コードを開くと最初に `Fin`・`castSucc`・`last`・`sumFin` がたくさん出てきます。ここを 3 分でおさえると、後半が劇的に読みやすくなります。

### 1.1 `Fin n`、`castSucc`、`last` って何？

- `Fin n` は **$0, 1, \dots, n - 1$ のどれか** を表す型です（例：`Fin 3` は `0, 1, 2`）。
- 変数が $n + 1$ 個（添字 $0, 1, \dots, n - 1, n$）あるとき、先頭 $n$ 個と最後の 1 個を切り分けるために次の 2 つを使います：
  - **`i.castSucc`**: `Fin n` の要素（$0 \sim n-1$）を、そのまま `Fin (n + 1)` とみなしたもの（「末尾以外の要素」）
  - **`Fin.last n`**: 末尾の要素 $n$（`Fin (n + 1)` の最後の添字）

### 1.2 総和 `sumFin`・内積 `dotFin`・連結 `snocFin` / `appendFin`（[L26-L40](../LeanSandbox/Farkas.lean#L26-L40)）

```lean
def sumFin : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def dotFin {n : Nat} (a b : Fin n → Rat) : Rat :=
  sumFin (fun i => a i * b i)

def snocFin {n : Nat} (x : Fin n → Rat) (xn : Rat) (j : Fin (n + 1)) : Rat :=
  if h : j.val < n then x ⟨j.val, h⟩ else xn
```

- **`sumFin f`**: $\sum_{i=0}^{n-1} f(i)$ の定義です。「$n = 0$ なら $0$、$n + 1$ なら（先頭 $n$ 個の和）＋（最後の 1 個）」という帰納的定義になっています。
- **`dotFin a b`**: 内積 $\sum_{i=0}^{n-1} a_i b_i$。
- **`snocFin x xn`**: 長さ $n$ のベクトル $x = (x_0, \dots, x_{n-1})$ の末尾に 1 個くっつけて $(x_0, \dots, x_{n-1}, x_n)$ を作る関数です（`cons` の逆なので `snoc`）。Fourier–Motzkin の帰り道で、復元した変数 $x_n$ をくっつけるのに使います！
- **`appendFin f g`** / **`takeLeft`** / **`takeRight`**: 2 つのベクトルを連結 $(x, y)$ したり、左半分 $x$・右半分 $y$ に分解したりする道具です。

特に超重要な補題が **`sumFin_comm`**（[L112](../LeanSandbox/Farkas.lean#L112)）：
$$\sum_{i=0}^{m-1} \sum_{j=0}^{n-1} f(i, j) \;=\; \sum_{j=0}^{n-1} \sum_{i=0}^{m-1} f(i, j)$$
二重シグマの和の順番を入れ替えてよい、という大学 1 年の線形代数（転置行列の性質 $y^T (Ax) = (A^T y)^T x$）の心臓部です！

---

## 第 2 部：Farkas の補題と Fourier–Motzkin 消去法（L237–L823）

### 2.1 Farkas の補題（二者択一の定理）とは？

連立一次不等式 $Ax \le b$ に対して、次の **どちらかちょうど一方** が必ず成り立ちます：

1. **実行可能（`feasible`）**: $Ax \le b$ を満たすベクトル $x$ が存在する。
2. **実行不能（`infeasible`）**: 次を満たす非負の重みベクトル $y \ge 0$（**Farkas 証明書**）が存在する：
   - すべての列 $j$ で $\sum_{i=0}^{m-1} y_i A_{ij} = 0$（$y^T A = 0$：左辺の変数が全部消える！）
   - $\sum_{i=0}^{m-1} y_i b_i < 0$（$y^T b < 0$：右辺が負になる！）

#### なぜ「両方同時」には絶対に起きないのか？（`farkas_exclusive`, [L802-L820](../LeanSandbox/Farkas.lean#L802-L820)）

仮に解 $x$ と Farkas 証明書 $y$ が両方あったとします。
$Ax \le b$ の両辺に $y_i \ge 0$ を掛けて足し合わせると：

$$0 \;=\; \sum_{j} \underbrace{\left(\sum_i y_i A_{ij}\right)}_{=\,0} x_j \;=\; \sum_{i} y_i \underbrace{\left(\sum_j A_{ij} x_j\right)}_{\le\, b_i} \;\le\; \sum_i y_i b_i \;<\; 0$$

$0 < 0$ となり矛盾（`False`）！これが `farkas_exclusive` の証明そのものです。

---

### 2.2 追跡付き不等式 `TrackedIneq` と不変条件 `ValidIneq`（[L248-L268](../LeanSandbox/Farkas.lean#L248-L268)）

Fourier–Motzkin 消去法を「証明付き」で行うための主役が、この 2 つの構造体です。

```lean
structure TrackedIneq (m n : Nat) where
  coeffs : Fin n → Rat   -- 残り n 個の変数の係数
  rhs : Rat              -- 右辺の値
  cert : Fin m → Rat     -- 「元の m 本の不等式を何倍ずつ足して作ったか」のレシピ！

structure ValidIneq {m nOrig n : Nat} (hle : n ≤ nOrig)
    (A : Fin m → Fin nOrig → Rat) (b : Fin m → Rat) (e : TrackedIneq m n) : Prop where
  cert_nonneg : ∀ i : Fin m, 0 ≤ e.cert i
  coeffs_eq : ∀ j : Fin n,
    sumFin (fun i => e.cert i * A i ⟨j.val, ...⟩) = e.coeffs j
  elim_zero : ∀ j : Fin nOrig, n ≤ j.val →
    sumFin (fun i => e.cert i * A i j) = 0
  rhs_eq : sumFin (fun i => e.cert i * b i) = e.rhs
```

`ValidIneq` の 4 つの条件は「**この不等式 `e` は、元の $m$ 本の不等式を嘘なくレシピ `e.cert` 通りに非負線形結合して作った本物だ！**」という保証書です：
1. `cert_nonneg`: レシピの重み `e.cert i` はすべて $0$ 以上（負の数を掛けると不等号 $\le$ が逆転してしまうので必須！）
2. `coeffs_eq`: まだ残っている変数 $j < n$ の係数は、レシピ通りに元の行列 $A$ の列を足し合わせた結果と一致する
3. `elim_zero`: **すでに消去した変数 $j \ge n$ の係数は、レシピ通りに足し合わせるとぴったり $0$ になって消えている！**
4. `rhs_eq`: 右辺 `e.rhs` は、レシピ通りに元の右辺 $b$ を足し合わせた結果と一致する

---

### 2.3 手計算トレース①：矛盾を見つけて Farkas 証明書を作る（`lp4`）

次の 2 変数（$n = 2$）・2 本（$m = 2$）の連立不等式を追ってみましょう（分かりやすく非負条件は省きます）：

- 元の式 0: $x_0 + x_1 \le 2$ → 初期レシピ `cert = (1, 0)`
- 元の式 1: $-x_0 - x_1 \le -5$ → 初期レシピ `cert = (0, 1)`

#### ステップ 1：$x_1$（末尾変数）を消去する（`partitionAndNorm` + `combineAll`）

`partitionAndNorm`（[L364-L375](../LeanSandbox/Farkas.lean#L364-L375)）は、各式の末尾係数 $a = \text{coeffs}(\text{last})$ の符号で 3 分類し、正なら $a$ で割って末尾係数を **$+1$** に、負なら $-a$ で割って末尾係数を **$-1$** に正規化します！
- 式 0 は $x_1$ の係数が $+1 > 0$ → 上界グループ `ps` に入る（`scaleIneq 1` でそのまま）
- 式 1 は $x_1$ の係数が $-1 < 0$ → 下界グループ `ns` に入る（`scaleIneq 1` でそのまま）

次に `combinePosNeg u l`（[L325-L328](../LeanSandbox/Farkas.lean#L325-L328)）で、`ps` と `ns` のペアを足し合わせます（末尾係数が $+1 + (-1) = 0$ で必ず消える！）：
- 新しい式（残り 1 変数 $x_0$）：
  - 係数: $(1 + (-1)) x_0 = 0 \cdot x_0$
  - 右辺: $2 + (-5) = -3$
  - レシピ `cert`: $(1, 0) + (0, 1) = \mathbf{(1, 1)}$

#### ステップ 2：$x_0$ を消去する
- 今できた式は $x_0$ の係数が $0$ なので、`dropLastIneq`（[L304-L307](../LeanSandbox/Farkas.lean#L304-L307)）でそのまま 0 変数へ：
  - 式: $0 \le -3$、レシピ `cert = (1, 1)`

#### ステップ 3：底 $n = 0$（`solveZeroVars`, [L591-L613](../LeanSandbox/Farkas.lean#L591-L613)）
- `if hneg : e.rhs < 0` → `e.rhs = -3 < 0` を発見！
- 不変条件 `ValidIneq` を見ると、今 $n = 0$ なので `elim_zero` が **「すべての列 $j \ge 0$（つまり全列！）で $\sum_i \text{cert}_i A_{ij} = 0$」** を保証しており、`rhs_eq` が **「$\sum_i \text{cert}_i b_i = -3 < 0$」** を保証している！
- よって **`e.cert = (1, 1)` がそのまま Farkas 証明書 $y$ として `.unsat` で返る！**

---

### 2.4 手計算トレース②：解がある場合、帰り道でどうやって $x$ を復元するの？

次は解がある簡単な例（2 変数 $x_0, x_1$）を追ってみましょう：
- 式 0: $x_0 + x_1 \le 4$ （$x_1 \le 4 - x_0$：上界）
- 式 1: $-x_0 - 2x_1 \le -2$ → $2$ で割って $-\frac{1}{2}x_0 - x_1 \le -1$ （$1 - \frac{1}{2}x_0 \le x_1$：下界）
- 式 2: $-x_0 \le 0$ （$x_1$ の係数は $0$）

1. **行き道（$x_1$ を消去）**:
   - `zs`: $-x_0 \le 0$（つまり $0 \le x_0$）
   - `combineAll ps ns`（式 0 ＋ 正規化式 1）: $\frac{1}{2} x_0 \le 3$（つまり $x_0 \le 6$）
2. **行き道（$x_0$ を消去）**:
   - $0 \le x_0$ と $x_0 \le 6$ を合成すると $0 \le 6$！
3. **底（$n = 0$）**:
   - 右辺は $6 \ge 0$ なので矛盾なし！空ベクトル `Fin.elim0` で `.sat` を返す。
4. **帰り道 1（$x_0$ を復元）**:
   - 下界リスト `lowers = [0]`、上界リスト `uppers = [6]`。
   - `chooseBetween`（[L616-L622](../LeanSandbox/Farkas.lean#L616-L622)）が「下界の最大値（下界がなければ上界の最小値、どちらもなければ 0）」として **$x_0 = 0$** を選ぶ！
5. **帰り道 2（$x_1$ を復元：`fourierMotzkin` [L685-L744](../LeanSandbox/Farkas.lean#L685-L744)）**:
   - 決まった $x_0 = 0$ を代入して上界・下界を計算する：
     - `upper u = u.rhs - dotFin ... x = 4 - 0 = 4`
     - `lower l = dotFin ... x - l.rhs = 0 - (-1) = 1`
   - なぜ必ず「すべての下界 $\le$ すべての上界」（`hl_le_u`, [L690-L719](../LeanSandbox/Farkas.lean#L690-L719)）が成り立つの？
     → 行き道で全ペアを足した式 `combinePosNeg u l` が $x_0 = 0$ で成り立っている（`hsat`）から！
     $$\underbrace{(u_{\text{前}} + l_{\text{前}}) \cdot x \le u_{\text{rhs}} + l_{\text{rhs}}}_{\text{行き道で作った式}} \;\Longleftrightarrow\; \underbrace{l_{\text{前}} \cdot x - l_{\text{rhs}}}_{\text{下界 } \text{lower}(l)} \;\le\; \underbrace{u_{\text{rhs}} - u_{\text{前}} \cdot x}_{\text{上界 } \text{upper}(u)}$$
   - よって `chooseBetween [1] [4]` で $x_1 = 1$ を選び、`snocFin [0] 1 = [0, 1]` がすべての元の不等式を満たす解になる！

---

## 第 3 部：双対性と LP ソルバーの導出（L824–L1558）

### 3.1 主問題・双対問題・弱双対性（[L858-L886](../LeanSandbox/Farkas.lean#L858-L886)）

```lean
def IsPrimalFeasible (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (x : Fin n → Rat) : Prop :=
  (∀ j : Fin n, 0 ≤ x j) ∧ (∀ i : Fin m, dotFin (A i) x ≤ b i)

def IsDualFeasible (A : Fin m → Fin n → Rat) (c : Fin n → Rat) (y : Fin m → Rat) : Prop :=
  (∀ i : Fin m, 0 ≤ y i) ∧ (∀ j : Fin n, c j ≤ sumFin (fun i => y i * A i j))
```

そして **弱双対性 `weak_duality`**（[L868-L886](../LeanSandbox/Farkas.lean#L868-L886)）の証明は、高校〜大学 1 年の不等式 3 ステップそのままです：

$$c^T x \;=\; \sum_j c_j x_j \;\underbrace{\le}_{A^T y \ge c,\; x \ge 0}\; \sum_j \left(\sum_i y_i A_{ij}\right) x_j \;\underbrace{=}_{\text{\texttt{sumFin\_comm}}}\; \sum_i y_i \left(\sum_j A_{ij} x_j\right) \;\underbrace{\le}_{Ax \le b,\; y \ge 0}\; \sum_i y_i b_i \;=\; b^T y$$

実際のコードでも `h1`（1 つ目の $\le$）→ `h2`（`sumFin_comm` による順序交換）→ `h3`（2 つ目の $\le$）のちょうど 3 ステップで証明されています！

---

### 3.2 すべてを 1 つの連立不等式にまとめる：`optSys`（[L1028-L1046](../LeanSandbox/Farkas.lean#L1028-L1046)）

`optA` / `optB` は、未知数 $z = (x, y) \in \mathbb{Q}^{n+m}$ に関する巨大なブロック行列です。図にすると一目で分かります：

$$\underbrace{\begin{pmatrix} A & 0 \\ -I_n & 0 \\ \hline 0 & -A^T \\ 0 & -I_m \\ \hline -c^T & b^T \end{pmatrix}}_{\texttt{optA}} \begin{pmatrix} x \\ y \end{pmatrix} \;\le\; \underbrace{\begin{pmatrix} b \\ 0 \\ \hline -c \\ 0 \\ \hline 0 \end{pmatrix}}_{\texttt{optB}}$$

それぞれのブロックの意味：
1. 上段（$m + n$ 本：`primalA` / `primalB`）: $Ax \le b$ かつ $-x \le 0$（＝ **$x$ が主実行可能**）
2. 中段（$n + m$ 本：`dualA` / `dualB`）: $-A^T y \le -c$ かつ $-y \le 0$（＝ **$y$ が双対実行可能**）
3. 最下段（1 本）: $-c^T x + b^T y \le 0 \iff b^T y \le c^T x$（＝ **天井 $\le$ 利益**）

#### `optSys_feasible_implies_optimal`（[L1049-L1114](../LeanSandbox/Farkas.lean#L1049-L1114)）
もし `optSys` に解 $z = (x, y)$ が見つかったら：
- 弱双対性より $c^T x \le b^T y$、最下段より $b^T y \le c^T x$ → 挟み撃ち（`rat_le_antisymm`）で **$c^T x = b^T y$（強双対性）**！
- 任意の他の主実行可能解 $x'$ に対して $c^T x' \le b^T y = c^T x$ → **$x$ は大域的最適解！**

---

### 3.3 `Farkas.lean` で一番の難所：`optSys_not_infeasible_of_primal_dual`（[L1121-L1435](../LeanSandbox/Farkas.lean#L1121-L1435)）

ここは約 300 行ありますが、**やっている数学のトリックは感動的にシンプル** です！

> **証明したいこと（強双対性の核心）**
> もし主実行可能解 $x_0$ と双対実行可能解 $y_0$ が **両方とも存在する** のに、`optSys` に解がない（＝`optSys` に Farkas 証明書 $w$ が存在する）としたら、**矛盾（`False`）** が起きる！

`optSys` の行に対応する Farkas 証明書 $w \ge 0$ を、5 つのブロックに分解して $w = (u, p, v, q, \lambda)$ と名付けます（[L1129-L1136](../LeanSandbox/Farkas.lean#L1129-L1136)）：
- $u \ge 0$（$Ax \le b$ への重み）、$p \ge 0$（$-x \le 0$ への重み）
- $v \ge 0$（$-A^T y \le -c$ への重み）、$q \ge 0$（$-y \le 0$ への重み）
- $\lambda \ge 0$（最下段 $-c^T x + b^T y \le 0$ への重み）

Farkas 証明書の条件 $w^T \texttt{optA} = 0$ と $w^T \texttt{optB} < 0$ をそのまま書き下すと、たった 3 つの不等式が出てきます：
1. $x$ の列 $= 0$: $A^T u - p - \lambda c = 0 \implies \mathbf{A^T u \ge \lambda c}$ （コードの `hATu`）
2. $y$ の列 $= 0$: $-Av - q + \lambda b = 0 \implies \mathbf{Av \le \lambda b}$ （コードの `hAv`）
3. 右辺和 $< 0$: $b^T u - c^T v < 0 \implies \mathbf{b^T u < c^T v}$ （コードの `hbu_lt_cv`）

ここから **$\lambda > 0$ か $\lambda = 0$ か** で 2 通りに場合分けするだけです（[L1349](../LeanSandbox/Farkas.lean#L1349)）！

- **ケース 1：$\lambda > 0$ のとき**
  - 両辺を $\lambda$ で割って $\tilde{x} = v / \lambda,\; \tilde{y} = u / \lambda$ とおくと：
    - 式 2 より $A \tilde{x} \le b,\; \tilde{x} \ge 0$（主実行可能！）
    - 式 1 より $A^T \tilde{y} \ge c,\; \tilde{y} \ge 0$（双対実行可能！）
  - 弱双対性より $c^T \tilde{x} \le b^T \tilde{y}$、つまり $c^T v \le b^T u$ となるが、式 3 の $b^T u < c^T v$ と **矛盾！**
- **ケース 2：$\lambda = 0$ のとき**
  - 式 1 より $A^T u \ge 0$、式 2 より $Av \le 0$。
  - ここで初めて仮定の $x_0$（主実行可能）と $y_0$（双対実行可能）が登場！
    - $0 \le (A^T u)^T x_0 = u^T (A x_0) \le u^T b = b^T u$ （コードの `hbu_nonneg`）
    - $c^T v \le (A^T y_0)^T v = y_0^T (A v) \le 0$ （コードの `hcv_nonpos`）
  - 式 3 と繋げると **$0 \le b^T u < c^T v \le 0$**（$0 < 0$）で **矛盾！**

**これだけで強双対性定理が完全に証明できました！**

---

### 3.4 最終関数 `solveLPByFarkas` の 3 分岐フロー（[L1458-L1557](../LeanSandbox/Farkas.lean#L1458-L1557)）

```text
farkasConstructive (optSys)
 ├── .feasible (x, y) ──▶ ★ Optimal（強双対性 cᵀx = bᵀy ＆大域的最適性の証明付き）
 └── .infeasible w
      └── farkasConstructive (主問題 primalSys)
           ├── .infeasible yp ──▶ ★ Infeasible（Farkas 証明書付き）
           └── .feasible x0
                └── farkasConstructive (双対問題 dualSys)
                     ├── .feasible y0 ──▶ False.elim（上の強双対性補題により起こり得ない！）
                     └── .infeasible yd ──▶ ★ Unbounded（yd の前半 d が半直線：d ≥ 0, Ad ≤ 0, cᵀd > 0！）
```

> **最後の「双対問題の Farkas 証明書 `yd` がなぜ非有界の方向ベクトル `d` になるの？」**
> 双対問題 $-A^T y \le -c,\; -y \le 0$ に Farkas の補題を適用して得られる証明書 $y_d = (d, s) \ge 0$ は：
> - 列和 $= 0$: $-A d - s = 0 \implies A d = -s \le 0$
> - 右辺和 $< 0$: $-c^T d < 0 \implies c^T d > 0$
> まさに $d \ge 0,\; Ad \le 0,\; c^T d > 0$！主実行可能解 $x_0$ から $x(t) = x_0 + t d$ へ伸ばせば、任意の上界 $M$ を超えられることが直ちに証明できます（[L1525-L1557](../LeanSandbox/Farkas.lean#L1525-L1557)）。

---

## 振り返りまとめ

- `Farkas.lean` は `Fin n → Rat`（長さ保証付きベクトル）と `sumFin` / `dotFin` を土台に、配列の範囲外チェックを型レベルで消している。
- **Fourier–Motzkin 消去法 (`fourierMotzkin`)** は、各不等式にレシピ `cert` を付けた `TrackedIneq` を保ちながら変数を $n \to 0$ へ減らし、矛盾なら `cert` が Farkas 証明書、矛盾なしなら帰り道で `chooseBetween` により解 $x$ を復元する。
- すべてを `Type` 宇宙の `def` として書いているため、証明そのものが `#eval` で動く（かつ必ず停止する）LP ソルバーになっている。
- 主・双対・逆弱双対をまとめた `optSys` と、$\lambda > 0 / \lambda = 0$ の 2 ケースで矛盾を出す強双対性補題により、Farkas の補題 1 本から LP の 3 分類すべてが導かれる。

次は [第 3 章：証明書検証の仕組みとコード解説（`LPCertificate.lean`）](guide-03-certificate.md) へ進みましょう！
