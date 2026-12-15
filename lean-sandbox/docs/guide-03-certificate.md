# 第 3 章：証明書検証の仕組みとコード徹底解説（`LPCertificate.lean`）

この章では、[LeanSandbox/LPCertificate.lean](../LeanSandbox/LPCertificate.lean)（571 行、うち証明部分はわずか約 195 行）を **1 ブロックずつ実コード付きで徹底解説** します。

---

## 第 1 部：証明書検証の発想と「TCB」

### 1.1 「解く人」ではなく「採点係」だけを証明する

第 1 章・第 2 章の振り返り：
- **第 1 章 (`SimplexProof.lean`)**: 速いシンプレクス法の中身を丸ごと証明 → **3,201 行**かかった。
- **第 2 章 (`Farkas.lean`)**: 証明そのものをアルゴリズムにした → 停止性まで完全だが、指数爆発して遅い。

第 3 章の **証明書検証（Certifying Algorithm / Result Checking）** は、この両方の弱点を解決する実務の王道パターンです：

1. **ソルバー（解く人）は一切証明しない（Untrusted）**:
   普通のプログラミング言語のように `for` ループ・書き換え（`mut`）・外部ライブラリ（C++ / Rust / Python）など、何でも使って最速で答えと「証拠（証明書）」を計算させる。
2. **検証器（採点係）だけを Lean で形式証明する（TCB: Trusted Computing Base）**:
   「返ってきた答えと証明書が、ある簡単なチェックをすべて通れば、数学的に 100% 正しい」ことだけを数十〜百数十行で証明する。

### 1.2 「健全性」と「完全性」のトレードオフ（なぜ返り値が `Option` なの？）

`solveWithCert` の返り値の型は `Option (LPSolution A b c)` です：

- **`some sol` が返ったとき（健全性 / Soundness）**:
  `sol` の中には **Lean カーネルが認めた完全な数学的証明** が入っている。未検証ソルバーがどれだけバグだらけでも、**嘘の答えに対して `some` が返ることは数学的に絶対に起こらない**。
- **`none` が返ったとき（完全性 / Completeness の放棄）**:
  未検証ソルバーにバグがあったか、反復回数が足りなかったかで「正しい証明書を作れなかった」ことを意味する。ただし「間違った答えを正しいと誤認する」のではなく、安全に拒否して止まる。

---

## 第 2 部：TCB（証明済み検証器・L31–L225）を 1 行ずつ読む

ここからの約 195 行だけが、このファイルの中で「正しさを数学的に保証している部分」です。

### 2.1 証明書データ型 `LPCert`（[L37-L43](../LeanSandbox/LPCertificate.lean#L37-L43)）

```lean
inductive LPCert (m n : Nat) : Type where
  | optimal (x : Fin n → Rat) (y : Fin m → Rat)
  | infeasible (y : Fin m → Rat)
  | unbounded (x0 : Fin n → Rat) (d : Fin n → Rat)
```

「解く人」が提出する答案用紙です。`Prop`（証明）を 1 つも含まず、**純粋な分数ベクトルだけ** でできています。
- `.optimal x y`: 主解 $x$ と双対解 $y$
- `.infeasible y`: Farkas 証明書 $y$
- `.unbounded x0 d`: 実行可能点 $x_0$ と改善半直線 $d$

---

### 2.2 `Decidable` って何？ — `decForallFinAux` の仕組み（[L47-L70](../LeanSandbox/LPCertificate.lean#L47-L70)）

Lean の世界には、次の 2 つの「真偽」があります：
- `Bool`（`true` / `false`）: コンピュータが計算で出す単なるビット。理由は覚えていない。
- **`Decidable P`**: 「`P` が成り立つか計算で判定できる」という型で、次の 2 択のどちらかを持つ：
  - `isTrue (h : P)` — 「はい！しかも **これが `P` の証明 `h` です**」
  - `isFalse (h : ¬ P)` — 「いいえ！しかも **これが `P` が嘘である証明 `h` です**」

いま検証したい条件は `∀ j : Fin n, 0 ≤ x j` のような「`Fin n` 上の全称量化」です。
$n = 3$ なら $j = 0, 1, 2$ の **有限個** しかないので、1 個ずつ調べれば必ず `isTrue` か `isFalse` が決まります。それを実装しているのが `decForallFinAux` です：

```lean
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
        isTrue fun i hi => by ...
```

動きを $n = 2$（$i = 0, 1$ をチェック）でトレースしてみましょう：
1. `k = 0`: 「$i < 0$ なる $i$ について $P(i)$」は対象が 0 個なので無条件で `isTrue`（空虚な真）。
2. `k = 1`: まず `k = 0`（OK）を確認し、次に `P 0` を判定する。ダメなら「$0$ で反例があった」という証拠付きで `isFalse`。OK なら「$i < 1$（つまり $i = 0$）は全部 OK」という証拠付きで `isTrue`。
3. `k = 2`: `k = 1`（$i = 0$ は OK）を確認し、次に `P 1` を判定する。両方 OK なら「$i = 1$ なら `hk_true`、それ以外（$i < 1$）なら `hprev`」と場合分けして、「$i < 2$ すべてで $P(i)$」の証明を組み立てて `isTrue` を返す！

最後の `instance instDecidableForallFin`（[L66-L70](../LeanSandbox/LPCertificate.lean#L66-L70)）を登録しておくと、以降 Lean は `if h : ∀ i : Fin n, ... then` と書くだけで自動的にこの判定関数を呼び出してくれます！

---

### 2.3 3 つの健全性補題（[L74-L153](../LeanSandbox/LPCertificate.lean#L74-L153)）

#### ① 最適性：`cert_optimal_sound`（[L75-L82](../LeanSandbox/LPCertificate.lean#L75-L82)）

```lean
theorem cert_optimal_sound {m n : Nat}
    {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat}
    {x : Fin n → Rat} {y : Fin m → Rat}
    (hy : IsDualFeasible A c y) (hstrong : dotFin c x = dotFin b y) :
    ∀ x', IsPrimalFeasible A b x' → dotFin c x' ≤ dotFin c x := by
  intro x' hx'
  rw [hstrong]
  exact weak_duality hx' hy
```

- `intro x' hx'`: 任意の主実行可能解 $x'$ を持ってくる。
- `rw [hstrong]`: ゴール `dotFin c x' ≤ dotFin c x` の右辺を `dotFin b y` に書き換える。
- `exact weak_duality hx' hy`: 第 2 章の弱双対性 $c^T x' \le b^T y$ そのものなので 1 行で完了！

#### ② 実行不能性：`cert_infeasible_sound`（[L85-L110](../LeanSandbox/LPCertificate.lean#L85-L110)）

```lean
  intro x ⟨hx_nn, hAx⟩
  have h1 : 0 ≤ sumFin (fun j => sumFin (fun i => y i * A i j) * x j) :=
    sumFin_nonneg (fun j => Rat.mul_nonneg (hy_AT j) (hx_nn j))
  have h2 : sumFin (fun j => sumFin (fun i => y i * A i j) * x j) =
      sumFin (fun i => y i * dotFin (A i) x) := by ... -- sumFin_comm で和の順序交換！
  have h3 : sumFin (fun i => y i * dotFin (A i) x) ≤ dotFin b y := by
    rw [dotFin_comm]
    exact sumFin_le_sumFin (fun i => Rat.mul_le_mul_of_nonneg_left (hAx i) (hy_nn i))
  have h0_le_by : 0 ≤ dotFin b y := Rat.le_trans h1 (by rw [h2]; exact h3)
  exact rat_lt_irrefl (rat_lt_of_le_of_lt h0_le_by hy_b)
```

数式に直すと、背理法の 1 本道です：
$$0 \;\underbrace{\le}_{\texttt{h1}}\; \sum_j \left(\sum_i y_i A_{ij}\right) x_j \;\underbrace{=}_{\texttt{h2}}\; \sum_i y_i (A_i \cdot x) \;\underbrace{\le}_{\texttt{h3}}\; b^T y \;\underbrace{<}_{\texttt{hy\_b}}\; 0 \quad \Longrightarrow \quad 0 < 0 \text{（矛盾！）}$$

#### ③ 非有界性：`cert_unbounded_sound`（[L113-L153](../LeanSandbox/LPCertificate.lean#L113-L153)）

任意の目標値 $M : \mathbb{Q}$ に対し、ステップ幅 $t$ を

$$t \;=\; \begin{cases} 0 + 1 = 1 & (M < c^T x_0 \text{ のとき}) \\ \dfrac{M - c^T x_0}{c^T d} + 1 & (c^T x_0 \le M \text{ のとき}) \end{cases}$$

とおき、$x(t) = x_0 + t d$ を作ります（[L122-L130](../LeanSandbox/LPCertificate.lean#L122-L130)）。
- どちらのケースでも $t \ge 0$（`ht_nn`）。
- $x(t)_j = (x_0)_j + t d_j \ge 0$、かつ $A_i \cdot (x_0 + t d) = A_i \cdot x_0 + t (A_i \cdot d) \le b_i + 0 = b_i$（実行可能！）。
- 目的関数値 $c \cdot (x_0 + t d) = c^T x_0 + t (c^T d)$ は：
  - $M < z_0$ のとき: $z_0 + 1 \cdot (c^T d) > z_0 > M$
  - $z_0 \le M$ のとき: $z_0 + \left(\frac{M - z_0}{c^T d} + 1\right)(c^T d) = z_0 + (M - z_0) + c^T d = M + c^T d > M$！

---

### 2.4 `verifyCert` の `if h : P then` の魔法（[L165-L207](../LeanSandbox/LPCertificate.lean#L165-L207)）

```lean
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
```

**ここが Lean 4 の最もエレガントなポイントです！**
- 普通の `if cond then` だと、`then` 節の中に入っても「`cond` が成り立っているという数学的証拠」が手に入りません。
- **`if h : P then`**（依存条件分岐 / `dite`）を使うと、さきほどの `Decidable P` が走って `isTrue h` が返った瞬間に、**「実際に数字を計算して確認した」という事実がそのまま証明変数 `h : P` に変換されます！**
- 5 つの関門（`hx_nn`, `hx_Ax`, `hy_nn`, `hy_AT`, `hstrong`）をすべて通過すると、その場で `LPSolution.optimal` の全フィールドが埋まり、**「計算しただけなのに完全な数学的証明オブジェクトが手に入る」** のです。

---

## 第 3 部：未検証ソルバー `untrustedSimplexCert` と証明書抽出のカラクリ（L226–L462）

ここからは証明 0 行です。`Id.run do` を使って、Python や C のように `let mut` と `for` ループと `Array.set!` で書いています。

### 3.1 スラック列の配置ルール（[L354-L386](../LeanSandbox/LPCertificate.lean#L354-L386)）

対象は標準形 $Ax \le b,\; x \ge 0$ です。各行 $i$ にスラック変数 $s_i \ge 0$ を入れて $A_i x + s_i = b_i$ とします。

```text
列番号:  [ 0 .. n-1 ]   [ n .. n+m-1 ]        [ n+m .. totalVars-1 ]   [ totalVars ]
中身:      決定変数 x     スラック変数 s_0..s_{m-1}       人為変数 a         右辺 RHS
```

- $b_i \ge 0$ の行: そのまま $A_i x + s_i = b_i$（初期基底は $s_i$）。
- $b_i < 0$ の行: 両辺に $-1$ を掛けて人為変数 $a_k$ を足し、$-A_i x - s_i + a_k = -b_i \ge 0$（初期基底は $a_k$）。
  - **注目！** 符号を元に戻して書くと $A_i x + s_i - a_k = b_i$、つまり **$s_i = b_i - A_i x + a_k$** という関係が全行で統一されています！

---

### 3.2 具体例で完全トレース：3 パターンの証明書がどう取り出されて検証されるか

#### トレース A：最適解＋双対解（`lp1`＝パン屋さんの問題）

- 問題: $\max 3x_0 + 2x_1$ s.t. $x_0 + x_1 \le 4,\; 2x_0 + x_1 \le 5,\; x \ge 0$
- `untrustedSimplexCert` の Phase 2 最終タブローの目的行は（第 1 章の通り）:
  `obj = [0, 0, 1, 1 | 9]`（列は `x0, x1, s0, s1 | rhs`）
- 抽出（[L443-L445](../LeanSandbox/LPCertificate.lean#L443-L445)）:
  - `x` = 基底解 = `[1, 3]`
  - `y` = スラック列 `obj[2], obj[3]` = **`[1, 1]`**
  - 返す証明書: `LPCert.optimal [1, 3] [1, 1]`
- **`verifyCert` の 5 関門を実際に検算！**:
  1. $x \ge 0$: $1 \ge 0,\; 3 \ge 0$ → **OK**
  2. $Ax \le b$: $1+3 = 4 \le 4$、$2(1)+3 = 5 \le 5$ → **OK**
  3. $y \ge 0$: $1 \ge 0,\; 1 \ge 0$ → **OK**
  4. $A^T y \ge c$: 列 0 は $1(1)+1(2) = 3 \ge 3$、列 1 は $1(1)+1(1) = 2 \ge 2$ → **OK**
  5. $c^T x = b^T y$: 左辺 $3(1)+2(3) = 9$、右辺 $4(1)+5(1) = 9$ → **OK！`some (.optimal ...)` 返却！**

#### トレース B：実行不能の Farkas 証明書（`lp4`）

- 問題: $x_0 + x_1 \le 2,\; -x_0 - x_1 \le -5,\; x \ge 0$
- 行 0 ($b_0 = 2 \ge 0$): $x_0 + x_1 + s_0 = 2$（基底: $s_0$）
- 行 1 ($b_1 = -5 < 0$, 反転＋人為変数 $a_0$): $x_0 + x_1 - s_1 + a_0 = 5$（基底: $a_0$）
- Phase 1 目的行: $w + a_0 = 0$ から行 1 を引いて `[-1, -1, 0, +1, 0 | -5]`
- ピボット 1 回（列 0 × 行 0）後の目的行: **`[0, 0, +1, +1, 0 | -3]`**（列は `x0, x1, s0, s1, a0 | rhs`）
- 全係数 $\ge 0$ で Phase 1 終了、`obj[totalVars] = -3 < 0`！
- 抽出（[L398-L399](../LeanSandbox/LPCertificate.lean#L398-L399)）:
  - `y` = スラック列 `obj[2], obj[3]` = **`[1, 1]`**
  - 返す証明書: `LPCert.infeasible [1, 1]`
- **`verifyCert` の 3 関門を実際に検算！**:
  1. $y \ge 0$: $1 \ge 0,\; 1 \ge 0$ → **OK**
  2. $A^T y \ge 0$: 列 0 は $1(1) + 1(-1) = 0 \ge 0$、列 1 は $1(1) + 1(-1) = 0 \ge 0$ → **OK**
  3. $b^T y < 0$: $2(1) + (-5)(1) = -3 < 0$ → **OK！`some (.infeasible ...)` 返却！**

#### トレース C：非有界の半直線 `(x0, d)`（`lp3`）

- 問題: $\max 2x_0 + x_1$ s.t. $x_0 - x_1 \le 1,\; x \ge 0$
- 初期タブロー（列 `x0, x1, s0 | rhs`）:
  - 行 0（基底 $s_0$）: `[1, -1, 1 | 1]`
  - 目的行: `[-2, -1, 0 | 0]`
- ピボット 1 回目: 列 0 ($x_0$) が入り、行 0 ($s_0$) が出る → 頂点 $(1, 0)$ へ移動！
  - 行 0（基底 $x_0$）: `[1, -1, 1 | 1]`
  - 目的行: `[0, -3, 2 | 2]`
- ピボット 2 回目: 入る列は列 1 ($x_1$、係数 $-3 < 0$)。しかし行 0 の列 1 は **$-1 \le 0$**（正の要素がない！）→ **非有界発見！**
- 抽出（[L447-L459](../LeanSandbox/LPCertificate.lean#L447-L459)）:
  - `x0` = 現在の基底解 = **`[1, 0]`**
  - `d`: 入る列 1 ($x_1$) は $+1$、基底変数 $x_0$（行 0）は $-(\text{行0列1}) = -(-1) = +1$ → **`d = [1, 1]`**！
  - 返す証明書: `LPCert.unbounded [1, 0] [1, 1]`
- **`verifyCert` の 5 関門を実際に検算！**:
  1. $x_0 \ge 0$: $[1, 0] \ge 0$ → **OK**
  2. $A x_0 \le b$: $1 - 0 = 1 \le 1$ → **OK**
  3. $d \ge 0$: $[1, 1] \ge 0$ → **OK**
  4. $A d \le 0$: $1 - 1 = 0 \le 0$ → **OK**
  5. $c^T d > 0$: $2(1) + 1(1) = 3 > 0$ → **OK！`some (.unbounded ...)` 返却！**

---

### 3.3 異常系テスト：偽の証明書はどこで弾かれる？（[L550-L569](../LeanSandbox/LPCertificate.lean#L550-L569)）

パン屋さんの問題 `lp1` に対して、わざとバグのある証明書を 3 つ作って `checkCert` に通しています：

1. **`fakeOptimalCert = .optimal [0, 0] [0, 0]`**（実行可能だが最適でない点）
   - 関門 1〜3 ($x \ge 0, Ax \le b, y \ge 0$) は通るが、関門 4 の $A^T y \ge c$（$0 \ge 3$）で **即座に `none`（拒否）**！
2. **`fakeInfeasibleCert = .infeasible [1, 1]`**（本当は解がある問題に「解なし」と嘘をつく）
   - 関門 1〜2 ($y \ge 0, A^T y \ge 0$) は通るが、関門 3 の $b^T y < 0$（$4 + 5 = 9 < 0$）で **即座に `none`（拒否）**！
   - 数学的にも `lp1` に解 $(1, 3)$ がある以上、どんな $y$ を捏造しても絶対に 3 関門を突破できません。
3. **`fakeUnboundedCert = .unbounded [0, 0] [1, 0]`**（壁にぶつかる方向を「非有界」と嘘をつく）
   - 関門 4 の $Ad \le 0$（$1 \le 0$）で **即座に `none`（拒否）**！

---

### 3.4 外部ツールへの差し替え：`solveWithOracle`（[L480-L484](../LeanSandbox/LPCertificate.lean#L480-L484)）

```lean
def solveWithOracle {m n : Nat}
    (oracle : (Fin m → Fin n → Rat) → (Fin m → Rat) → (Fin n → Rat) → LPCert m n)
    (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat) :
    Option (LPSolution A b c) :=
  verifyCert A b c (oracle A b c)
```

`oracle` は「答えを予想してくれる黒箱（オラクル）」という意味です。
将来、外部の超高速ソルバー（SciPy / HiGHS / 自分で書いた Rust コードなど）から返ってきた `(x, y)` を渡すだけで、**Lean の証明を 1 行も書き足さずに 100% の数学的保証** を与えることができます。

---

## 第 4 部：3 つの検証アプローチ総まとめ

| 観点 | ① 事後検証 (`SimplexProof.lean`) | ② 構成的証明 (`Farkas.lean`) | ③ 証明書検証 (`LPCertificate.lean`) |
|---|---|---|---|
| **何を証明するか** | ソルバー本体すべて | 存在定理そのもの（証明＝計算） | **小さな採点係 `verifyCert` のみ** |
| **証明コード量 (TCB)** | **3,201 行** | **1,634 行** | **約 195 行**（ソルバーは 0 行） |
| **計算速度** | 速い（シンプレクス法） | 遅い（Fourier–Motzkin） | **非常に速い**（Beale 4変数も一瞬） |
| **停止性・完全性** | fuel 付き（健全性のみ） | **完全保証**（必ず止まり必ず解を返す） | 健全性のみ（失敗時は `none`） |
| **向いている実務用途** | OS カーネル、コンパイラ、暗号実装 | 数学定理、小規模で絶対失敗不可な処理 | **SAT / SMT / LP ソルバー、数値最適化** |

---

## 振り返りまとめ

- **証明書検証**は「未検証の高速ソルバー」と「極小の証明済み検証器（TCB）」を分離し、証明コストを桁違いに減らす実戦テクニック。
- `Decidable` インスタンス（`instDecidableForallFin`）と `if h : P then` を組み合わせることで、**有限回の計算チェックから直接 Lean の証明オブジェクトを生成**できる。
- 最適性（3 行）・実行不能性（背理法）・非有界性（半直線）のすべてが高校〜大学 1 年の線形代数だけで証明でき、未検証ソルバーが嘘をついても必ず `none` で弾かれる。
- タブローのスラック列をそのまま保持すると、Phase 2 の `obj[n + i]` が双対解 $y$、Phase 1 の `obj[n + i]` が Farkas 証明書 $y$ としてそのまま抽出できる。
