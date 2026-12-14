# 線形計画問題（シンプレクス法と Farkas の補題）学習ノート

このノートは、線形計画問題 (LP) を解く **2 つのアプローチ** と、Lean 4 での形式証明の書き方・設計の違いをあとから振り返るためのまとめです。

---

## 1. 対象コード

- シンプレクス法（実装）: [LeanSandbox/Simplex.lean](../LeanSandbox/Simplex.lean)
- シンプレクス法の健全性証明: [LeanSandbox/SimplexProof.lean](../LeanSandbox/SimplexProof.lean)
- 二者択一の定理（Farkas の補題）の構成的証明と LP ソルバー: [LeanSandbox/Farkas.lean](../LeanSandbox/Farkas.lean)

---

## 2. 2 つのアプローチの比較

| 観点 | シンプレクス法 (`Simplex.lean` + `SimplexProof.lean`) | Farkas の補題 (`Farkas.lean`) |
|---|---|---|
| 実装と証明の分離 | アルゴリズム (`solve`) を書き、あとから健全性を `theorem` で証明 | **構成的証明 (`def`) そのものが実行可能なアルゴリズム** |
| 停止性の扱い | `maxIter` (fuel) を引数に取る（健全性のみ証明） | 変数数 `n` に関する構造的帰納法で **必ず停止**（fuel 不要） |
| 得られる保証 | 最適性 (`solve_optimal_sound`)・非有界性・実行不能性 | 最適解 + **双対最適解 & 強双対性** / Farkas 証明書 / 非有界半直線 |
| 計算効率 | 実用的（ピボットで頂点を辿る） | 教育・理論向け（Fourier–Motzkin は最悪で制約数が急増） |

---

## 3. Lean 4 での重要なポイント

### 3.1 命令的実装 vs 証明しやすい純粋関数的実装

- `Id.run do` や `for` ループ、`Array.set!` で書くと実行はできても、証明時にモナドや境界条件の展開が大変になる。
- `Array.ofFn` や構造的再帰（`Nat` や `List` の帰納法）で書くと、サイズ保存や要素公式が `simp` 1 発で取り出せ、**実行可能なコードのまま直接証明できる**。

### 3.2 `Prop` vs `Type`：なぜ構成的証明から動くアルゴリズムが得られるのか

- `theorem ... : (∃ x, ...) ∨ (∃ y, ...)` のように **`Prop` 宇宙** で証明すると、Lean はコンパイル時に証明を消去（proof erasure）するため、解を `#eval` で取り出せない。
- 代わりに **`Type` 宇宙** のデータ型（データ＋正しさの証明を同梱した `inductive` 型）を返す `def` として書くと、証明そのものが実行可能プログラム（proof-carrying solver）になる。

```lean
-- Type 宇宙なので #eval で実行して x や y を取り出せる！
inductive FarkasResult {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) : Type where
  | feasible (x : Fin n → Rat) (hx : SatisfiesSys A b x)
  | infeasible (y : Fin m → Rat)
      (hy_nn : ∀ i, 0 ≤ y i)
      (hy_A : ∀ j : Fin n, sumFin (fun i => y i * A i j) = 0)
      (hy_b : sumFin (fun i => y i * b i) < 0)
```

> **補足**: `#print axioms` で `Classical.choice` が表示される場合でも、それが「`Prop` の証明ステップ内部（例: `grind` の証明生成）」のみで使われている限り、`Type` 側の計算部分は `noncomputable` にならず `#eval` でそのまま実行できる。

---

## 4. 証明の核となる仕組み

### 4.1 シンプレクス法の健全性 (`SimplexProof.lean`)

1. **タブロー不変条件 (`ValidTableau`)**:
   - サイズ整合性 (`WellFormed`)、基底列が単位ベクトルかつ目的行の基底係数が 0 (`CanonicalBasis`)、右辺非負 (`PrimalFeasible`)。
2. **ピボットの保存性**:
   - 基本行変形は制約方程式の解集合を完全に保存（`pivot_satisfies_iff`）し、実行可能解に対する目的関数値も変えない（`pivot_obj_invariant`）。
3. **最適性**:
   - 目的行の係数がすべて $r_j \ge 0$ なら、任意の非負解 $v \ge 0$ に対して $z(v) = z_0 - \sum r_j v_j \le z_0$。
4. **非有界性**:
   - $r_c < 0$ かつ列 $c$ がすべて $a_{i, c} \le 0$ なら、半直線 $v(t) = v^* + t \cdot d$ で任意の上界 $M$ を超えられる。
5. **実行不能性**:
   - Phase 1 の目的関数 $w = -\sum a_k \le 0$ の最適値が負なら、元の実行可能解が存在すれば $w = 0$ を達成するはずなので矛盾。

### 4.2 二者択一の定理から LP ソルバーを導く流れ (`Farkas.lean`)

1. **追跡付き Fourier–Motzkin 消去法 (`farkasConstructive`)**:
   - 各不等式に「元の $m$ 本の不等式のどの非負線形結合から作られたか」を表す証明書 `cert : Fin m → Rat` を持たせる（`TrackedIneq`）。
   - 末尾変数 $x_n$ の係数符号で 3 分類（正→上界、負→下界、ゼロ→そのまま）し、正負のペアを足して $x_n$ を消去する。
   - $n = 0$ で $0 \le \text{rhs} < 0$ が出ればその `cert` がそのまま **Farkas 証明書 $y$**。すべて $0 \le \text{rhs}$ なら、下界の最大値と上界の最小値の間から $x_n$ を逆順に選んで **解 $x$** を復元する。
2. **LP 最適化への帰着 (`solveLPByFarkas`)**:
   - 主実行可能性 ($Ax \le b,\; x \ge 0$)、双対実行可能性 ($A^T y \ge c,\; y \ge 0$)、逆弱双対条件 ($b^T y \le c^T x$) をまとめた連立系 `optSys` に `farkasConstructive` を適用する。
   - **解 $(x, y)$ が出た場合**: 弱双対性 $c^T x \le b^T y$ と合わせて強双対性 $c^T x = b^T y$ が成り立ち、$x$ は大域的最適解、$y$ は双対最適解（最適性の証明書）になる。
   - **解が出なかった場合**:
     - 主問題単体に `farkasConstructive` を適用 → 実行不能ならそのまま **Infeasible**。
     - 主実行可能解 $x_0$ があるなら双対問題単体に適用 → 反証ベクトル $d$ が $d \ge 0,\; Ad \le 0,\; c^T d > 0$ を満たす **非有界の方向ベクトル** になる（主・双対ともに実行可能なのに `optSys` が実行不能になるケースは強双対性補題 `optSys_not_infeasible_of_primal_dual` により `False` で排除）。

---

## 5. 振り返りまとめ

- 線形計画法の健全性証明は「タブロー不変条件＋基本行変形の同値性＋弱双対性」で完全に形式化できる。
- 二者択一の定理（Farkas の補題）を `Type` 宇宙で構成的に証明すると、証明そのものが **必ず停止する証明付き LP ソルバー** になる。
- 追跡付き Fourier–Motzkin 消去法は「消去しながら証明書 `cert` を合成し、戻り道で解 $x$ を復元する」構造になっており、Lean での帰納的証明と非常に相性が良い。
- 主問題・双対問題・逆弱双対条件の連立系に Farkas の補題を適用することで、強双対性定理と LP の 3 分類（最適／実行不能／非有界）を一度に導出できる。
