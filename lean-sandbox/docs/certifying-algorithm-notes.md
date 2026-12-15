# 証明書検証 (Certifying Algorithm / Result Checking) 学習ノート

このノートは、形式証明における第 3 の主要アーキテクチャである **証明書検証 (Certifying Algorithm / Result Checking)** の考え方と、[LPCertificate.lean](../LeanSandbox/LPCertificate.lean) の実装ポイントを振り返るためのまとめです。

---

## 1. 対象コード

- 証明書検証器 + 未検証シンプレクス法: [LeanSandbox/LPCertificate.lean](../LeanSandbox/LPCertificate.lean)
- 既存の比較対象:
  - 事後検証 (Extrinsic): [LeanSandbox/Simplex.lean](../LeanSandbox/Simplex.lean) + [LeanSandbox/SimplexProof.lean](../LeanSandbox/SimplexProof.lean)
  - 構成的証明 (Correct-by-Construction): [LeanSandbox/Farkas.lean](../LeanSandbox/Farkas.lean)

---

## 2. 一言での要約とたとえ

> **「解く人（Solver）は一切信用せず、答え＋根拠（Certificate）だけを出させて、超シンプルな採点係（Verifier）だけを数学的に証明する」**

- **たとえ（素因数分解・パズル）**:
  - 大きな数を素因数分解する高速アルゴリズムの正しさを証明するのは大変だが、「返ってきた因数を掛けて元の数に戻るか」をチェックする採点係の正しさは数行で証明できる。
- **LP（線形計画法）の場合**:
  - シンプレクス法のピボット手順を丸ごと証明するには 3,000 行以上必要。
  - しかし **「最適解 $x$ と双対解 $y$ が弱双対性の等号 $c^T x = b^T y$ を満たすか」** を検算するだけなら、線形代数と弱双対性の数十行の証明だけで大域的最適性が 100% 保証できる。

---

## 3. 3 つの形式検証アプローチの比較

このリポジトリにある 3 つの LP 実装を並べると、それぞれの得手不得手がはっきり分かります。

| 観点 | ① 事後検証 (`SimplexProof.lean`) | ② 構成的証明 (`Farkas.lean`) | ③ 証明書検証 (`LPCertificate.lean`) |
|---|---|---|---|
| **何を証明するか** | ソルバーの実装全体 | 存在定理そのもの（証明＝計算） | **小さな検証器 (`verifyCert`) だけ** |
| **証明コード量 (TCB)** | 約 3,200 行 | 約 1,630 行 | **約 195 行**（ソルバーの証明は **0 行**） |
| **ソルバーの書き方** | 証明しやすい純粋関数に制限される | 帰納法に沿う必要あり（指数爆発） | **`Id.run do` / `for` / `Array.set!` など自由**（外部 C++/Rust ソルバーも可） |
| **高速性・スケーラビリティ** | 高い（シンプレクス法） | 低い（Fourier–Motzkin） | **非常に高い**（Beale の 4 変数問題も一瞬） |
| **弱点・トレードオフ** | アルゴリズムを変えるたびに証明を書き直す必要がある | 実用サイズの入力には向かない | **完全性（必ず `some` を返す保証）はない**。未検証ソルバーにバグがあると `none`（拒否）で止まる（ただし**嘘の答えを通すことは絶対にない**） |

---

## 4. `LPCertificate.lean` の設計ポイント

### 4.1 TCB（信頼計算基盤）と Untrusted の明確な分離

- **TCB（31〜225 行）**: ここだけが正しさの根拠。
  - `LPCert m n`: `Prop` を一切含まない純粋なデータ型（外部ツールからの入出力に対応可能）。
  - `verifyCert`: 証明書を受け取り、条件を多項式時間で検算し、通過したら `Option (LPSolution A b c)` の `some` として **Lean カーネルが保証する証明オブジェクト** を生成する（Proof-Producing Validator）。
- **Untrusted（226〜462 行）**: 一切証明しない。
  - 命令型二段階シンプレクス法 `untrustedSimplexCert` を `Id.run do` + `mut` + `Array.set!` で実装。
  - 仮にここにバグが混入しても、`verifyCert` が `none` を返して弾くため、健全性は 1 ミリも損なわれない。

### 4.2 3 種類の証明書と検証条件（すべて多項式時間）

対象問題: $\max\; c^T x \;\text{ s.t. }\; Ax \le b,\; x \ge 0$

1. **最適性証明書 `LPCert.optimal x y`**
   - 検算条件: $x \ge 0,\; Ax \le b,\; y \ge 0,\; A^T y \ge c,\; c^T x = b^T y$
   - 証明の核 (`cert_optimal_sound`, 3 行): 任意の実行可能解 $x'$ に対し弱双対性より $c^T x' \le b^T y = c^T x$。
2. **実行不能性証明書 `LPCert.infeasible y`**
   - 検算条件: $y \ge 0,\; A^T y \ge 0,\; b^T y < 0$
   - 証明の核 (`cert_infeasible_sound`, 約 15 行): 仮に $x \ge 0, Ax \le b$ が存在すれば $0 \le (A^T y)^T x = y^T(Ax) \le y^T b < 0$ で矛盾。
3. **非有界性証明書 `LPCert.unbounded x0 d`**
   - 検算条件: $x_0 \ge 0,\; Ax_0 \le b,\; d \ge 0,\; Ad \le 0,\; c^T d > 0$
   - 証明の核 (`cert_unbounded_sound`, 約 25 行): 任意の $M$ に対し十分大きな $t \ge 0$ を取れば $x_0 + t d$ が実行可能かつ $c^T(x_0 + td) > M$。

### 4.3 未検証シンプレクス法から証明書を取り出すコツ

元の制約 $A_i x + s_i = b_i$ に対応するスラック変数列 `s_0 .. s_{m-1}` をタブローの列 `n .. n + m - 1` にそのまま保持しておくと、目的行の恒等式から以下がそのまま読み取れる：

- **Phase 1 終了時 (`w_0 < 0`)**: スラック列の目的行係数 `obj[n + i]` ＝ **Farkas 証明書 $y$**
- **Phase 2 終了時（最適）**: スラック列の目的行係数 `obj[n + i]` ＝ **双対最適解 $y$**
- **Phase 2 非有界時（入る列 `p`）**: 現在の基底解が $x_0$、列 `p` を $+1$・基底行 $i$ を $-T_{i,p}$ としたベクトルが **半直線 $d$**

### 4.4 `if h : ... then` による Proof-Producing Validator

Lean 4 では `Decidable` インスタンス（`instDecidableForallFin`）を用意すると、

```lean
if hx_nn : ∀ j : Fin n, 0 ≤ x j then
  ...
```

のように **計算としての条件分岐** と **証明項 `hx_nn` の取得** を同時に行える。これにより、実行可能な検算コード (`#eval` 可能) から直接 `LPSolution` の証明オブジェクトを組み立てられる。

---

## 5. 実世界での応用例

このパターンは現代の形式検証ツールで広く使われている：

- **SAT ソルバーの検証**: CaDiCaL / Kissat 等の超高速 C++ ソルバーが UNSAT 証明書（DRAT / LRAT）を出力し、Lean / Coq / CakeML で検証済みのチェッカーが検算する（Lean 4 の `bv_decide` タクティクもこの仕組み）。
- **SMT ソルバーの証明再構成**: Z3 / cvc5 の出力証明書（Alethe / LFSC）を Lean / Isabelle のカーネルで再検証する（`lean-smt` 等）。
- **数値最適化・定理証明**: 外部の浮動小数点 LP ソルバー（HiGHS / GLPK 等）の解を有理数丸め・精密化して証明書検証器に通すことで、巨大な線形不等式を形式証明する。

---

## 6. 振り返りまとめ

- 証明書検証は「**ソルバーを TCB から追い出し、検証器だけを形式証明する**」アプローチで、証明コストを桁違いに削減できる（今回 3,200 行 → 約 195 行）。
- ソルバー側は `Id.run do` / `for` / `Array.set!` の命令型や外部ツールを自由に使えるため、実用速度と数学的保証を両立できる。
- 代償として「ソルバーが常に正しい証明書を出せること（完全性）」は保証しないが、**誤った答えに証明を与えてしまうこと（健全性違反）は数学的に絶対に起きない**。
- Lean 4 では `Decidable` + `if h : P then ...` により、「計算可能な検算」と「証明オブジェクトの生成」を 1 つの関数 `verifyCert` に綺麗に統合できる。
