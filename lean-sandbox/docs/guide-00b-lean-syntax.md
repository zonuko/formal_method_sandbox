# 準備編：このプロジェクトで使う Lean 4 文法・タクティク完全ガイド

第 1 章〜第 3 章のコード（`Simplex.lean` / `SimplexProof.lean` / `Farkas.lean` / `LPCertificate.lean`）を読むときに、**「あ、この記号なんだっけ？」「このタクティク何してるの？」とならないための辞書兼チュートリアル**です。

> **方針**: 一般的な Lean の全仕様ではなく、**このリポジトリのコードに実際に登場する文法とタクティクだけ**に絞って、つまずきやすいポイント（「カッコの違い」「`=` と `==`」「`⟨...⟩`」「`↓reduceIte`」など）を丁寧に噛み砕きます。

---

## 1. 引数の 3 種類のカッコ：`()`・`{}`・`[]`

定理や関数の宣言を見ると、3 種類のカッコが並んでいてギョッとします。

```lean
theorem dot_congr {a b : Array Rat} {x y : Nat → Rat} {n : Nat}
    (ha : ∀ j < n, a.getD j 0 = b.getD j 0)
    (hx : ∀ j < n, x j = y j) : ...

def decForallFinAux {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)] : ...
```

| カッコ | 名前 | 意味 | 呼び出すとき |
|---|---|---|---|
| `(x : T)` | **明示引数** | 普通に手で渡す引数 | 必ず渡す |
| `{x : T}` | **暗黙引数** | 他の引数から型推論できるので**省略できる**引数 | 書かなくて OK！もし明示したいときだけ `(n := 3)` のように名前付きで渡す |
| `[Inst]` | **型クラス引数** | 「この型はこういう機能（例：`Decidable`）を持っている」という**お墨付き** | Lean が裏で自動検索して埋めてくれる |

**読み飛ばしのコツ**: 定理の主張をざっくり読みたいときは、`{...}` は「前提となる変数宣言（$a, b$ を配列、$n$ を自然数とするとき…）」、`[...]` は「判定可能であるとする」くらいの気持ちで読めば OK です。

---

## 2. 見た目が似ていて超つまずく「記号ペア」

### ① `=` と `==`、`∧` と `&&`（`Prop` vs `Bool`）

Lean では **「数学の命題 (`Prop`)」** と **「プログラムの真偽値 (`Bool`)」** を厳密に区別します。

| 意味 | 数学の命題 (`Prop`：証明の対象) | プログラムの計算 (`Bool`：`true` / `false`) |
|---|---|---|
| 等しい | `a = b` | `a == b` |
| 等しくない | `a ≠ b` | `a != b` |
| かつ | `P ∧ Q` | `b1 && b2` |
| または | `P ∨ Q` | `b1 \|\| b2` |
| 否定 | `¬ P` | `!b` |

- `if` 文の中ではどちらも書けます（`Prop` が `Decidable` なら自動判定してくれるため）。
- `#guard`（テストアサーション）は `Bool` を要求するので `#guard solve example1 == ...` のように `==` を使います。

### ② 万能カッコ `⟨a, b⟩`（無名コンストラクタ）

コードのあちこちに `⟨...⟩`（山カッコ）が出てきます。実は全部 **「中身が 1 パターンしかない型（構造体・ペア・`∧`・`∃`・`Fin`）をサクッと作る／分解する」** という同じルールです！

| 使われる場面 | 例 | 意味 |
|---|---|---|
| `Fin n` を作る | `⟨i, hi⟩` | 「値 `i`」と「`i < n` の証明 `hi`」のセット |
| `P ∧ Q`（かつ）の証明 | `⟨hp, hq⟩` | 「`P` の証明 `hp`」と「`Q` の証明 `hq`」を束ねる |
| `∃ x, P x`（存在）の証明 | `⟨x0, hx0⟩` | 「具体的な値 `x0`」と「それが条件を満たす証明 `hx0`」のセット |
| `structure` を作る | `⟨hwf, hcan, hpf⟩` | `ValidTableau` の 3 フィールドを順番に詰める |

> **入力・読み方のコツ**: 「`⟨A, B⟩` を見たら、複数の部品を 1 つの箱に詰めた（または箱から取り出した）んだな」と思えば全部通じます！

### ③ 中黒ドット `·`（2 つの意味がある！）

コード中に `·` が 2 種類の場面で出てきます。場所で見分けられます：

1. **式のカッコの中（プレースホルダ）**: 「そこに引数が入るよ」という穴あき記法（無名関数の省略形）。
   - `coeffs.map (- ·)` ＝ `coeffs.map (fun x => -x)`（全要素の符号を反転）
   - `best.map (·.1)` ＝ `best.map (fun t => t.1)`（タプルの 1 番目を取り出す）
   - `congrArg (· * c) h` ＝ 等式 `h` の両辺に右から `* c` を掛ける
2. **証明の行頭（箇条書き / フォーカス）**: 場合分けや `constructor` でゴールが 2 つ以上に分かれたとき、**1 個目のゴールに集中して証明し、次の `·` で 2 個目のゴールに移る** 目印です。

```lean
  by_cases h : i = r
  · -- ここは「i = r のケース」の証明
    exact ...
  · -- ここは「i ≠ r のケース」の証明
    exact ...
```

### ④ 先頭ドット `.optimal` / `.le`

型が文脈から分かっているとき、`SimplexResult.optimal` を省略して **`.optimal`** のように書けます。

---

## 3. 関数・データ型・配列・`Fin` の書き方

### ① 無名関数 `fun x => ...`

Python の `lambda x: ...`、JavaScript の `x => ...` と同じです。

```lean
fun j => A i j * x j        -- j を受け取って A i j * x j を返す関数（＝ベクトル！）
fun _ => 0                  -- 何を受け取っても 0 を返す関数（＝ゼロベクトル！ `_` は使わない引数）
```

### ② `structure` と `inductive`

- **`structure`**（レコード／構造体）: フィールドをひとまとめにする。
  ```lean
  structure Tableau where
    numVars : Nat
    constraints : Array (Array Rat)
    ...
  -- 一部だけ書き換えたコピーを作る:
  { tab with objRow := newObjRow, basis := newBasis }
  ```
- **`inductive`**（タグ付き共用体／列挙型）: 「このパターンのどれか 1 つ」を定義する。
  ```lean
  inductive LPCert (m n : Nat) : Type where
    | optimal (x : Fin n → Rat) (y : Fin m → Rat)
    | infeasible (y : Fin m → Rat)
    | unbounded (x0 : Fin n → Rat) (d : Fin n → Rat)
  ```
  `match cert with | .optimal x y => ... | .infeasible y => ... | .unbounded x0 d => ...` で漏れなく場合分けできます。

### ③ `Array`・`List`・`Fin n` の操作

| 書き方 | 意味 |
|---|---|
| `#[1, 2, 3]` | `Array`（配列、高速ランダムアクセス）。`Simplex.lean` で使用 |
| `[1, 2, 3]`、`e :: es`、`[]` | `List`（連結リスト、`先頭 :: 残り`、空リスト `[]`）。`Farkas.lean` で使用 |
| `Array.ofFn fun (i : Fin n) => ...` | 長さ `n` の配列を `i = 0 .. n-1` の式で一気に作る |
| `arr[i]` | 添字 `i` の要素（`i < arr.size` の証明が必要） |
| `arr[i]!` | 証明なしで添字 `i` を読む（未検証コードのみで使用） |
| `arr.getD i 0` | `i < arr.size` なら `arr[i]`、範囲外なら `0` を返す（証明で超便利！） |
| `i : Fin n` の `.val` / `.isLt` | `i.val : Nat`（中身の数値）、`i.isLt : i.val < n`（範囲内の証明） |
| `i.castSucc` / `Fin.last n` | `Fin n` を `Fin (n + 1)` の先頭側に埋め込む / 末尾の要素 `n` を指す |

### ④ 普通の `if` vs 依存条件分岐 `if h : P then`

- **普通の `if`**: `if a > 0 then ... else ...`（ただの分岐）
- **証拠付き `if`**: **`if h : a > 0 then ... else ...`**
  - `then` 側では **`h : a > 0`（本当に成り立つという証明）** が使える！
  - `else` 側では **`h : ¬ (a > 0)`（成り立たないという証明）** が使える！
  - `LPCertificate.lean` の `verifyCert` や `Farkas.lean` の `solveZeroVars` の心臓部です。

### ⑤ 命令型ブロック `Id.run do`（`LPCertificate.lean` の未検証ソルバー）

Lean は普段は純粋関数型ですが、`Id.run do` の中だけは普通の命令型言語のように書けます：
- `let mut x := 0`: 書き換え可能な変数
- `x := x + 1`: 代入
- `for i in [0:n] do`: `0` から `n - 1` までのループ
- `return ...`: 関数から値を返して抜ける

---

## 4. 証明モード (`by ...`) の考え方と頻出タクティク全ガイド

`theorem ... := by` の中では、常に画面（Infoview）に次の 2 つが見えているイメージを持ちます：

```text
仮定（手元の材料）:
  h1 : a ≤ b
  h2 : b ≤ c
────────────────────
ゴール（今から示したい結論）:
  ⊢ a ≤ c
```

タクティクは、**「仮定を増やしたり、ゴールを簡単にしていって、最後にゴールを空にする」** コマンドです。
このプロジェクトで実際に使われている全タクティクを、役割別に 6 グループにまとめました。

---

### グループ A：手元の材料を増やす・整理する

| タクティク | 意味と使いどころ | 例 |
|---|---|---|
| **`intro x h`** | ゴールが `∀ x, ...` や `P → Q` のとき、前提を仮定に引き入れる（「任意の $x$ を取り、$P$ と仮定する」） | `∀ x', Feasible x' → ...` で `intro x' hx'` |
| **`have h : P := ...`** | 証明の途中で**中間ステップの事実 `h`** を作る（「まず $P$ を示す。これを `h` とおく」）※本プロジェクト最頻出！ | `have h1 : 0 ≤ dot ... := ...` |
| **`let x := 式`** | 式に短い名前を付ける（`have` は証明用、`let` は値・数式に別名を付ける用） | `let z0 := dotFin c x0` |
| **`unfold f`** | 関数や述語 `f` の定義を展開して中身を見せる | `unfold tableauObjVal` |
| **`dsimp only [f]`** | `let` の置き換えや関数適用（`β` 簡約）だけをきれいに整理する | `dsimp only [upper]` |
| **`change P`** | 定義上まったく同じ意味の、より見やすい形 `P` にゴールの見た目を書き換える | `change M < z0 + t * cd` |

---

### グループ B：等式で書き換える・簡約する

| タクティク | 意味と使いどころ | 例 |
|---|---|---|
| **`rw [h]`** | 等式 `h : A = B` を使って、ゴール中の `A` を `B` に書き換える | `rw [hstrong]` |
| **`rw [← h]`** | 矢印 `←` で**逆向き**に書き換える（`B` を `A` にする） | `rw [← sumFin_neg]` |
| **`rw [h] at h2`** | ゴールではなく、仮定 `h2` の中身を書き換える（`at h2 ⊢` で両方） | `rw [hzero] at h1` |
| **`simp [f]`** | Lean 組み込みの簡約ルール＋指定した定義 `f` で一気に整理する | `simp [scaleRow]` |
| **`simp only [h1, h2]`** | 指定したルール**だけ**を使って安全に簡約する（意図しない変形を防ぐ） | `simp only [dot, ih]` |
| **`↓reduceIte` / `↓reduceDIte`** | `simp only` に渡す特殊ルール！**「条件が真/偽と分かった `if` 式（`ite`）や `if h : ...` 式（`dite`）を即座に `then`/`else` 側へ畳んで消す」**という意味 | `simp only [hpos, ↓reduceIte]` |
| **`subst h`** | 仮定 `h : x = y`（変数の等式）があるとき、全体の `x` を `y` に置換して `x` を消す | `subst hir` |
| **`congr 1`** | `f a = f b` のようなゴールで、外側の `f` をはがして `a = b` に帰着する | `congr 1; apply Fin.ext` |
| **`conv => lhs; rw [...]`** | ゴールの「左辺（`lhs`）だけ」など一部を狙い撃ちして書き換える | `conv => lhs; rw [← appendFin_take f]` |

---

### グループ C：ゴールを分解する・仕上げる

| タクティク | 意味と使いどころ | 例 |
|---|---|---|
| **`exact h`** | ゴールと手元の証明 `h` がぴったり一致！これでこのゴールは完了 | `exact weak_duality hx' hy` |
| **`apply thm`** | 定理 `thm : A → B` を後ろ向きに適用する（ゴール `B` を示すために `A` を示せばよい、と逆算する） | `apply rat_lt_of_not_le` |
| **`refine ⟨h1, ?_, h3⟩`** | `exact` の穴あき版！分かっている部分だけ埋めて、残したい場所を **`?_`** にして新しいサブゴールを作る | `refine ⟨hx_nn, ?_⟩` |
| **`constructor`** | ゴールが `P ∧ Q` や `P ↔ Q` のとき、前半と後半の 2 つのゴールに割る | `constructor` の後に `·` が 2 つ続く |
| **`rfl`** | `A = A`（両辺が定義上まったく同じ）を一発で証明する | `| zero => rfl` |
| **`funext i`** | 「2 つの関数（＝ベクトル）`f` と `g` が等しい」を示すため、「任意の `i` で `f i = g i` を示せばよい」に変える | `funext j; ...` |

---

### グループ D：場合分けと帰納法

| タクティク | 意味と使いどころ | 例 |
|---|---|---|
| **`by_cases h : P`** | 「`P` が成り立つ場合 (`h : P`)」と「成り立たない場合 (`h : ¬ P`)」の 2 つに場合分け（高校数学の普通の場合分け！） | `by_cases hir : i = r` |
| **`cases x with`** | `Option`（`none` / `some`）や `inductive` 型のパターンごとに場合分け。`cases h : 式 with` と書くと「式がそのパターンと等しい」という等式 `h` も残せる！ | `cases hent : findEnteringCol tab with` |
| **`rcases h with ⟨a, b⟩`** | `∧`・`∃`・`∨` が入れ子になった仮定を一気に分解する。`⟨a, b⟩` は「かつ／存在」の分解、`h1 \| h2` は「または」の場合分け | `rcases hval with ⟨hv, h1, h2⟩` |
| **`split`** | 式の中にある `if` や `match` を自動で見つけて場合分けする | `split at h` |
| **`induction n with`** | 自然数 `n` やリストに対する**数学的帰納法**！`\| zero =>`（$n=0$）と `\| succ k ih =>`（$k$ で成り立つ仮定 `ih` から $k+1$ を示す）に分かれる | `induction n with \| zero => ... \| succ k ih => ...` |
| **`induction n generalizing tab`** | 帰納法のステップで変化する変数 `tab` を固定せず「任意の `tab` に対して」と一般化したまま帰納法を回す（ループ証明の必須テク！） | `induction maxIter generalizing tab with` |

---

### グループ E：矛盾・コンストラクタの分解

| タクティク | 意味と使いどころ | 例 |
|---|---|---|
| **`exfalso`** | ゴールを `False`（矛盾）に変える。「仮定から矛盾が出ればどんな結論も成り立つ」 | `exfalso; ...` |
| **`contradiction`** | 仮定の中に明らかな矛盾（`h : P` と `h' : ¬ P`、あるいは `none = some x` など）があれば一発で終了 | `contradiction` |
| **`injection h with h1`** | `some a = some b` や `.optimal x1 v1 = .optimal x2 v2` のような等式から、中身の等式 `a = b` を取り出す | `injection hext with hsol_eq hval_eq` |
| **`nomatch h`** | 空の型（例：空リスト `[]` に要素が含まれる `x ∈ []`）の仮定 `h` が来たら「あり得ない！」と即終了 | `fun _ h => nomatch h` |

---

### グループ F：自動証明 3 兄弟（面倒な計算を Lean に丸投げ！）

| タクティク | 何を自動で解いてくれるか | よくある用途 |
|---|---|---|
| **`omega`** | **自然数・整数の一次不等式・等式**の万能ソルバー | `i < n` と `n ≤ m` から `i < m` を示す、配列添字の計算 (`by omega`) |
| **`grind`** | **代数・環・有理数の等式整理**（分配法則・交換法則・結合法則・移項など） | `a + (b - a) = b` や `a * (b * c) = b * (a * c)` を一瞬で片付ける |
| **`decide`** | 具体的な数値だけの命題の真偽判定 | `0 ≤ (1 : Rat)`、`-(0 : Rat) = 0`、`1 ≠ 0` など |
| **`simpa using h`** | `simp` で整理しつつ `exact h` で締める便利版 | `simpa using hspec` |

---

## 5. 実戦トレース：本物の証明を 1 行ずつ実況中継！

ここまで覚えた文法を使って、実際にプロジェクト内の 2 つの証明を 1 行ずつ読んでみましょう。

### 例題 1：[Farkas.lean](../LeanSandbox/Farkas.lean#L64-L70) の `sumFin_add`（帰納法の基本形）

> **主張**: $\sum_{i=0}^{n-1} (f(i) + g(i)) = \sum_{i=0}^{n-1} f(i) + \sum_{i=0}^{n-1} g(i)$

```lean
theorem sumFin_add {n : Nat} (f g : Fin n → Rat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin, ih]
    grind
```

1行ずつ頭の中で再生すると：
1. **`induction n with`**: $n$ についての数学的帰納法スタート！
2. **`| zero =>`**（$n = 0$ のとき）:
   - ゴール: `sumFin (fun i => f i + g i) = sumFin f + sumFin g`
   - `simp only [sumFin]`: `sumFin` の $0$ の定義を展開 → ゴールが `0 = 0 + 0` に！
   - `grind`: `0 = 0 + 0` を自動で片付けて完了！
3. **`| succ k ih =>`**（$n = k + 1$ のとき。帰納法の仮定 `ih` が使える）:
   - `simp only [sumFin, ih]`:
     - まず `sumFin` の `k + 1` の定義を展開 → `(先頭 k 個の和) + (f last + g last)`
     - 次に `ih` で先頭 `k` 個の和を `sumFin f_前 + sumFin g_前` に分解！
     - ゴールが `(A + B) + (C + D) = (A + C) + (B + D)` の形になる！
   - `grind`: 足し算の交換・結合法則で両辺が一致することを一瞬で証明して完了！

---

### 例題 2：[LPCertificate.lean](../LeanSandbox/LPCertificate.lean#L85-L110) の `cert_infeasible_sound`（背理法＋ `have` の連鎖）

> **主張**: $y \ge 0,\; A^T y \ge 0,\; b^T y < 0$ ならば、すべての $x$ について `¬ IsPrimalFeasible A b x`。

```lean
  intro x ⟨hx_nn, hAx⟩
  have h1 : 0 ≤ sumFin (fun j => sumFin (fun i => y i * A i j) * x j) :=
    sumFin_nonneg (fun j => Rat.mul_nonneg (hy_AT j) (hx_nn j))
  have h2 : sumFin (fun j => sumFin (fun i => y i * A i j) * x j) =
      sumFin (fun i => y i * dotFin (A i) x) := by ...
  have h3 : sumFin (fun i => y i * dotFin (A i) x) ≤ dotFin b y := by
    rw [dotFin_comm]
    exact sumFin_le_sumFin (fun i => Rat.mul_le_mul_of_nonneg_left (hAx i) (hy_nn i))
  have h0_le_by : 0 ≤ dotFin b y := Rat.le_trans h1 (by rw [h2]; exact h3)
  exact rat_lt_irrefl (rat_lt_of_le_of_lt h0_le_by hy_b)
```

1行ずつ翻訳すると：
1. **`intro x ⟨hx_nn, hAx⟩`**:
   - ゴールは `∀ x, ¬ IsPrimalFeasible A b x`（＝ `∀ x, IsPrimalFeasible A b x → False`）。
   - `x` と、その仮定（`IsPrimalFeasible` は「$x \ge 0$ **かつ** $Ax \le b$」のペア）を受け取り、`⟨hx_nn, hAx⟩` で一気に 2 つに分解する！残るゴールは `False`（矛盾を出せば勝ち）。
2. **`have h1 : ...`**: 非負 × 非負の和なので $0 \le \sum_j (A^T y)_j x_j$。
3. **`have h2 : ...`**: 和の順序を交換して $\sum_j (A^T y)_j x_j = \sum_i y_i (A_i \cdot x)$。
4. **`have h3 : ...`**: `dotFin_comm` で $b \cdot y = y \cdot b$ に直してから、各 $i$ で $A_i \cdot x \le b_i$ に $y_i \ge 0$ を掛けて足し合わせる。
5. **`have h0_le_by`**: `h1`, `h2`, `h3` を推移律 `Rat.le_trans` で繋いで $0 \le b^T y$。
6. **`exact rat_lt_irrefl (rat_lt_of_le_of_lt h0_le_by hy_b)`**:
   - $0 \le b^T y$ と仮定 $b^T y < 0$ を繋いで $0 < 0$ を作り、
   - `rat_lt_irrefl`（「$a < a$ は絶対に嘘」）に食わせて `False` を証明して完了！

---

## 振り返りまとめ

- カッコは **`()`＝普通に渡す、`{}`＝省略できる、`[]`＝Lean が自動検索する機能** の 3 種類。
- **`=` / `∧`（`Prop`）** と **`==` / `&&`（`Bool`）** は別物。**`⟨a, b⟩`** はペア・`∧`・`∃`・構造体・`Fin` を作る万能カッコ。
- 証明を読むときは、まず **`have`（中間事実）の型だけを追う** と数学のストーリーが見え、細かい変形（`rw` / `simp` / `grind` / `omega`）は後から見れば OK！

これで準備万端です！[第 1 章：シンプレクス法と健全性証明](guide-01-simplex.md) へ進みましょう。
