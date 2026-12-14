# Lean 4 学習メモ：`MyNat`（帰納的型）と `MyNat.add` の仕組み

対象コード：[Basic.lean](../LeanSandbox/Basic.lean)

```lean
inductive MyNat where
  | zero : MyNat
  | succ (n : MyNat) : MyNat

def MyNat.one := MyNat.succ .zero
def MyNat.two := MyNat.succ .one

def MyNat.add (a b : MyNat) : MyNat := match b with
  | MyNat.zero => a
  | MyNat.succ n => MyNat.succ (MyNat.add a n)
```

---

## 1. `inductive MyNat` の意味

数学の**自然数（0, 1, 2, ...）**を、ペアノの自然数と同じ発想で自作している定義です。

- **`inductive MyNat where`**
  「帰納的型（inductive type）」として新しい型 `MyNat` を宣言する。
- **`| zero : MyNat`**
  1つ目のコンストラクタ（値の作り方）。「`zero`（0）は `MyNat` である」。
- **`| succ (n : MyNat) : MyNat`**
  2つ目のコンストラクタ。「`n` が `MyNat` なら、その次の値 `succ n`（後者 / successor、`n + 1` に相当）も `MyNat` である」。

### 具体的な値の表現

| 数値 | `MyNat` での表現 | 備考 |
| :--- | :--- | :--- |
| 0 | `MyNat.zero` | 土台 |
| 1 | `MyNat.succ MyNat.zero` | `MyNat.one` |
| 2 | `MyNat.succ (MyNat.succ MyNat.zero)` | `MyNat.two` |
| 3 | `MyNat.succ (MyNat.succ (MyNat.succ MyNat.zero))` | `succ` が 3 個 |

---

## 2. 帰納的型（Inductive Type）とは？

一言でいうと、**「その型の値の作り方（コンストラクタ）をすべて列挙して定義する型」**のことです。
他言語の `enum`（特に Rust の `enum`）や代数的データ型（Haskell などの `data`）に近い仕組みです。

### なぜ「帰納的」と呼ぶのか？

数学的帰納法と同じく、次の2ステップで型の値全体を下から積み上げて決めるからです。

1. **土台（基本ケース）**：最初から存在する値（例：`zero`）
2. **増やし方（帰納ステップ）**：すでにある値から新しい値を作るルール（例：`n` から `succ n` を作る）

そして、**「これらのルールを有限回適用して作れるものだけ**がその型の値である」と定義されます。

### 身近な帰納的型の例

```lean
-- 真偽値（再帰しない単純な列挙）
inductive MyBool where
  | false : MyBool
  | true  : MyBool

-- リスト（自分自身を含む再帰的な型）
inductive MyList (α : Type) where
  | nil : MyList α
  | cons (head : α) (tail : MyList α) : MyList α

-- 二分木（分岐する再帰的な型）
inductive Tree (α : Type) where
  | leaf : Tree α
  | node (left : Tree α) (val : α) (right : Tree α) : Tree α
```

### 帰納的型を使うメリット

1. **漏れのないパターンマッチ（`match`）**
   あり得る形がコンストラクタに限定されるため、場合分けの漏れを Lean が自動でチェックしてくれる。
2. **帰納法による証明ができる**
   `inductive` を定義すると、「土台で成り立ち、増やし方でも保たれるなら全体で成り立つ」という帰納法の原理が自動生成される（`induction` タクティクで使える）。

---

## 3. `MyNat` は型レベルで再帰している

```lean
inductive MyNat where
  | zero : MyNat
  | succ (n : MyNat) : MyNat  -- ← 定義中の自分自身（MyNat）を引数に取っている
```

`MyNat` は**自己参照する再帰的な型**です。値が大きくなるほど、マトリョーシカのように入れ子が深くなります（要素を持たない単方向リンクリストと同じ構造で、長さが数値に対応する）。

### なぜ無限にならずに成立するのか？

再帰関数に終了条件が必要なように、再帰的な型にも**自分自身を使わない土台**が必要です。
今回は `zero : MyNat` がその役割を果たしており、必ず有限回の入れ子の奥に `zero` があって止まります（もし `zero` がないと、最初の1個目を作れないため値が1つも存在しない空の型になってしまう）。

---

## 4. なぜ `succ` が「+1」という意味になるのか？

> **ポイント：`inductive MyNat` の定義自体には「`+1`」という意味はどこにも書かれていない。**

### 型の定義が決めているのは「構造」だけ

`inductive MyNat` が保証しているのは、計算の意味ではなく次の**純粋な形（構造）**だけです。

- 始点（`zero`）が1つある
- `succ` を1回かぶせるたびに、必ず**別の新しい値**ができる
  `zero` → `succ zero` → `succ (succ zero)` → `succ (succ (succ zero))` → ...

### 意味は後から定義する演算（`add` など）によって決まる

`MyNat.one := MyNat.succ .zero` と `MyNat.add` を使って `MyNat.add x .one` を展開すると、

```lean
MyNat.add x (.succ .zero)
= .succ (MyNat.add x .zero)
= .succ x
```

となり、**ここで初めて「`succ x` は `x + 1` と同じ」という意味が生まれます。**

### 別の解釈もできる（例：2のべき乗と掛け算）

構造だけを見れば、次のように解釈することもできます。

- `zero` ＝ `1`（2の0乗）
- `succ n` ＝ `2倍する`（2の `n+1` 乗）

この解釈では `MyNat` は `1, 2, 4, 8, 16, ...` を表す型になり、まったく同じ `MyNat.add` の定義が指数法則（$2^a \times 2^b = 2^{a+b}$）の**掛け算**として成り立ちます。

※ ただしコンストラクタは「適用するたびに必ず別の値になる」という性質を持つため、`0 × 2 = 0` のように値が元に戻る（潰れる）操作は表現できず、毎回新しい値へ1歩進む操作に対応します。

---

## 5. `MyNat.add` の構造と動き

```lean
def MyNat.add (a b : MyNat) : MyNat := match b with
  | MyNat.zero => a
  | MyNat.succ n => MyNat.succ (MyNat.add a n)
```

### 宣言部の読み方

- **`def MyNat.add`**：`MyNat` 名前空間に `add` 関数を定義する（`a.add b` のような記法も使える）。
- **`(a b : MyNat)`**：引数として `MyNat` 型の `a` と `b` を受け取る。
- **`: MyNat`**：戻り値も `MyNat` 型。
- **`:=`**：ここから右側が関数の本体。

### 本体の読み方（パターンマッチ＋再帰）

引数 `b` の形によって2通りに場合分けします。

- **終了条件**：`| MyNat.zero => a`
  - `b` が `0` なら、そのまま `a` を返す（$a + 0 = a$）。
- **再帰ステップ**：`| MyNat.succ n => MyNat.succ (MyNat.add a n)`
  - `b` が `succ n`（$n + 1$）なら、外側の `succ` を1枚はがして `MyNat.add a n` を再帰計算し、結果に `succ` をかぶせる（$a + (n + 1) = (a + n) + 1$）。

イメージとしては、**「`b` にかぶさっている `succ` を1枚ずつはがして、`a` の上に載せ替えていく」** 処理です。
再帰のたびに `b` の殻が1枚ずつ減るため、必ず有限回で `zero` に到達して終了します（Lean はこの終了性も自動で検証する）。

---

## 6. `MyNat.add` に関するよくある疑問

### Q1. なぜ `a` については `match` しないの？

**`a` の中身が何であっても計算ルールが変わらないから**です。
足し算は「`a` を土台にして、その上に `b` の回数だけ `succ` を積む」操作なので、`a` の中身を分解して見る必要がありません。

なお、逆に `a` だけ `match` して `b` をそのまま置く定義でも、足し算として同じ結果になります。

```lean
def MyNat.add' (a b : MyNat) : MyNat := match a with
  | MyNat.zero => b
  | MyNat.succ n => MyNat.succ (MyNat.add' n b)
```

> **補足（証明での違い）**：
> `b` で `match` する定義では、`MyNat.add a .zero = a` は定義そのものなので `rfl` 一発で証明できますが、`MyNat.add .zero b = b` は `b` の形がわからないと展開できないため帰納法が必要になります。

### Q2. 具体例：`2 + 3` はどう計算される？

見やすくするため `MyNat.` を省略し、`2 = succ (succ zero)`、`3 = succ (succ (succ zero))` とします。

```lean
add 2 (succ (succ (succ zero)))     -- b = 3
= succ (add 2 (succ (succ zero)))   -- b の succ を1枚外へ（残り b = 2）
= succ (succ (add 2 (succ zero)))   -- もう1枚外へ（残り b = 1）
= succ (succ (succ (add 2 zero)))   -- もう1枚外へ（残り b = 0）
= succ (succ (succ 2))              -- b が zero になったので a（= 2）に置換
= succ (succ (succ (succ (succ zero))))  -- succ が 5 個 ＝ 5
```

途中まで **`a`（`2`）は一度も中身を開けられない「黒い箱」** のまま運ばれ、`b` が `zero` になった最後に奥へポンと差し込まれます。

### Q3. `a` が `0, 1, 2` でない場合はどうなる？

- **`3` や `100` などの自然数・未知の変数 `x : MyNat` の場合**
  `MyNat.one` や `MyNat.two` は人間用の「あだ名」にすぎません。`3` も `100` も `succ` を重ねた値として `MyNat` に最初から存在し、`add` は全く同じように動きます。
  また、値が決まっていない変数 `x : MyNat` に対しても、`add x 3` → `succ (succ (succ x))` のように計算できます。
- **負の数・小数・文字列など、`MyNat` 以外の値を渡そうとした場合**
  `(a b : MyNat)` と型が指定されているため、実行前に**型エラー（コンパイルエラー）**で弾かれます。関数の中に入ってくる `a` は必ず `MyNat` 型の値であることが保証されています。

---

## 振り返りまとめ

- **帰納的型**は「値の作り方（コンストラクタ）」を列挙して定義する型。
- `MyNat` は **`succ` が自分自身を引数に取る再帰的な型**で、`zero` が終了の土台になっている。
- `inductive MyNat` 自体は「1ステップずつ続く構造」だけを定義しており、「`+1`」という意味は `add` などの演算によって与えられる。
- `MyNat.add a b` は **`a` を土台として触らず、`b` の `succ` を1枚ずつはがして外に積み上げる**再帰関数。
- 型システムのおかげで、`add` に渡される値は必ず `MyNat` であることが保証されている。
