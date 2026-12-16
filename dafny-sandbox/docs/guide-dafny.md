# Dafny 完全解説ガイド：文法・ホーア論理・3 ファイル徹底読解

このガイドでは、`dafny-sandbox` にある 3 つのファイルの中身を、**高校〜大学 1 年レベル**で 1 行ずつ理解できるように解説します。

- [src/BinarySearch.dfy](../src/BinarySearch.dfy) — ホーア論理の基本（契約・不変条件・停止性）
- [src/RingBuffer.dfy](../src/RingBuffer.dfy) — クラス不変条件・フレーム条件・抽象モデルへの精密化
- [src/LPCertificate.dfy](../src/LPCertificate.dfy) — Lean 4 との直接比較（弱双対性＋LP 最適性証明書チェッカー）

---

## 第 1 部：まずおさえる Dafny の基本文法チートシート

Dafny は見た目が C# / Java / TypeScript にそっくりな「検証専用プログラミング言語」です。裏側で **SMT ソルバー（Z3）** が自動証明をやってくれます。

### 1.1 4 種類の「関数・手続き」の使い分け

Dafny では役割によってキーワードを使い分けます（ここが一番つまずきやすいので最初に整理！）。

| キーワード | 意味 | 実行ファイルに残る？ | 副作用（配列書き換え等） |
|---|---|---|---|
| **`method`** | 普通のプログラムの手続き（ループや配列書き換えができる） | 残る | あり（`modifies` に書いたものだけ） |
| **`function`** | 値を返す純粋な数学的関数（再帰で書ける、副作用なし） | 残る（`ghost` なら消える） | なし（`reads` に書いたものだけ読む） |
| **`predicate`** | `bool` を返す `function` の別名（条件・性質を定義する用） | 残る（`ghost` なら消える） | なし |
| **`lemma`** | **数学の補題**（`ensures` を証明するだけ。実行時にはゼロコストで消える） | **消える** | なし |

### 1.2 仕様・証明に使うキーワード一覧

| キーワード / 記号 | 意味（高校・大学数学での対応） |
|---|---|
| `requires P` | **事前条件**（呼び出す側が必ず満たすべき前提） |
| `ensures Q` | **事後条件**（処理が終わったあとに必ず成り立つ約束） |
| `invariant I` | **ループ不変条件**（ループに入る前・毎周の終わりで必ず成り立つ事実） |
| `decreases e` | **停止性の測度**（ループや再帰のたびに必ず真に減る 0 以上の値） |
| `reads x` | この関数は `x` のメモリだけを読む（フレーム条件） |
| `modifies x` | このメソッドは `x` のメモリだけを書き換えてよい（フレーム条件） |
| `ghost` | 証明のためだけに存在し、コンパイル後は完全に消える変数・関数 |
| `old(e)` | メソッド実行**前**の時点での式 `e` の値 |
| `fresh(a)` | メソッド内で `new` された、他の誰とも共有されていない真新しい配列 |
| `forall x :: P ==> Q` | 「すべての $x$ について、$P$ ならば $Q$」（$\forall x,\; P \implies Q$） |
| `assert P;` | 「この行の時点で `P` が成り立つはずだ！」と Z3 に確認させる（ヒントにもなる） |
| `array<int>` vs `seq<int>` | `array` は書き換え可能な配列（ヒープ上）、`seq` は不変の数学的な列（長さは `|s|`、結合は `s + [x]`、スライスは `s[1..]`） |
| `nat`, `int`, `real` | 自然数（$\ge 0$）、整数（オーバーフローなしの無限精度！）、実数（正確な有理・実数演算） |

---

## 第 2 部：`BinarySearch.dfy` の徹底解説（ホーア論理の基本）

対象コード: [`src/BinarySearch.dfy`](../src/BinarySearch.dfy)

### 2.1 何を証明しているのか？

```dafny
predicate Sorted(a: array<int>)
  reads a
{
  forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j]
}

method BinarySearch(a: array<int>, key: int) returns (index: int)
  requires Sorted(a)
  ensures 0 <= index ==> index < a.Length && a[index] == key
  ensures index < 0 ==> forall k :: 0 <= k < a.Length ==> a[k] != key
```

日本語に訳すとこうなります：
- **事前条件 (`requires`)**: 配列 `a` が昇順に並んでいること（`i < j` なら `a[i] <= a[j]`）。
- **事後条件 1**: 返り値 `index >= 0` なら、必ず配列の範囲内で `a[index] == key` である。
- **事後条件 2**: 返り値 `index < 0`（`-1`）なら、配列の**どの場所 `k` を探しても `key` は 1 個も存在しない**。

### 2.2 ループの中身と「不変条件」の仕組み

```dafny
  var lo := 0;
  var hi := a.Length;

  while lo < hi
    invariant 0 <= lo <= hi <= a.Length
    invariant forall k :: 0 <= k < a.Length && !(lo <= k < hi) ==> a[k] != key
    decreases hi - lo
  {
    var mid := lo + (hi - lo) / 2;
    if a[mid] < key {
      lo := mid + 1;
    } else if key < a[mid] {
      hi := mid;
    } else {
      return mid;
    }
  }
  return -1;
```

#### なぜこの 2 つの `invariant` だけで証明できるの？

探索区間を半開区間 **`[lo, hi)`**（`lo` 以上 `hi` 未満）と捉えます。
具体例 `a = [1, 3, 5, 8, 13, 21]`（長さ 6）、`key = 7`（見つからないケース）でトレースしてみましょう！

| タイミング | `lo` | `hi` | 探索区間 `[lo, hi)` | `hi - lo` (`decreases`) | 不変条件「区間の外に `7` はない」 |
|---|---:|---:|---|---:|---|
| ループ前 | 0 | 6 | `[0, 6)`＝全体 | **6** | 区間の外は 0 個 → 自動的に真！ |
| 1 周目 | 0 | 6 | `mid = 3` (`a[3] = 8 > 7`) → `hi := 3` | 6 → **3** | `Sorted` より `a[3..5]` は全部 $\ge 8 > 7$ → 真！ |
| 2 周目 | 0 | 3 | `mid = 1` (`a[1] = 3 < 7`) → `lo := 2` | 3 → **1** | `Sorted` より `a[0..1]` は全部 $\le 3 < 7$ → 真！ |
| 3 周目 | 2 | 3 | `mid = 2` (`a[2] = 5 < 7`) → `lo := 3` | 1 → **0** | `a[2] = 5 < 7` → 真！ |
| 終了時 | **3** | **3** | **`[3, 3)`＝空！** | 0 | 「空区間の外＝**配列全体**」に `7` はない！ |

- **配列外アクセスが絶対に起きない理由**: `lo < hi` と `0 <= lo <= hi <= a.Length` から、`lo <= mid < hi <= a.Length` が必ず成り立つため、`a[mid]` は 100% 安全！
- **必ず止まる理由 (`decreases hi - lo`)**: `a[mid] < key` なら `lo` が少なくとも $+1$ 増え、`key < a[mid]` なら `hi` が `mid < hi` に減るので、毎回 `hi - lo` が真に小さくなる（しかも `0` 未満にならない）！

---

## 第 3 部：`RingBuffer.dfy` の徹底解説（可変状態・フレーム条件・精密化）

対象コード: [`src/RingBuffer.dfy`](../src/RingBuffer.dfy)

### 3.1 なぜリングバッファは難しい？（折り返しトレース）

容量 3 の配列 `data` で、`head`（先頭位置）と `count`（入っている個数）だけでキュー（先入れ先出し FIFO）を実装します。
`Main()` の操作を手計算で追ってみましょう：

| 操作 | `data` の中身 | `head` | `count` | 論理的な列 `Contents()` |
|---|---|---:|---:|---|
| `new RingBuffer(3)` | `[0, 0, 0]` | 0 | 0 | `[]` |
| `Enqueue(10)` | `[10, 0, 0]` | 0 | 1 | `[10]` |
| `Enqueue(20)` | `[10, 20, 0]` | 0 | 2 | `[10, 20]` |
| `Dequeue()` → `10` | `[10, 20, 0]` | **1** | 1 | `[20]` |
| `Enqueue(30)` | `[10, 20, 30]` | 1 | 2 | `[20, 30]` |
| `Enqueue(40)` ★折り返し！ | `[40, 20, 30]` | 1 | 3 | `[20, 30, 40]` |

★のステップで `tail = WrapIndex(head=1, count=2, cap=3)` → `1 + 2 = 3 >= 3` なので `3 - 3 = 0` に折り返して `data[0] := 40` と書き込みます！

### 3.2 なぜ `%` ではなく `WrapIndex` の `if` を使ったの？（超実践ポイント！）

```dafny
  static function WrapIndex(h: nat, offset: nat, cap: nat): nat
    requires cap > 0 && h < cap && offset <= cap
    ensures WrapIndex(h, offset, cap) < cap
  {
    if h + offset < cap then h + offset else h + offset - cap
  }
```

実は `(h + offset) % cap` と書くと、割り算・剰余 `%` は SMT ソルバー（Z3）にとって **非線形整数算術（NIA）** になり、30 秒以上かかってタイムアウトしてしまいます！
一方、リングバッファでは常に $0 \le h + \text{offset} < 2 \cdot \text{cap}$ なので、剰余は **ただの引き算 1 回 (`if`)** で書けます。これなら **線形整数算術（LIA）** なので Z3 が 0.1 秒で 100% 自動証明できます！

### 3.3 フレーム条件（`reads` / `modifies`）と抽象モデル `Contents()`

```dafny
  ghost function Contents(): seq<int>
    reads this, data
    requires Valid()
  {
    var d := data;
    var h := head;
    var c := count;
    seq(c, i requires 0 <= i < c reads d => d[WrapIndex(h, i, d.Length)])
  }
```

- `seq(c, i => ...)`: 長さ `c` の数学的な列を作る Dafny の組み込み構文（Lean の `Array.ofFn` に対応）。
- `Enqueue` には `modifies this, data`（`count` と配列 `data` の中身を変える）が付いているのに対し、`Dequeue` には **`modifies this` だけ**（`head` と `count` を変えるだけで配列 `data` は 1 バイトも書き換えない！）が付いています。
- **Verus (Rust) との違い**: Verus は Rust の所有権 (`&mut self`) で書き換え範囲を制御しますが、Dafny は GC 付きオブジェクト指向言語なので `reads` / `modifies` と `fresh(data)` を使って「他のオブジェクトの配列をうっかり壊さない」ことを証明します。

---

## 第 4 部：`LPCertificate.dfy` の徹底解説（Lean 4 との直接比較）

対象コード: [`src/LPCertificate.dfy`](../src/LPCertificate.dfy)
比較対象: [`lean-sandbox/LeanSandbox/LPCertificate.lean`](../../lean-sandbox/LeanSandbox/LPCertificate.lean)

### 4.1 Lean 4 の `sumFin` / `dotFin` と 1 対 1 対応！

```dafny
function Sum(n: nat, f: nat -> real): real
  decreases n
{
  if n == 0 then 0.0 else Sum(n - 1, f) + f(n - 1)
}

function Dot(a: seq<real>, b: seq<real>): real
  requires |a| == |b|
{
  Sum(|a|, (j: nat) => if j < |a| then a[j] * b[j] else 0.0)
}
```

- `Sum(n, f)` は $\sum_{k=0}^{n-1} f(k)$ です。
- `(j: nat) => ...` のように引数に型 `: nat` を付けているのは、省略すると Dafny が `int`（負もあり）と推論してしまい「負の添字で `a[j]` を読めない！」と怒られるのを防ぐためです。

### 4.2 なぜ `SumLe`〜`SumComm` の短い `lemma` を書いたの？

```dafny
lemma SumLe(n: nat, f: nat -> real, g: nat -> real)
  requires forall k: nat :: k < n ==> f(k) <= g(k)
  ensures Sum(n, f) <= Sum(n, g)
{
  if n > 0 {
    SumLe(n - 1, f, g);
  }
}
```

見てください！**たった 3 行の自分自身の再帰呼び出し** が、Dafny における **数学的帰納法** です！
- `n == 0` のとき: `0.0 <= 0.0` は Z3 が自動で証明！
- `n > 0` のとき: `SumLe(n - 1, f, g)` を 1 回呼ぶだけで「`Sum(n - 1, f) <= Sum(n - 1, g)`（帰納法の仮定）」が手に入り、そこに `f(n - 1) <= g(n - 1)` を足す計算は Z3 が自動で片付けます！

同じ要領で `SumCong`（中身が同じなら和も同じ）・`SumScaleLeft` / `SumScaleRight`（定数倍の括り出し）・`SumAdd`（和の分配）・`SumComm`（二重和の順序交換 $\sum_i \sum_j = \sum_j \sum_i$）を数行ずつ書いてあげます。

### 4.3 `WeakDuality` と `CheckOptimalCert`

`WeakDuality`（L132–L167）は Lean 4 とまったく同じ 5 ステップ（$c^T x \le \sum_j (A^T y)_j x_j = \sum_i y_i (A_i \cdot x) \le b^T y$）を Z3 にヒントとして渡しているだけです。

そして `CheckOptimalCert`（L171–L218）の気持ちよさを見てください：

```dafny
  for j := 0 to |x|
    invariant forall k :: 0 <= k < j ==> 0.0 <= x[k]
  {
    if x[j] < 0.0 { return false; }
  }
  ...
  if Dot(c, x) != Dot(b, y) {
    return false;
  }

  forall x' | |x'| == |c| && IsPrimalFeasible(A, b, x')
    ensures Dot(c, x') <= Dot(c, x)
  {
    WeakDuality(A, b, c, x', y);
  }
  return true;
```

- 普通の `for` ループで 5 つの条件をチェックし、すべて通ったら `forall x' ... { WeakDuality(...); }` のたった 4 行で **「他のすべての実行可能解 $x'$ に対して $c^T x' \le c^T x$（大域的最適性）」** の事後条件が Z3 によって完全証明されます！
- Lean 4 では `decForallFinAux`（25 行）や `Rat` 補助補題を大量に書く必要がありましたが、Dafny では `for` ループの不変条件 1 行ずつだけで済んでいます。これが **SMT 自動検証の圧倒的な省力化** です！

---

## 振り返りまとめ

- **Dafny** は `method`（実行手続き）・`function`/`predicate`（純粋仕様）・`lemma`（帰納法などの補題）を組み合わせて、Z3 に自動証明させる言語。
- **`BinarySearch.dfy`**: 半開区間 `[lo, hi)` の外側に `key` がない不変条件＋`decreases hi - lo` で、安全性と停止性を同時証明。
- **`RingBuffer.dfy`**: `reads`/`modifies`（フレーム条件）＋抽象モデル `Contents()` への精密化。さらに `%` を線形な `WrapIndex` に変えるだけで Z3 が爆速で解けるようになる。
- **`LPCertificate.dfy`**: 帰納法が要る骨格だけ 3〜5 行の `lemma` で書けば、残りの実数不等式やループ検証はすべて Z3 が自動処理する。
