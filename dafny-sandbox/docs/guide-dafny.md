# Dafny 入門ガイド：SMT 自動検証とホーア論理（高校〜大学 1 年向け）

このガイドでは、`dafny-sandbox` にある 3 つのファイルを題材に、**Dafny の考え方（ホーア論理＋SMT 自動検証）** と、すでに学んだ **Lean 4 / Verus との違い** をやさしく解説します。

---

## 1. Dafny は何をするツール？（Lean 4 との決定的な違い）

- **Lean 4**: 人間が `rw` や `induction` で 1 ステップずつ証明の道筋を手書きする。自由度は無限だが、行数が増えやすい。
- **Dafny**: 普通っぽいプログラムに **「契約（事前条件・事後条件）」** と **「ループ不変条件」** を書き添えるだけ！
  あとは裏側の **SMT ソルバー（Z3）** が「あり得るすべての入力に対して契約が絶対に破られないか」を **数秒で自動証明** してくれます。

> **たとえ話**: Lean 4 が「すべての計算を自分の手で書く数学の答案」なら、Dafny は「要点（不変条件）だけメモすると、途中の細かい不等式変形や配列範囲チェックを超優秀な電卓（Z3）が全部埋めてくれる答案」です。

---

## 2. ホーア論理の 4 つのキーワード（`BinarySearch.dfy`）

対象コード: [`src/BinarySearch.dfy`](../src/BinarySearch.dfy)

二分探索 `BinarySearch(a, key)` には、Dafny の基本 4 キーワードがすべて詰まっています：

| キーワード | 意味 | `BinarySearch.dfy` での内容 |
|---|---|---|
| **`requires`** | **事前条件**（呼び出す側が守る約束） | `Sorted(a)` — 配列 `a` は昇順に並んでいること |
| **`ensures`** | **事後条件**（関数が保証する結果） | 返り値 `index >= 0` なら `a[index] == key`、`< 0` なら配列全体に含まれない |
| **`invariant`** | **ループ不変条件**（ループの毎回で必ず成り立つ事実） | `0 <= lo <= hi <= a.Length` かつ「区間 `[lo, hi)` の**外側**には絶対に `key` がない」 |
| **`decreases`** | **停止性の測度**（毎回必ず小さくなる 0 以上の数） | `hi - lo` — 毎ステップ探索区間が狭まるので無限ループしない！ |

### なぜ「ループ不変条件」を書かないといけないの？

Z3 は「ループが何回回るか（10 回か 1 億回か）」を全部展開できません。
そこで、高校の **数学的帰納法** と同じ仕組みを使います：
1. ループに入る**前**に `invariant` が成り立つ（$n = 0$）
2. ある周で `invariant` が成り立てば、1 周進んだ**後**も `invariant` が成り立つ（$n \to n + 1$）
3. ループを抜けたとき（`lo == hi`）、区間 `[lo, hi)` は空なので「区間の外＝配列全体」に `key` がないことが即座に導かれ、事後条件が証明される！

---

## 3. フレーム条件と抽象モデル（`RingBuffer.dfy` — Verus との違い！）

対象コード: [`src/RingBuffer.dfy`](../src/RingBuffer.dfy)

Rust / Verus には「所有権（Ownership）」があるため、他人のメモリを勝手に書き換えられないことが型システムで保証されます。
一方 Dafny のようなオブジェクト指向言語には所有権がないため、代わりに **フレーム条件（Frame Conditions）** を書きます：

- **`reads this, data`**: この関数は `this` と配列 `data` **だけ**を読む（他のメモリに依存しない）
- **`modifies this, data`**: このメソッドは `this` と `data` **だけ**を書き換えてよい（それ以外の世界のメモリは一切壊さない）
- **`ghost`**: 検証のためだけに存在し、コンパイル後の実行ファイルからは消える仕様用の関数・述語
- **`old(...)`**: メソッド実行**前**の値を指す

### 精密化（Refinement）のテクニック：`Contents(): seq<int>`

リングバッファは配列の中で `head` と `(head + count) % data.Length` がぐるぐる折り返すため、配列の添字だけで仕様を書くと複雑になります。
そこで `ghost function Contents(): seq<int>` という **「リングバッファの中身を論理的な 1 本の列として見た理想モデル」** を定義します。すると仕様はたったこれだけに！

- `Enqueue(x)`: `ensures Contents() == old(Contents()) + [x]`（末尾に `x` が付く）
- `Dequeue()`: `ensures x == old(Contents())[0] && Contents() == old(Contents())[1..]`（先頭が抜ける）

Z3 は剰余演算 `%` の折り返し（wrap-around）まで含めて、配列実装がこの理想モデルと完全に一致することを自動証明してくれます！

---

## 4. Lean 4 との直接比較（`LPCertificate.dfy`）

対象コード: [`src/LPCertificate.dfy`](../src/LPCertificate.dfy)
比較対象: [`lean-sandbox/LeanSandbox/LPCertificate.lean`](../../lean-sandbox/LeanSandbox/LPCertificate.lean)

Lean 4 で書いた「線形計画問題の弱双対性＋最適性証明書チェッカー」を、そのまま Dafny に移植しました。見比べると **「SMT が得意なこと」と「人間が助けるべきこと」の境界線** がはっきり見えます：

- **Z3 が自動でやってくれること**:
  - 実数（`real`）の線形不等式の変形（`a <= b` と `0 <= c` から `a * c <= b * c` 等）
  - ループや配列の境界チェック
  - `for` ループの実行結果から `IsPrimalFeasible` / `IsDualFeasible` をまとめる作業
- **人間が短い `lemma`（帰納法）で教えること**:
  - 再帰関数 `Sum(n, f)` の性質（`SumLe`, `SumAdd`, `SumComm` のような「$n$ に関する帰納法が必要な等式」）
  - Z3 は「帰納法を自分で思いつく」のは苦手なので、3〜5 行の `lemma` だけ書いてあげると、あとは `WeakDuality` と `CheckOptimalCert` を一気に自動証明してくれます！

---

## 振り返りまとめ

- **Dafny** は「契約 (`requires`/`ensures`) ＋ループ不変条件 (`invariant`) ＋停止性 (`decreases`)」を書くだけで、裏側の Z3 が証明を自動化する。
- 可変状態を持つクラスでは **`reads` / `modifies`（フレーム条件）** と **抽象モデル (`ghost function`)** を使うことで、折り返し処理のあるデータ構造も簡潔に検証できる。
- `LPCertificate.dfy` のように、帰納法が必要な骨格だけ短い `lemma` で与えれば、残りの算術・不等式変形は SMT に丸投げできるのが Dafny の強み。
