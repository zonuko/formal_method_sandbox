# Kani 完全解説ガイド：文法・有界モデル検査・3 ファイル徹底読解

このガイドでは、`kani-sandbox` にある 3 つの Rust ファイルの中身を、**高校〜大学 1 年レベル**で 1 行ずつ理解できるように解説します。

- [src/binary_search.rs](../src/binary_search.rs) — 不変条件ゼロで二分探索を網羅検証（Dafny 版との対比）
- [src/ring_buffer.rs](../src/ring_buffer.rs) — 差分検証（Differential Verification）によるリングバッファ検証
- [src/safe_math.rs](../src/safe_math.rs) — オーバーフロー反例発見＆`unsafe` (`get_unchecked`) の安全性検証

---

## 第 1 部：有界モデル検査 (BMC) の仕組みと Kani 基本文法

### 1.1 Kani は裏側で何をしているの？（1 本の巨大な論理式に変換！）

普通のテスト（`cargo test`）は、`a = [1, 3, 5]` のように **具体的な入力を数パターン** 実行するだけです。
では、`let lo: u32 = kani::any(); let hi: u32 = kani::any();` と書くと、$2^{32} \times 2^{32} = 2^{64} \approx 1.8 \times 10^{19}$ 通りもの入力があります。ループで 1 個ずつ試したら宇宙が終わっても終わりません！

Kani（裏側のエンジンは **CBMC**）が数秒で全部チェックできる秘密は **「記号化＋SAT/SMT ソルバー」** です：

1. Rust コンパイラでコードを中間表現 (MIR) に変換し、**ループを最大 `unwind` 回ぶん展開して 1 本の直線プログラムにする**。
2. 各変数を具体的な数値ではなく **「32 ビットや 64 ビットの記号（未知数 $x_0, x_1, \dots$）」** として扱い、プログラム全体の挙動を **1 つの巨大な論理式 $F(x)$** に翻訳する。
3. そこに「オーバーフロー・配列外アクセス・パニック・`assert!` 違反・`unsafe` の未定義動作のいずれかが起きる」という条件 $B(x)$ をくっつけ、SAT/SMT ソルバーにこう聞く：
   > **「$F(x) \land B(x)$ を満たす（＝バグを起こす）入力 $x$ は 1 つでも存在するか？」**
4. **存在しない（UNSAT）** → 範囲内の全 $2^{64}$ 通り・$2^{128}$ 通りの入力で **絶対にバグが起きないことが数学的に確定！**
5. **存在する（SAT）** → バグを起こす **具体的な反例入力**（例：`lo = 2147483648, hi = 2147483648`）を即座に表示！

### 1.2 Kani 基本文法チートシート

| 書き方 | 意味 |
|---|---|
| `#[cfg(kani)]` | `cargo kani` でビルドするときだけ有効にする設定（通常の `cargo test` では無視される） |
| `#[kani::proof]` | この関数を Kani の検証対象（**プルーフハーネス**）として登録する |
| `kani::any()` | その型が取り得る **すべての値** を表す記号値を生成する（`bool`, `u32`, `i32`, `[i32; 4]` など） |
| `kani::assume(P)` | 事前条件の絞り込み（「`P` が成り立つ入力だけを対象とする」＝ Dafny の `requires` に対応） |
| `assert!(Q)` / `assert_eq!` | 検証したい事後条件（＝ Dafny の `ensures` に対応） |
| `#[kani::unwind(N)]` | ループを最大 `N` 回まで展開する上限。`N` が足りないと Kani が「展開不足（unwinding assertion failed）」と教えてくれるので見逃しがない！ |
| `#[kani::should_panic]` | 「この関数にはパニックを起こす入力が必ず存在するはず」という逆向きの確認 |
| `Cargo.toml` の `check-cfg = ['cfg(kani)']` | 通常の `cargo test` 時に「`kani` という `cfg` を知らないよ」というコンパイラ警告を出さないための設定 |

---

## 第 2 部：`src/binary_search.rs` の徹底解説（Dafny 版との直接比較）

対象コード: [`src/binary_search.rs`](../src/binary_search.rs)
比較対象: [`dafny-sandbox/src/BinarySearch.dfy`](../../dafny-sandbox/src/BinarySearch.dfy)

### 2.1 コード本体は「ただの普通の Rust」！

```rust
pub fn binary_search(slice: &[i32], key: i32) -> Option<usize> {
    let mut lo: usize = 0;
    let mut hi: usize = slice.len();

    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if slice[mid] < key {
            lo = mid + 1;
        } else if key < slice[mid] {
            hi = mid;
        } else {
            return Some(mid);
        }
    }
    None
}
```

Dafny 版（や Verus 版）と見比べると一目瞭然です。**`invariant` も `decreases` も `requires` も 1 文字も書かれていません！** 既存の Rust プロダクトコードを 1 行も変えずにそのまま検証対象にできます。

### 2.2 プルーフハーネスの読み方

```rust
    #[kani::proof]
    #[kani::unwind(6)]
    fn verify_binary_search() {
        let arr: [i32; 4] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= arr.len());

        let slice = &arr[..len];
        kani::assume(is_sorted(slice));

        let key: i32 = kani::any();
        match binary_search(slice, key) {
            Some(idx) => {
                assert!(idx < slice.len());
                assert_eq!(slice[idx], key);
            }
            None => {
                let mut i = 0;
                while i < slice.len() {
                    assert_ne!(slice[i], key);
                    i += 1;
                }
            }
        }
    }
```

1. `let arr: [i32; 4] = kani::any();` と `len <= 4` で、**長さ 0, 1, 2, 3, 4 のあり得る全 `i32` スライス**（要素は $-2^{31} \sim 2^{31}-1$ の全通り！）を一気に生成。
2. `kani::assume(is_sorted(slice))` で昇順に並んだスライスだけに絞り込む。
3. **なぜ `#[kani::unwind(6)]` なの？**
   - `is_sorted` や `None` 側の検証ループは最大 4 回回り、最後の終了判定（`i < 4` が偽になる回）も含めて **最大 5 回** ループ条件をチェックするため、余裕を持って `6` を指定しています。
   - もし `#[kani::unwind(2)]` のように小さくしすぎると、Kani は黙って通すのではなく **「ループが 2 回以内に終わらない経路がある（unwinding assertion failed）」とエラーで警告** してくれるため、安全側（健全）に倒れます！

---

## 第 3 部：`src/ring_buffer.rs` の徹底解説（差分検証 / Differential Verification）

対象コード: [`src/ring_buffer.rs`](../src/ring_buffer.rs)
比較対象: [`dafny-sandbox/src/RingBuffer.dfy`](../../dafny-sandbox/src/RingBuffer.dfy)

### 3.1 「差分検証」って何？

リングバッファは `head` と `wrap_index` を使って配列の末尾から先頭へ折り返すため、添字計算のバグ（1 個ズレ＝Off-by-one）が入りやすいデータ構造です。
Dafny 版では `ghost function Contents()` とクラス不変条件 `Valid()` を書いて証明しました。

Kani ではもっと直感的な **差分検証（Differential Verification）** を使います：

```text
               任意の操作列 (enqueue(x) / dequeue() を 5 回)
                        ╱                        ╲
                       ▼                          ▼
           [本番実装: RingBuffer<3>]     [参照モデル: 単純配列シフト]
           (head と折り返しで高速 O(1))   (遅いが誰が見ても絶対に正しい)
                        ╲                        ╱
                         ▼                      ▼
                  毎ステップで返り値と len() が完全一致する！
```

```rust
    #[kani::proof]
    #[kani::unwind(7)]
    fn verify_ring_buffer_matches_model() {
        let mut rb: RingBuffer<3> = RingBuffer::new();
        let mut model = [0i32; 3];
        let mut model_len: usize = 0;

        for _ in 0..5 {
            let do_enqueue: bool = kani::any();
            if do_enqueue {
                let x: i32 = kani::any();
                let res = rb.enqueue(x);
                ...
            } else {
                let res = rb.dequeue();
                ...
            }
            assert_eq!(rb.len(), model_len);
        }
    }
```

- `do_enqueue: bool = kani::any()` を 5 回繰り返すことで、$2^5 = 32$ 通りの「追加／取り出し」の順序（満杯時の追加失敗、空のときの取り出し、末尾から先頭への折り返しをすべて含む！）と、各回に入れる任意の `i32` 値の全組み合わせを一気に網羅検証します！

---

## 第 4 部：`src/safe_math.rs` の徹底解説（オーバーフロー & `unsafe`）

対象コード: [`src/safe_math.rs`](../src/safe_math.rs)

### 4.1 なぜ `(lo + hi) / 2` はダメで、`lo + (hi - lo) / 2` は絶対に安全なの？

高校数学の不等式で確認しましょう！`u32` の範囲は $0 \le lo \le hi \le 2^{32} - 1$ です。

- **`buggy_midpoint`: `(lo + hi) / 2`**
  - たとえば $lo = hi = 2^{31} = 2{,}147{,}483{,}648$ のとき、$lo + hi = 2^{32} > 2^{32} - 1$ となり、**割り算をする前に足し算が `u32` の上限を超えてオーバーフロー（パニック）** します！
  - `verify_buggy_midpoint_overflows` には `#[kani::should_panic]` が付いており、Kani が実際にこのオーバーフローを検出することを確認しています。
- **`safe_midpoint`: `lo + (hi - lo) / 2`**
  1. $lo \le hi$ なので $0 \le hi - lo \le 2^{32} - 1$（引き算は絶対にアンダーフローしない！）。
  2. $\lfloor (hi - lo) / 2 \rfloor \le hi - lo$ なので、
     $$lo \;\le\; lo + \left\lfloor \frac{hi - lo}{2} \right\rfloor \;\le\; lo + (hi - lo) \;=\; hi \;\le\; 2^{32} - 1$$
     よって **足し算も絶対にオーバーフローせず、しかも常に `lo <= mid <= hi` が成り立つ！**
  - `verify_safe_midpoint` は、全 $2^{64}$ 通りの `(lo, hi)` ペアに対してこれを自動検証します。

### 4.2 `unsafe` (`get_unchecked`) の未定義動作 (UB) 不在を検証する

```rust
pub fn safe_get_clamped(slice: &[i32], idx: usize) -> Option<i32> {
    if slice.is_empty() {
        return None;
    }
    let clamped = if idx < slice.len() { idx } else { slice.len() - 1 };
    // SAFETY: slice は非空であり、clamped < slice.len() が必ず成り立つ
    Some(unsafe { *slice.get_unchecked(clamped) })
}
```

Rust の通常コードは配列境界チェックをしてくれますが、性能最適化のために `unsafe { *slice.get_unchecked(...) }` を使うと、境界外アクセスが即座に **未定義動作（UB）** になります。
Kani は `unsafe` ブロックの中身も容赦なく検証し、**ヌルポインタ参照・範囲外メモリ読み書き・アライメント違反・整数オーバーフロー** が 1 パターンでも起きるなら反例を突きつけます。`verify_safe_get_clamped_no_ub` が通ることで、この `unsafe` ラッパーの安全性が裏付けられます！

---

## 第 5 部：ローカル（WSL）と GitHub Actions CI での確認方法

- **Windows ローカル**: `cargo test` で通常のユニットテスト 4 件が即座に走ります。
- **GitHub Actions CI**: [`.github/workflows/kani_ci.yml`](../../.github/workflows/kani_ci.yml) により、push のたびに `ubuntu-latest` 上で **`cargo test` と `cargo kani`（全 5 つの `#[kani::proof]` ハーネス）が自動実行** されます。
- **手元で `cargo kani` を回したいとき**: WSL に Ubuntu を入れて `cargo install --locked kani-verifier && cargo kani setup` を実行すれば、手元でも即座に反例出力などを実験できます。

---

## 振り返りまとめ

- **Kani** は、ループを有界展開してプログラム全体を SAT/SMT の論理式に変換し、**不変条件ゼロで普通の Rust 実コードを網羅検証**する。
- **`binary_search.rs`**: コードを 1 行も書き換えずに、長さ 4 以下の全ソート済み配列に対する仕様成立を確認。
- **`ring_buffer.rs`**: 高速実装と単純モデルを並べる **差分検証** で、折り返しを含む全操作列の正しさを確認。
- **`safe_math.rs`**: 普通のテストで見逃しやすい整数オーバーフローの反例発見と、`unsafe` (`get_unchecked`) の安全性検証を実演。
