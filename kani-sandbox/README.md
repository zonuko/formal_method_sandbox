# kani-sandbox

**実コード 有界モデル検査（Bounded Model Checking / BMC）** を学ぶための Rust + Kani サンドボックスです。

## ファイル構成

- [`src/binary_search.rs`](src/binary_search.rs) — Dafny の [`BinarySearch.dfy`](../dafny-sandbox/src/BinarySearch.dfy) と同じ二分探索を、**不変条件ゼロ**で Kani 検証
- [`src/ring_buffer.rs`](src/ring_buffer.rs) — 固定長リングバッファに対する **差分検証（Differential Verification）**（任意の操作列で単純配列モデルと一致することを網羅証明）
- [`src/safe_math.rs`](src/safe_math.rs) — 整数オーバーフローの自動反例発見（`#[kani::should_panic]`）と、`unsafe` (`get_unchecked`) の安全性検証
- [`docs/guide-kani.md`](docs/guide-kani.md) — 高校〜大学 1 年向けのやさしい解説ガイド

## 実行方法

### 1. 通常のユニットテスト（Windows / macOS / Linux 共通）

```powershell
cd kani-sandbox
cargo test
```

### 2. Kani による有界モデル検査（Linux / macOS / Windows は WSL 経由）

※ Kani は公式に Linux / macOS をサポートしているため、Windows 環境では **WSL (Ubuntu)** または **GitHub Actions CI (`ubuntu-latest`)** 上で実行します。

```bash
# WSL (Ubuntu) での初回セットアップ
wsl --install -d Ubuntu   # ※未導入の場合のみ（Windows PowerShell で実行）

# Ubuntu 内で Rust & Kani をインストール
cargo install --locked kani-verifier
cargo kani setup

# 全 #[kani::proof] ハーネスを検証
cd kani-sandbox
cargo kani
```
