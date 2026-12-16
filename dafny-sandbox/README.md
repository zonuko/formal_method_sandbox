# dafny-sandbox

**演繹的プログラム検証（SMT ベース / Auto-active Verification）** を学ぶための Dafny 4 サンドボックスです。

## ファイル構成

- [`src/BinarySearch.dfy`](src/BinarySearch.dfy) — ホーア論理の基本（`requires` / `ensures` / `invariant` / `decreases`）
- [`src/RingBuffer.dfy`](src/RingBuffer.dfy) — クラス不変条件・フレーム条件（`reads` / `modifies`）・抽象仕様への精密化（Refinement）
- [`src/LPCertificate.dfy`](src/LPCertificate.dfy) — Lean 4 の [`LPCertificate.lean`](../lean-sandbox/LeanSandbox/LPCertificate.lean) と同じ LP 最適性証明書チェッカーを Dafny + Z3 で検証（Lean との比較教材）
- [`docs/guide-dafny.md`](docs/guide-dafny.md) — 高校〜大学 1 年向けのやさしい解説ガイド

## セットアップ（Windows）

```powershell
dotnet tool install --global dafny
```

※ `dotnet tool` 版の Dafny には Z3 が同梱されないため、Z3 4.12.1 (`z3-4.12.1.exe`) を `%USERPROFILE%\.dotnet\tools\z3\bin\` に配置するか、`--solver-path` で指定します。

## 検証・実行

```powershell
dafny verify src/BinarySearch.dfy
dafny verify src/RingBuffer.dfy
dafny verify src/LPCertificate.dfy

dafny run src/BinarySearch.dfy
dafny run src/RingBuffer.dfy
dafny run src/LPCertificate.dfy
```
