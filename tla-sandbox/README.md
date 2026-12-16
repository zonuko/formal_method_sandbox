# tla-sandbox

**仕様レベル モデル検査（Model Checking）** を学ぶための TLA+ (TLC) サンドボックスです。

## ファイル構成

- [`specs/BankTransferBuggy.tla`](specs/BankTransferBuggy.tla) — ロックなしの並行送金モデル（TLC が**反例トレース＝バグの再現手順**を自動発見するデモ）
- [`specs/BankTransferSafe.tla`](specs/BankTransferSafe.tla) — 排他ロックを導入した並行送金モデル（**Safety（安全性）＋ Liveness（活性）** の両方を全状態検証）
- [`specs/TwoPhaseCommit.tla`](specs/TwoPhaseCommit.tla) — 分散システムの古典プロトコル **二相コミット (2PC)**（3 台の RM でスプリットブレインが絶対に起きないことを全状態探索）
- [`docs/guide-tla.md`](docs/guide-tla.md) — 高校〜大学 1 年向けのやさしい解説ガイド

## セットアップ & 実行（Windows / JDK 17+）

1. `tla2tools.jar` を入手して `.tools/tla2tools.jar` に配置（PowerShell）：

```powershell
New-Item -ItemType Directory -Force -Path ".tools" | Out-Null
Invoke-WebRequest `
  -Uri "https://github.com/tlaplus/tlaplus/releases/latest/download/tla2tools.jar" `
  -OutFile ".tools/tla2tools.jar"
```

2. モデル検査の実行：

```powershell
# 安全な並行送金（Safety + Liveness）→ エラー 0 で通過
java -cp .tools/tla2tools.jar tlc2.TLC -cleanup -config specs/BankTransferSafe.cfg specs/BankTransferSafe.tla

# 二相コミット (2PC) → エラー 0 で通過
java -cp .tools/tla2tools.jar tlc2.TLC -cleanup -deadlock -config specs/TwoPhaseCommit.cfg specs/TwoPhaseCommit.tla

# バグ入り並行送金 → 狙い通り MoneyConserved 違反の反例トレースを発見！
java -cp .tools/tla2tools.jar tlc2.TLC -cleanup -config specs/BankTransferBuggy.cfg specs/BankTransferBuggy.tla
```
