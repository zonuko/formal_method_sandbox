# formal_method_sandbox

形式手法の **4 大パラダイム** を実際に動かしながら比較・学習するための個人サンドボックスです。

> **まず全体像をつかみたい方へ**: [形式手法 4 大パラダイム横断ガイド（Lean 4 / Dafny / TLA+ / Kani 比較）](docs/paradigms-overview.md)

## 4 大パラダイムとディレクトリ構成

| パラダイム | ディレクトリ | ツール | 特徴（一言） |
|---|---|---|---|
| **1. 対話的定理証明 (ITP)** | [`lean-sandbox/`](lean-sandbox/) | **Lean 4** (`v4.36.0`) | 無限ドメインの数学・アルゴリズムを対話的に完全証明 |
| **2. 演繹的プログラム検証 (SMT)** | [`dafny-sandbox/`](dafny-sandbox/) | **Dafny** (`4.11.0`) | 契約・ループ不変条件・フレーム条件を書き、Z3 で自動証明 |
| **3. 仕様レベル モデル検査** | [`tla-sandbox/`](tla-sandbox/) | **TLA+ / TLC** (`v1.8.0`) | 並行・分散プロトコルの全状態を探索し、バグの反例トレースを自動発見 |
| **4. 実コード 有界モデル検査 (BMC)** | [`kani-sandbox/`](kani-sandbox/) | **Kani (Rust)** | 不変条件ゼロで Rust 実コードを有界範囲の全入力に対して網羅検証 |

---

## 各サンドボックスの詳細

### 1. [`lean-sandbox/`](lean-sandbox/) — Lean 4（対話的定理証明）

同じ線形計画問題（LP）に対して「事後検証」「構成的証明」「証明書検証」の 3 アプローチを実装・比較しています。

- [`LeanSandbox/Basic.lean`](lean-sandbox/LeanSandbox/Basic.lean) — 帰納的型・証明の基礎メモ
- [`LeanSandbox/Simplex.lean`](lean-sandbox/LeanSandbox/Simplex.lean) — 有理数による二段階シンプレクス法
- [`LeanSandbox/SimplexProof.lean`](lean-sandbox/LeanSandbox/SimplexProof.lean) — シンプレクス法の健全性証明（事後検証）
- [`LeanSandbox/Farkas.lean`](lean-sandbox/LeanSandbox/Farkas.lean) — Farkas の補題の構成的証明と LP ソルバー（構成的証明）
- [`LeanSandbox/LPCertificate.lean`](lean-sandbox/LeanSandbox/LPCertificate.lean) — 証明書検証 (Certifying Algorithm) による LP 検証器と未検証命令型ソルバー
- [`docs/`](lean-sandbox/docs/) — 学習ノート・入門ガイド
  - [第 0 章：全体マップ＆高校数学からの準備](lean-sandbox/docs/guide-00-overview.md)
  - [準備編：このプロジェクトで使う Lean 4 文法・タクティク完全ガイド](lean-sandbox/docs/guide-00b-lean-syntax.md)
  - [第 1 章：シンプレクス法と健全性証明（`Simplex.lean` / `SimplexProof.lean`）](lean-sandbox/docs/guide-01-simplex.md)
  - [第 2 章：Farkas の補題・Fourier–Motzkin 消去法・双対性（`Farkas.lean`）](lean-sandbox/docs/guide-02-farkas.md)
  - [第 3 章：証明書検証の仕組みとコード解説（`LPCertificate.lean`）](lean-sandbox/docs/guide-03-certificate.md)

### 2. [`dafny-sandbox/`](dafny-sandbox/) — Dafny（SMT 自動プログラム検証）

- [`src/BinarySearch.dfy`](dafny-sandbox/src/BinarySearch.dfy) — ホーア論理の基本（`requires` / `ensures` / `invariant` / `decreases`）
- [`src/RingBuffer.dfy`](dafny-sandbox/src/RingBuffer.dfy) — クラス不変条件・フレーム条件（`reads` / `modifies`）・抽象モデルへの精密化
- [`src/LPCertificate.dfy`](dafny-sandbox/src/LPCertificate.dfy) — Lean 4 と同じ LP 最適性証明書チェッカーを Dafny + Z3 で検証
- [Dafny 入門ガイド](dafny-sandbox/docs/guide-dafny.md)

### 3. [`tla-sandbox/`](tla-sandbox/) — TLA+（仕様レベル モデル検査）

- [`specs/BankTransferBuggy.tla`](tla-sandbox/specs/BankTransferBuggy.tla) — ロックなし並行送金のレースコンディションを反例トレースで自動発見
- [`specs/BankTransferSafe.tla`](tla-sandbox/specs/BankTransferSafe.tla) — ロック導入後の Safety（総額保存）＋ Liveness（いつか必ず完了）検証
- [`specs/TwoPhaseCommit.tla`](tla-sandbox/specs/TwoPhaseCommit.tla) — 分散トランザクション二相コミット (2PC) の一貫性検証
- [TLA+ 入門ガイド](tla-sandbox/docs/guide-tla.md)

### 4. [`kani-sandbox/`](kani-sandbox/) — Kani（Rust 実コード有界モデル検査）

- [`src/binary_search.rs`](kani-sandbox/src/binary_search.rs) — Dafny 版と同じ二分探索を**不変条件ゼロ**で Kani 検証
- [`src/ring_buffer.rs`](kani-sandbox/src/ring_buffer.rs) — リングバッファの差分検証（Differential Verification）
- [`src/safe_math.rs`](kani-sandbox/src/safe_math.rs) — オーバーフロー反例発見（`#[kani::should_panic]`）＆ `unsafe` (`get_unchecked`) の安全性検証
- [Kani 入門ガイド](kani-sandbox/docs/guide-kani.md)

### 5. [`cf-payout-app/`](cf-payout-app/) — 実践統合サンプル（フル Rust × Cloudflare × Verus / Kani / TLA+）

同人電子書籍サイト向け **クリエイター売上管理・月次締め・支払出力・組戻基盤** のフルスタックサンプルアプリです。

- [`crates/domain-core/`](cf-payout-app/crates/domain-core/) — 純粋 Rust ドメイン核（**Verus 無界証明** + **Kani 有界検証** + 振込 CSV 検算）
- [`specs/PayoutWorkflow.tla`](cf-payout-app/specs/PayoutWorkflow.tla) — 重複リトライ・締め競合・組戻再振込の **TLA+ モデル検査**
- [`crates/worker-api/`](cf-payout-app/crates/worker-api/) — **Cloudflare Workers (`workers-rs`) + Durable Objects + D1**
- [`crates/frontend/`](cf-payout-app/crates/frontend/) — **Leptos (CSR → WASM)** フル Rust 管理画面（`trunk serve` だけで動くローカル WASM デモモード内蔵）
- [解説ガイド](cf-payout-app/docs/guide-cf-payout.md) / [README](cf-payout-app/README.md)

### 6. [`ticket-escrow-app/`](ticket-escrow-app/) — 実践ハイブリッド構成（案 A：TypeScript 殻 × Rust/WASM Verus コア × 6 層ガード）

イベント向け **座席予約・公式リセール（定価上限）・エスクロー複式精算プラットフォーム** のサンプルアプリです。

- [`crates/verified-core/`](ticket-escrow-app/crates/verified-core/) — **Verus 無界証明**（同一 Rust コードをゼロ GAP で WASM ビルド：在庫保存・複式会計保存・エスクロー一致・ダフ屋禁止・終端吸収・JS 53bit 安全）
- [`crates/wasm-bridge/`](ticket-escrow-app/crates/wasm-bridge/) & [`crates/xtask/`](ticket-escrow-app/crates/xtask/) — 薄い FFI 境界＋Verus チート禁止ガード＋状態遷移図自動生成 (`artifacts/state-chart.md`)
- [`packages/api/`](ticket-escrow-app/packages/api/) & [`packages/ui/`](ticket-escrow-app/packages/ui/) — **Hono API + React/Vite UI**（ブラウザ＆Node 双方で同一の検証済み WASM を実行）
- [`tests/`](ticket-escrow-app/tests/) & [`specs/TicketEscrow.tla`](ticket-escrow-app/specs/TicketEscrow.tla) — L1 アーキテクチャテスト・`slop-guard`・WASM 53bit 境界テスト・`fast-check` Stateful PBT・Playwright E2E・TLA+ モデル検査
- [技術解説＆読み解きガイド](ticket-escrow-app/docs/architecture-guide.md) / [人間レビューガイド（コードレビューの代替 5 項目）](ticket-escrow-app/docs/human-review-guide.md) / [README](ticket-escrow-app/README.md)

### 7. [`verified-web-template/`](verified-web-template/) — 汎用 Web アプリ開発テンプレート（ヘキサゴナル TS × Rust/WASM Verus × ポリシー駆動検証 × コンテナ/Cloudflare 両対応）

最小限の汎用ドメイン核（`workflow` + `quota_ledger`）と、**Core Guards（必須の最低限土台）＋ Pluggable Gates（`verification.policy.json` + `tests/arch/custom/`）** を備えた、そのまま新規プロダクトに転用できる汎用テンプレートです。

- [`verification.policy.json`](verified-web-template/verification.policy.json) & [`tools/run-gate.mjs`](verified-web-template/tools/run-gate.mjs) — 必須 Core Guards を保証しつつアプリ単位で検証レイヤーを柔軟に設計
- [`packages/api/src/`](verified-web-template/packages/api/src/) — 厳格ヘキサゴナル（`ports/`・`domain/`・`adapters/primary/`・`adapters/secondary/`）＋ **Docker コンテナ (`Dockerfile`) & Cloudflare Workers (`wrangler.toml`)** デュアルランタイム
- [検証戦略ガイド](verified-web-template/docs/verification-strategy.md) / [README](verified-web-template/README.md)

---

## 実行コマンド一覧

```bash
# 1. Lean 4
cd lean-sandbox && lake build && lake exe lean-sandbox

# 2. Dafny
cd dafny-sandbox && dafny verify src/BinarySearch.dfy && dafny verify src/RingBuffer.dfy && dafny verify src/LPCertificate.dfy

# 3. TLA+ (TLC)
cd tla-sandbox && java -cp .tools/tla2tools.jar tlc2.TLC -cleanup -config specs/BankTransferSafe.cfg specs/BankTransferSafe.tla

# 4. Kani (ユニットテストは Windows/macOS/Linux 共通、cargo kani は Linux/macOS/WSL)
cd kani-sandbox && cargo test
# (WSL / Linux) cargo kani
```
