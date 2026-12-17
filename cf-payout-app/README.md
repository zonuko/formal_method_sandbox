# cf-payout-app

**同人電子書籍サイト向け クリエイター売上管理・締め・支払出力・組戻基盤**のサンプルアプリです。

**フル Rust（Leptos WASM + Cloudflare Workers / D1 / Durable Objects）** と **3 種類の形式手法（Verus / Kani / TLA+）** を 1 つの Cargo Workspace で統合し、**「仕様と実装の GAP を極小にする」** 設計を実演しています。

## アーキテクチャ概要

- **ドメイン核 (`crates/domain-core`)** — 純粋 Rust（HTTP / DB / DOM 非依存）
  - 売上計上（手数料 15%）・月次締め・支払バッチ出力・振込確定・**組戻（返戻＋組戻手数料上限クランプ）**・振込 CSV 出力＆検算
  - **Verus** ([`crates/domain-core/verus/ledger_proof.rs`](crates/domain-core/verus/ledger_proof.rs)): 無界の演繹証明（会計恒等式・オーバーフロー不在・締め後改ざん禁止・二重出力禁止）
  - **Kani** ([`crates/domain-core/src/ledger.rs`](crates/domain-core/src/ledger.rs)): 有界モデル検査（任意 5 ステップ操作列×任意 `u64` 金額での全探索）
- **並行・冪等性仕様 (`specs/PayoutWorkflow.tla`)** — **TLA+ / TLC**
  - 重複リトライ・締め競合・組戻再振込を含めた Safety（金額保存・二重出力禁止）＋ Liveness（出力バッチはいずれ必ず決着）を全状態探索
- **共有通信型 (`crates/protocol`)** — フロント⇔バックで `serde` 型を 100% 共有
- **バックエンド (`crates/worker-api`)** — **Cloudflare Workers (`workers-rs`) + Durable Objects + D1**
  - **Durable Object (`CreatorLedgerDO`)**: クリエイター単位の単一スレッド直列実行＋冪等キー＋検証済み `AccountLedger`
  - **D1 (`migrations/0001_init.sql`)**: クリエイター一覧・売上明細・支払履歴・全銀風振込 CSV の横断検索＆集約
- **フロントエンド (`crates/frontend`)** — **Leptos (CSR → WASM)**
  - `domain-core` と `protocol` をブラウザ上で直接実行
  - **ローカル WASM デモモード**（Workers 未起動でも `trunk serve` だけで全業務フローとリアルタイム会計恒等式チェックを体験可能）と **Cloudflare API モード** を切替可能
- **詳細解説ガイド**: [`docs/guide-cf-payout.md`](docs/guide-cf-payout.md)

## 検証・ビルド・起動コマンド

### 1. 単体テスト
```powershell
cd cf-payout-app
cargo test -p domain-core -p protocol
```

### 2. Verus による無界演繹証明
```powershell
# Verus CLI をインストールまたは .tools/verus に配置後
verus crates/domain-core/verus/ledger_proof.rs
```

### 3. TLA+ (TLC) によるモデル検査
```powershell
java -cp ../tla-sandbox/.tools/tla2tools.jar tlc2.TLC `
  -cleanup -deadlock `
  -config specs/PayoutWorkflow.cfg specs/PayoutWorkflow.tla
```

### 4. Kani による有界モデル検査（Linux / macOS / WSL / GitHub Actions）
```bash
cargo kani -p domain-core
```

### 5. フロントエンド起動（ローカル WASM デモ）
```powershell
cd crates/frontend
trunk serve --open
# http://localhost:8080 で全業務フロー＋リアルタイム会計恒等式監査を操作できます
```

### 6. Cloudflare Workers + D1 + Durable Objects ローカル起動 / デプロイ
```powershell
# 初回のみ: worker-build と wrangler を導入
cargo install worker-build
npm install -g wrangler

# D1 マイグレーション（ローカル）
wrangler d1 migrations apply cf-payout-db --local

# フロントエンド WASM ビルド
cd crates/frontend && trunk build --release && cd ../..

# Workers ローカル起動（フロント静的アセット + /api/* 統合）
wrangler dev
```
