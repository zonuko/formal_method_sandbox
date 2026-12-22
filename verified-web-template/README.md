# verified-web-template

**Hexagonal TypeScript Shell (React + Hono) × Rust/WASM Verus-Verified Core × Policy-Driven Verification Gates** の汎用 Web アプリ開発テンプレートです。

* **最小限の汎用ドメイン核**（`workflow`: `Draft → Active → Archived` + `quota_ledger`: `used + remaining == limit`）だけを載せているため、新規プロダクト開始時にそのまま差し替えて使えます。
* **Core Guards（外せない最低限の土台）** と **Pluggable Gates（`verification.policy.json` + `tests/arch/custom/` でアプリごとに育てる検証層）** を分離しています。
* **Verification-First PR Review**：CI が検証結果・アクティブポリシー・Verus 契約差分・ガード/Trust Boundary アラート・E2E スクショを PR へ自動集約します。
* **デュアルインフラ対応**：同一のヘキサゴナル Hono API＋同一の `.wasm` を **Docker コンテナ（Cloud Run / Fly.io / ECS 等）** と **Cloudflare Workers（エッジ）** の両方へそのままデプロイできます。

> **設計思想と検証ポリシーの育て方**: [docs/verification-strategy.md](./docs/verification-strategy.md)

---

## クイックスタート

```bash
cd verified-web-template
npm install
npm run wasm:build
npm run statechart

# ポリシー駆動の検証ゲート（verification.policy.json に従って実行）
npm run verify:fast     # 開発ループ向け（Core Guards + fast ゲート）
npm run verify:pr       # PR 完了条件（+ Verus + PBT + UI Build + Playwright E2E）
npm run verify:deep     # モデル検査含むフル検証（+ TLA+）
npm run review:summary  # PR Review Packet をローカル生成
```

### ローカル開発起動

```bash
# ターミナル 1: Hexagonal Hono API (http://127.0.0.1:4330)
npm run dev:api

# ターミナル 2: React + Vite + WASM UI (http://localhost:5188)
npm run dev:ui
```

---

## デプロイ（コンテナ / Cloudflare Workers）

### 1. Docker コンテナ（Cloud Run / Fly.io / ECS / Kubernetes）

単一のマルチステージ [Dockerfile](./Dockerfile) で Rust WASM → React UI → Node ランタイム（`/api/*` + UI 静的配信、`PORT=8080`、`/api/health`）をビルドします。

```bash
docker build -t my-verified-app .
docker run -p 8080:8080 my-verified-app
```

### 2. Cloudflare Workers（エッジコンピューティング）

[wrangler.toml](./wrangler.toml) と [entry.cloudflare.ts](./packages/api/src/entry.cloudflare.ts) により、同一の Hono ルート＋`CompiledWasm`＋静的アセットをエッジへデプロイできます。

```bash
npm run wasm:build
npm run build:ui
npx wrangler dev     # ローカル Workers 検証
npx wrangler deploy  # エッジへデプロイ
```

---

## 新しいアプリを始めるときの差し替えポイント（4 ステップ）

1. **`verification.policy.json` を調整**：このアプリで何を必須検証にするか（`verus` / `tla` / `pbt` / `e2e` / `slopGuard` 等）を決める。
2. **`crates/verified-core/src/` を書き換え**：`workflow.rs` / `quota_ledger.rs` を自アプリの核（課金・権限・在庫・状態遷移など）に差し替え、`crates/wasm-bridge/` に薄い FFI を公開。
3. **`packages/api/src/` にドメイン＆本番 Adapter を実装**：`ports/` に合わせて D1 / PostgreSQL / Durable Objects の Secondary Adapter を実装（SQL は `db/queries/` へ隔離）。
4. **`tests/arch/custom/` に自社・自アプリ固有の地雷ルールを追加**：再発させたくないアーキテクチャ・性能・セキュリティ規約を機械テストとして育てる。
