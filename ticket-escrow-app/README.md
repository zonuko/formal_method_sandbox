# ticket-escrow-app

**「案 A：TypeScript 殻（React + Hono）× Rust/WASM `verified-core`（Verus ゼロ GAP 証明）× 6 層決定論的ガード」** の実践サンプルアプリです。

テーマは **イベント座席予約・公式リセール（定価上限）・エスクロー複式精算プラットフォーム** です。

## なぜこの構成か（3 リポの知見統合）

| 層 | 技術 | 役割 |
| --- | --- | --- |
| **L1: 静的構造・地雷・チート禁止** | `xtask guard` / `guard:ts` / `oxfmt` / `oxlint` / `eslint-plugin-slop-guard` / `tests/arch/*` | Verus チート (`assume`/`admit`/`#[allow]`) 禁止、TS チート (`@ts-ignore`/`eslint-disable`/`.skip`) 禁止、`wasm-bridge` ロジック混入禁止、依存境界・SQL 隔離・UI カラー直書き禁止、`useEffect`/生タイマー禁止 |
| **L2: 厳格な型・境界契約** | `tsc -b` / Clippy (`unwrap`/`panic`/`f64` 禁止) / `wasm-pack` `.d.ts` / Zod | フロント・バック・WASM 境界の型と 53bit 安全整数契約を強制 |
| **L3: 実装駆動ドキュメント同期** | `xtask statechart --check` / `specs/feature-map.json` | 実装から自動生成される状態遷移図 (`artifacts/state-chart.md`) と UI 共通語彙の鮮度を CI で強制 |
| **L4a: 単体・境界・結合テスト** | `cargo test` (Golden Examples) / `tests/bridge/` / `tests/integration/` | 仕様の勘違い検知（具体例）、TS ⇔ WASM 53bit/u64 境界テスト、Hono HTTP API + 冪等性テスト |
| **L4b: 動的探索検証** | `tests/pbt/` (`fast-check` Stateful PBT) | ランダム操作列（重複冪等キー・違法価格・自己購入含む）に対する全不変条件・終端状態検証 |
| **L5: ランタイム E2E** | `tools/run-e2e.mjs` (Playwright) | 実ブラウザで予約→ダフ屋阻止→リセール→入場精算までを実行し `artifacts/e2e/report.md` とスクショを自動出力 |
| **L6: 形式手法** | **Verus** (`crates/verified-core`) + **TLA+ / TLC** (`specs/TicketEscrow.tla`) | 同一 Rust コードを無界証明（在庫保存・複式会計保存・エスクロー一致・ダフ屋禁止・終端吸収・53bit 安全）＋並行・期限切れ・冪等性の全状態モデル検査 |

> **初めてこのアプリを見る方へ**
> * 全体の目的・設計理由（Why）・15 分で理解する読み解き順: [docs/architecture-guide.md](./docs/architecture-guide.md)
> * 人間のコードレビューを無くす代わりに検証する 5 項目: [docs/human-review-guide.md](./docs/human-review-guide.md)

## セットアップ & 検証コマンド

```bash
cd ticket-escrow-app
npm install
npm run wasm:build

# Gate 1: Fast (L1-L4a: 静的ガード・型・鮮度・Clippy・単体/WASM境界/API結合)
npm run verify:fast

# Gate 2: Golden Gate (Gate 1 + Verus 無界証明 + fast-check PBT + UI ビルド + Playwright E2E)
npm run verify:pr

# Gate 3: Deep (Gate 2 + TLA+ 全状態モデル検査)
npm run verify:deep
```

## ローカル起動（アプリを手で触る）

ターミナルを 2 つ開いて起動します。

```bash
# ターミナル 1: Hono API (http://127.0.0.1:4320)
npm run dev:api

# ターミナル 2: React + Vite + WASM UI (http://localhost:5178)
npm run dev:ui
```

## 人間レビュー用アーティファクト一覧

検証ゲートを実行すると以下が自動生成・更新されます：
- `artifacts/state-chart.md` — `verified-core` から自動生成された Mermaid 状態遷移図＆権限表
- `artifacts/verus-report.txt` — Verus 無界証明ログ
- `artifacts/tla-report.txt` — TLA+ / TLC 全状態探索ログ
- `artifacts/e2e/report.md` & `artifacts/e2e/screenshots/*.png` — Playwright E2E 結果と画面キャプチャ
