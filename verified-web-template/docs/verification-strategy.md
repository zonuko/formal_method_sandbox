# 検証戦略ガイド：Core Guards とアプリ固有の検証レイヤーの育て方

## 1. なぜ「固定のフル検証」ではなく 2 層構造（Core + Pluggable）にするのか

AI による実装コストが急激に下がる中、**組織やプロダクトのエンジニアリング力・競争力は「どう書くか」から「何をどうやって検証して OK とするか（検証対象・仕様・ガードレールの設計力）」へ移っていく** と考えています。

しかし、すべてのアプリに最初から重い形式手法を強制すると開発が止まり、逆に何のガードもなければ AI や人間の変更で設計が一瞬で溶けます。

そこで本テンプレートは検証を次の **2 層** に明確分離し、[`verification.policy.json`](../verification.policy.json) で宣言的に管理します。

---

## 2. 変えてはいけない土台：Core Guards（常に必須）

`tools/run-gate.mjs` により、以下 4 つは `verification.policy.json` で無効化できない **最低限の担保** として常に強制されます。

| Core Guard | 実装場所 | 何を守るか |
| --- | --- | --- |
| **チート・抜け道禁止** | `crates/xtask` (`guard`) / `tools/check-guards.mjs` | `assume()` / `admit()` / `#[allow]` / `@ts-ignore` / `eslint-disable` / `.skip(` による検証回避を遮断 |
| **ヘキサゴナル＆境界純粋性** | `crates/xtask` / `tests/arch/hexagonal.test.ts` / `sqlIsolation.test.ts` | `verified-core` の I/O 隔離、`wasm-bridge` の薄さ、`domain`/`ports` からの外部依存排除、生 SQL 隔離 |
| **厳格な型・パニック禁止** | `tsc -b` / `cargo clippy -- -D warnings` / `oxlint` / `oxfmt` | `unwrap`/`expect`/`panic`/`f64` 禁止、クライアント/サーバー型分離 |
| **TS ⇔ WASM 境界検証** | `tests/bridge/wasmBridge.test.ts` / `tests/integration/api.test.ts` | JS 53bit 安全整数境界（`2^53 - 1`）・負数・小数・`u64::MAX` の安全な拒否と HTTP 契約 |

---

## 3. アプリごとに設計・育成する層：Pluggable Gates & `tests/arch/custom/`

プロダクトの特性・リスク・フェーズに合わせて、[`verification.policy.json`](../verification.policy.json) の `gates` で **有効/無効 (`enabled`) と実行タイミング (`requiredIn: "fast" | "pr" | "deep"`)** を調整します。

| Gate | いつ有効にすべきか / いつ外してよいか |
| --- | --- |
| **`verus`**（無界数学証明） | 決済・台帳・権限・枠管理など「1 ミリの破綻も許されない核」に有効。薄い CRUD アプリなら初期は `enabled: false` で開始し、重要コアが固まった段階で有効化も可能 |
| **`tla`**（並行モデル検査） | 分散リトライ・排他競合・タイムアウト設計があるときに有効化 |
| **`statechart`**（状態図自動同期） | 明確な状態機械を持つ場合に有効化。PR レビューの主材料になる |
| **`slopGuard`**（UI 規約） | 一般 UI コンポーネントでの生 `useEffect` / 生タイマー / コメントを禁止。地図・WebSocket・外部ウィジェットなど本当に副作用が必要な処理は SQL 隔離と同じ発想で **`packages/ui/src/effects/` に隔離して許可** する設計 |
| **`archRules` + `tests/arch/custom/`** | **企業の競争力が最も宿る場所。** そのプロダクト固有の地雷（例：空間インデックス破壊クエリ禁止、マルチテナント `tenant_id` 漏れ防止、個人情報ログ出力禁止、特定 SDK 直接呼び出し禁止）をテストとして蓄積する |
| **`uiUnit`**（`tests/unit/`） | UI の純粋 ViewModel 関数や Zod スキーマ異常系をミリ秒で検証 |
| **`pbt`**（`tests/pbt/`） | 永続化・冪等性・コアを組み合わせたランダム操作列での不変条件チェック |
| **`e2e`**（Playwright） | 実ブラウザ＋実 WASM での重要導線検証と人間 UX レビュー用スクショ出力 |

---

## 4. Verification-First PR レビューの回し方

本テンプレートは **「PR で実装コードを 1 行ずつ読む」のではなく、CI が自動投稿する PR Review Packet（検証結果・アクティブポリシー・契約差分・リスクアラート）でマージ判断する** ワークフローを前提としています。

1. **検証エビデンス確認**：全必須ゲートが緑であり、意図しないゲートが無効化されていないか（`Active Verification Policy` 表で確認）
2. **ハイリスクアラート確認**：
   - `⚠️ Guardrails / Verification Policy Modified` が出た PR は **`verification.policy.json` やガードが緩められていないか** を必ず人間が目視（`.github/CODEOWNERS` でも保護）
   - `⚠️ Trust Boundary Modified` が出た PR は **排他・永続化・認証・53bit 境界の前提** が壊れていないか確認
3. **仕様と体験の確認**：抽出された Verus 契約差分・`artifacts/state-chart.md`・`e2e-evidence` スクショがビジネス要件と一致していればマージ

ローカルでも `npm run review:summary` で同じレポートをいつでも確認できます。

---

## 5. ヘキサゴナル構造とデュアルランタイム（コンテナ / Cloudflare Workers）

`packages/api/src/` は厳格な **Ports & Adapters** で分離されており、インフラ切り替え時にドメインコードは 1 行も変更しません。

```text
packages/api/src/
├── ports/                    # 外部契約 (VerifiedCorePort, StateRepositoryPort[async runAtomic], AuditObserverPort)
├── domain/                   # 純粋ドメインサービス (HTTP / DB / Node / CF 非依存)
├── adapters/
│   ├── primary/httpRoutes.ts # Web Standard Hono (Node / Cloudflare 共通)
│   └── secondary/
│       ├── inMemoryStateRepository.ts    # Promise キュー直列化 (→ 本番は PostgreSQL TX / DO に差し替え)
│       ├── consoleAuditObserver.ts       # 本番不変条件違反の構造化アラートログ出力
│       ├── nodeWasmCoreAdapter.ts        # Node / Docker コンテナ用 WASM ロード
│       └── cloudflareWasmCoreAdapter.ts  # Cloudflare Workers 用 CompiledWasm ロード
├── db/queries/               # 生 SQL 完全隔離ディレクトリ (破壊的 DDL 禁止 & PRIMARY KEY 必須を静的検査)
├── entry.node.ts             # Composition Root (Docker / Cloud Run / Fly.io 等)
└── entry.cloudflare.ts       # Composition Root (Cloudflare Workers + Static Assets)
```
