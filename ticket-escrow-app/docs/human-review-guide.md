# 人間レビューガイド（コードレビューを無くす代わりに人間が検証する 5 項目）

このアプリ（`ticket-escrow-app`）では、**実装コードのバグ・型ミス・依存崩れ・計算誤差・不正状態遷移・AI チート** は 6 層の機械ゲート（`npm run verify:deep`）に完全委譲しています。

その結果、人間は **実装コード（数百〜数千行の diff）を 1 行ずつ読む代わりに、機械では絶対に検証できない以下の 5 項目（高抽象度アーティファクト＋境界の前提）だけを検証** します。

---

## チェック①：仕様（Spec）そのものがビジネス要件と合っているか

機械は「実装が仕様を満たすこと」は証明できますが、**「仕様自体が要件とズレている」「条件が弱すぎて空虚な証明になっている」** ことは見抜けません。

- [ ] **Verus の契約ヘッダだけを読む**（関数本体・`proof` ブロックは読まない）
  - `crates/verified-core/src/ticket_state.rs` の `next_ticket_state_spec` / `resolve_ticket_role_spec`
  - `crates/verified-core/src/pricing.rs` の手数料率（10% / 5% / 返金手数料上限 500 円）と定価上限ルール（`ask_price <= face_price`）
  - `crates/verified-core/src/escrow_ledger.rs` の `EscrowLedger::inv()`（複式保存則・エスクロー一致・53bit 上限）
- [ ] **TLA+ の不変条件と活性条件を読む**
  - `specs/TicketEscrow.tla` の `AccountingConservation` / `EscrowMatchesSeat` / `NoDoubleSettlement` / `HoldEventuallyResolves`
  - 生成結果: `artifacts/tla-report.txt`（0 errors / 探索状態数を確認）
- [ ] **Golden Example（代表業務シナリオ）で仕様の勘違いがないか確認**
  - `crates/verified-core/src/lib.rs` の `golden_*` テストの具体的な金額（例: 10,000 円→9,000 円リセール→手数料 450 円・売主 8,550 円、入場後主催者 9,000 円・手数料合計 1,450 円）が業務感覚と一致しているか

---

## チェック②：自動生成された状態遷移図・機能一覧が意図通りか

コードではなく、**実装から自動生成され鮮度が機械保証された図表** をレビューします。

- [ ] `artifacts/state-chart.md` を開いて確認
  - Mermaid 状態遷移図に「意図しない遷移」や「行き止まり」が生えていないか
  - 権限マトリクスで `Buyer` / `Holder` / `Organizer` / `System` の許可操作に漏れ・過剰がないか
  - 数値上限表（`MAX_TICKET_PRICE`, `MAX_LEDGER_TOTAL < MAX_SAFE_JS_INT`）が現実のビジネス規模に合っているか
- [ ] `specs/feature-map.json` を開いて、画面機能・語彙一覧に不要物や欠落がないか確認

---

## チェック③：検証の外側（Trust Boundary / 仮定）が本当に成立しているか

形式証明は「前提が成り立つ世界」の中だけを保証します。現実の重大事故が最も起きやすいのは **証明済みコアと外界のつなぎ目** です。

- [ ] **排他・直列化の前提**（`packages/api/src/adapters/eventRepository.ts`）
  - 現状は単一プロセス `InMemoryEventRepository` で直列実行。本番で Cloudflare Durable Objects や PostgreSQL / D1 へ差し替える際、イベント単位の直列化（DO 単一スレッド / `SELECT ... FOR UPDATE` / 楽観ロック）が確実に張られているか？
- [ ] **冪等キーの永続化とスコープ**（`eventRepository.ts` / `db/queries/eventQueries.ts`）
  - 決済確定・リセール購入の `idempotencyKey` が本番 DB トランザクションと同一トランザクションで保存される設計か？
- [ ] **認証・認可の入口**（`packages/api/src/app.ts`）
  - デモではリクエストボディの `actorId` / `isOrganizer` を受け取っているが、本番ではセッション Cookie / JWT 検証済みクレームのみから導出する設計に差し替えること。
- [ ] **TS ⇔ WASM の数値境界**（`packages/shared/src/wasmClient.ts` & `tests/bridge/wasmBridge.test.ts`）
  - 負数・浮動小数点・`Number.MAX_SAFE_INTEGER` 超過が `RangeError` または Verus エラーで安全に止まるか。

---

## チェック④：検証ゲート自体が緩められていないか（メタレビュー）

AI はテストを通すためにガードレール側を弱める誘惑があります。以下のパスに差分がある PR だけは **必ず人間が目視レビュー** します。

- [ ] `crates/xtask/**`（チート禁止・`wasm-bridge` 薄さチェック・`statechart` 生成）
- [ ] `tools/**`, `eslint.config.mjs`, `.oxlintrc.json`（`slop-guard`, `guard:ts`, Verus/TLA/E2E ランナー）
- [ ] `tests/arch/**`（依存境界・SQL 隔離・UI トークン隔離）
- [ ] `package.json` の `verify:*` スクリプト
- [ ] `crates/verified-core` の `requires` / `ensures` / `inv()` における条件の削除・緩和

---

## チェック⑤：実際のユーザー体験・視覚・運用性（人間にしか分からない価値）

- [ ] `artifacts/e2e/report.md` とスクリーンショット（`artifacts/e2e/screenshots/*.png`）を目視
  - レイアウト崩れ・文字切れ・色コントラスト・導線の分かりやすさ
  - 違法操作（ダフ屋価格入力や権限エラー）時のフィードバック文言がユーザーに理解しやすいか
- [ ] 非機能面（WASM バンドルサイズ、API 応答時間、DB クエリ計画）が許容範囲か確認

---

## ガーデニングルール

①〜⑤ の確認や実運用で見つかった「本来機械で防げたミス」は、人手レビューのチェック項目を増やすのではなく、**`crates/xtask`・`tests/arch/`・`tools/check-guards.mjs`・`tests/` へ新しい決定論的チェックとして昇格**させてください。
