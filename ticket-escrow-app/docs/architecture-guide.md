# `ticket-escrow-app` 技術解説＆読み解きガイド

> **このドキュメントの目的**
> このリポジトリを初めて開いた人が、**「何を目指しているアプリなのか」「どの技術をなぜ使っているのか」「どの順番でどこを見れば理解できるのか」** を迷わずつかめるようにまとめた技術解説書です。
>
> * 日常の変更レビュー手順（コードレビュー代替のチェックリスト）は [`human-review-guide.md`](./human-review-guide.md) を参照してください。

---

## 1. このアプリは何をしようとしているのか？

このアプリは、**「AI エージェント協働を前提とした、現実的な Web アプリ開発における言語選定と多層検証のテンプレート」** を実証するためのサンプルアプリケーションです。

題材として、**イベント向け「座席予約・公式リセール（定価上限）・エスクロー複式精算プラットフォーム」** を実装しています。

### 解決しようとしている 3 つの現実的な課題

実務で形式手法（数学的証明）や AI コーディングを取り入れようとすると、次の 3 つの壁にぶつかります。

1. **フル形式言語・フル Rust UI の生産性の壁**
   画面や周辺 SDK（地図・認証・決済・デザインシステム等）まで Rust や定理証明器で書くと、開発速度とエコシステムの面で継続開発がつらくなります。
2. **仕様と実装の二重管理（Extraction GAP / Drift）の壁**
   「形式仕様は Lean や TLA+ で書き、実コードは TypeScript で手書き移植する」構成は、仕様変更のたびに仕様と実装が乖離して形骸化します。
3. **形式証明だけではアプリの 8 割の壊れ方を防げない＆AI が検証を抜け道回避する壁**
   「React で `useEffect` が暴走する」「生 SQL があちこちに散らばる」「UI にカラーコードが直書きされる」「AI がテストを通すために `assume()` や `@ts-ignore` で検証を黙らせる」といった事故は、数学的証明だけでは防げません。

### このアプリが出した答え（基本方針）

* **「壊れたら致命的な 1 割の核」だけ純粋 Rust で書き、Verus で無界証明し、そのまま WASM 化して TypeScript（フロント＋API）から直接呼ぶ**（変換・二重実装ゼロ）。
* **「残りの 9 割の殻」は TypeScript（React + Hono）で生産性を最大化し、アーキテクチャテスト・カスタム Lint・チート検出・PBT・E2E の 6 層機械ゲートで固める**。
* **人間は実装コードの 1 行ずつのレビューを手放し、「仕様・自動生成図表・境界の前提・ガードレール差分・UX」の 5 点だけの検証に集中する**。

---

## 2. 全体アーキテクチャと「ゼロ GAP」の仕組み

このプロジェクト最大の技術的特徴は、**`crates/verified-core` の同一の Rust ソースコードが、一切の手書き移植やコード変換を挟まずに 3 つの場所でそのまま使われる**点です。

```mermaid
flowchart TB
    subgraph CORE["Rust Verified Core (単一の真実源)"]
        VC["crates/verified-core<br/>状態機械 / 定価上限計算 / エスクロー複式台帳"]
        WB["crates/wasm-bridge<br/>薄い FFI 境界 (ロジック禁止)"]
        VC --> WB
    end

    subgraph PROOFS["L6: 形式検証 (設計と核の数学的保証)"]
        VERUS["Verus (Z3 SMT)<br/>同一 Rust コードを無界証明<br/>74 verified, 0 errors"]
        TLA["TLA+ / TLC<br/>specs/TicketEscrow.tla<br/>並行・タイムアウト・冪等性"]
    end

    subgraph WASM["ビルド成果物 (packages/core-wasm/pkg)"]
        PKG["core_wasm_bg.wasm (13.2 kB gzip)<br/>+ core_wasm.d.ts"]
    end

    subgraph TS["TypeScript アプリ殻 (生産性・UI・I/O)"]
        SHARED["packages/shared<br/>Zod スキーマ + 53bit 安全ラッパー"]
        API["packages/api (Hono)<br/>HTTP / 冪等キー / リポジトリ / SQL 隔離"]
        UI["packages/ui (React + Vite)<br/>座席マップ / 即時プレビュー / 監査パネル"]
        SHARED --> API
        SHARED --> UI
    end

    subgraph GATES["L1-L5 決定論的ガード & 人間レビュー用成果物"]
        G1["L1-L3: xtask guard / slop-guard / tests/arch / statechart --check"]
        G2["L4-L5: Golden 単体 / WASM 境界 / API 結合 / fast-check PBT / Playwright E2E"]
        ART["artifacts/<br/>state-chart.md / verus-report.txt / tla-report.txt / e2e/report.md"]
    end

    VC -. "直接検証 (変換ゼロ)" .-> VERUS
    WB -- "wasm-pack --target web" --> PKG
    PKG -- "Node initSync()" --> API
    PKG -- "Browser init()" --> UI
    UI -- "HTTP JSON (/api/*)" --> API
    VC --> G1
    TS --> G1
    G1 --> ART
    G2 --> ART
    VERUS --> ART
    TLA --> ART
```

### ディレクトリごとの役割一覧

| パス | 言語 | 役割 | 何を置かないか（禁止事項） |
| --- | --- | --- | --- |
| `crates/verified-core/` | Rust (Verus) | 状態遷移・定価上限・手数料計算・エスクロー複式台帳 | HTTP / DB / WASM / `f64` / `panic` / `assume()` |
| `crates/wasm-bridge/` | Rust | `verified-core` を `wasm-bindgen` で TS へ公開する薄い層 | ドメイン分岐・手数料計算・180 行超の肥大化 |
| `crates/xtask/` | Rust | Rust 側チート禁止ガード・依存検査・`state-chart.md` 自動生成 | アプリ本体のランタイムコード |
| `packages/shared/` | TypeScript | Zod 契約スキーマ・`VerifiedCoreClient`（53bit 境界ガード） | React / Hono / DOM / `node:*` |
| `packages/api/` | TypeScript | Hono HTTP ルート・冪等キー管理・リポジトリ・SQL 隔離 (`db/queries/`) | 手数料計算の再実装・React / DOM・`db/queries/` 外への生 SQL |
| `packages/ui/` | TypeScript | React + Vite 画面（座席マップ・WASM プレビュー・監査パネル） | `useEffect`・生タイマー・コメント・HEX カラー直書き・計算再実装 |
| `specs/` | TLA+ / JSON | 並行・冪等性モデル (`TicketEscrow.tla`) と UI 共通語彙 (`feature-map.json`) | — |
| `tests/` | TypeScript | L1 アーキテスト・L4a WASM 境界/API 結合・L4b `fast-check` PBT | `.skip` / `.only` |
| `tools/` | Node.js | `slop-guard` ESLint プラグイン・TS チート検査・Verus/TLA/E2E ランナー | — |
| `artifacts/` | Markdown / Text / PNG | **人間レビュー用の自動生成レポート・状態図・E2E スクショ** | 手動編集（CI の `--check` で上書き・検知される） |

---

## 3. 「なぜそうしているのか？」—— 7 つの設計判断（Why）

初めて見た人が疑問に思いやすい構造・制約について、**「なぜわざわざそうしているのか」** の理由を整理します。

### Why 1：なぜフル Rust でもフル TypeScript でもなく「TS 殻 × Rust/WASM 核」なのか？
* **フル Rust（Leptos 等）を避けた理由**：リッチな UI・デザインシステム・外部 JS ライブラリ（地図・チャート・決済 SDK 等）を扱う現実の Web 開発では、UI 層の生産性とエコシステムで TypeScript + React が圧倒的に有利だからです。
* **フル TypeScript を避けた理由**：TS の型システムは優秀ですが、「任意の座席数・任意の金額・任意の操作列で複式保存則とオーバーフロー不在が 100% 成り立つ」無界証明はできません。
* **ハイブリッドの利点**：`wasm-pack --target web` でビルドした **たった 1 つの `.wasm`（13.2 kB gzip）** を、Node (`packages/api`) では `initSync(bytes)`、ブラウザ (`packages/ui`) では `init()` でロードすることで、**「フロントの即時プレビュー」「バックエンドの本番判定」「Verus の数学的証明」の 3 つが 100% 同一コード**になります。

### Why 2：なぜ `verified-core` と `wasm-bridge` を別クレートに分けているのか？
* `verified-core` に `wasm-bindgen` を直接入れると、Verus 検証や将来のネイティブバックエンド再利用の邪魔になり、FFI 用の雑多なコードが証明対象に混ざります。
* クレートを分離したうえで、`xtask guard` により **「`verified-core` は I/O・WASM 非依存」「`wasm-bridge` はドメイン分岐・定数参照禁止かつ 180 行以下」** を機械強制しています。

### Why 3：なぜ `MAX_LEDGER_TOTAL` が 1,000 兆円（`< 2^53 - 1`）に設定されているのか？
* Rust は 64bit 整数（`u64`：最大約 $1.84 \times 10^{19}$）ですが、JavaScript / JSON の `number` は IEEE 754 倍精度浮動小数点のため、正確に表現できる整数は **`Number.MAX_SAFE_INTEGER`（$2^{53}-1 \approx 9.007 \times 10^{15}$）まで**です。
* これを超えると **TS ⇔ WASM の JSON 往復で 1 円の丸め誤差（静かな金額破壊）** が起きます。
* そのため、次の二重防御を張っています：
  1. **Verus 側 (`escrow_ledger.rs`)**：台帳累計の上限を `MAX_LEDGER_TOTAL = 1_000_000_000_000_000` ($10^{15} < 2^{53}-1$) として不変条件 `inv()` に組み込み、u64 オーバーフローと JS 精度落ちの両方を数学的に禁止。
  2. **TS 境界側 (`wasmClient.ts` & `tests/bridge/wasmBridge.test.ts`)**：`toSafeBigInt()` で負数・小数・`!Number.isSafeInteger` を入口で即座に `RangeError` で拒否し、境界テストで `u64::MAX` や `MAX_SAFE_JS_INT` 付近の挙動を固定。

### Why 4：なぜ形式証明（Verus / TLA+）だけでなく「6 層」も組み合わせるのか？
各層は **防げるバグの種類が完全に別（直交）** だからです。

| 層 | ツール | これが「無い」とすり抜けるバグの例 |
| --- | --- | --- |
| **L1 静的構造・チート禁止** | `xtask guard`, `guard:ts`, `slop-guard`, `tests/arch/*` | AI が `assume()` や `@ts-ignore` で検証を黙らせる／API に手数料をコピペ再実装する／生 SQL がハンドラに散らばる／UI に `#ff0000` を直書きする |
| **L2 型・スキーマ契約** | `tsc -b`, Clippy, Zod | API の JSON フィールド名ズレ／`unwrap()` による本番パニック／`f64` 浮動小数点による 1 円誤差 |
| **L3 ドキュメント同期** | `xtask statechart --check`, `feature-map.json` | 状態遷移を変更したのに仕様図や E2E セレクタが古いまま放置される |
| **L4a 単体・境界・結合** | `cargo test` (Golden), `tests/bridge`, `tests/integration` | **仕様そのものの勘違い**（10% を 15% と仕様に誤記）／TS ⇔ WASM の数値変換ミス／HTTP ステータスや冪等キーの不備 |
| **L4b Stateful PBT** | `fast-check` (`tests/pbt/`) | `verified-core` と外側の `InMemoryEventRepository`（冪等キー集合）を組み合わせた長いランダム操作列での不整合 |
| **L5 ランタイム E2E** | Playwright (`tools/run-e2e.mjs`) | ブラウザ上の WASM ロード失敗・CORS/Proxy ミス・ボタン押下時の画面更新バグ・レイアウト崩れ |
| **L6 形式手法** | **Verus** + **TLA+ / TLC** | テストケースでは踏めない極端な金額・任意の座席数での会計破綻／仮押さえ期限切れと決済確定の並行レースコンディション |

### Why 5：なぜ React UI で `useEffect`・生タイマー・コメント・HEX カラー直書きを禁止しているのか？
* **`no-use-effect` / `no-raw-timers` (`slop-guard`)**：AI が React を書くと、`useEffect` の依存配列ミスによる無限ループ・二重 fetch・競合状態を高確率で埋め込みます。初回ロードと WASM 初期化を `packages/ui/src/main.tsx`（マウント前の `bootstrap()`）に隔離し、以降はユーザーイベント起点だけで状態遷移させることで、UI 層の非同期バグを構造的に消しています。
* **`no-comments` (`slop-guard`)**：UI コード内の自然言語コメントは実装変更時にすぐ嘘（陳腐化）になるため禁止し、機能一覧は `specs/feature-map.json` に集約しています。
* **`uiThemeIsolation.test.ts`**：TSX へのカラーコード直書きやインライン `style={{}}` を禁止し、`themeTokens.css` の CSS 変数経由を強制することで、後からスキン変更・ダーク/ライト切替を壊さずに行えます。

### Why 6：なぜ `artifacts/state-chart.md` をコードから自動生成して `--check` するのか？
* 「人間のコードレビューを無くす」ためには、人間が **コードの代わりに信頼して読める図表** が必要です。
* `crates/xtask/src/main.rs` は `verified_core::authorize_ticket_action` を全 `(SeatStatus, TicketActorRole, TicketAction)` の組み合わせで実際に実行して Mermaid 状態遷移図と権限表を生成します。
* CI で `statechart --check` を走らせることで、**「`artifacts/state-chart.md` に書かれていることが、現在動いているコードの振る舞いと 100% 一致している」** ことを機械保証しています。

### Why 7：なぜ検証コマンドを Fast / PR / Deep の 3 段階ゲートに分けているのか？
* Verus（Z3）や Playwright E2E をファイル保存のたびに回すと 1 分以上かかり、開発者も AI もループが詰まってガードを外したくなります。
* そこで **Gate 1: `verify:fast`（約 5〜15 秒：L1〜L4a）** で日常の修正を高速に回し、タスク完了・PR 時に **Gate 2: `verify:pr`（+ Verus + PBT + UI ビルド + E2E）**、仕様変更・Nightly で **Gate 3: `verify:deep`（+ TLA+）** を回す設計にしています。

---

## 4. ドメインロジックと数学的に証明されている性質

### 4.1 チケットのライフサイクル（状態遷移）

各座席は必ず以下の 6 状態のいずれかにあり、**`CheckedIn`（入場済）と `Refunded`（返金済）は終端状態（二度と変更不可）** です。

```text
Available (空席)
  │  [Buyer: Hold]
  ▼
Held (仮押さえ中) ── [Holder: ReleaseHold / System: ExpireHold] ──▶ Available
  │  [Holder: ConfirmPurchase] (原価をエスクロー口座へ計上)
  ▼
Issued (発券済・エスクロー留保中)
  ├── [Holder: ListForResale (定価以下)] ──▶ ListedForResale (公式リセール出品中)
  │                                            ├── [Holder: CancelResale] ──▶ Issued
  │                                            └── [Buyer(≠Holder): BuyResale] ──▶ Issued (名義移転)
  ├── [Organizer: CheckIn] ──▶ CheckedIn (終端：エスクロー→主催者90%＋手数料10%)
  └── [Organizer: Refund]  ──▶ Refunded  (終端：エスクロー→返金＋事務手数料上限500円クランプ)
```

*(正確な全遷移表は自動生成された [`artifacts/state-chart.md`](../artifacts/state-chart.md) を参照)*

### 4.2 エスクロー複式会計の仕組み（具体例）

S-1 席（定価 12,000 円）を Alice が購入 → 10,000 円で公式リセール出品 → Bob が購入 → 主催者が会場チェックインしたときの帳簿の動きです。

| ステップ | 操作 | 支払累計 (`total_buyer_paid`) | エスクロー留保 (`escrow_held`) | 主催者未払 (`organizer_payable`) | 手数料累計 (`platform_fee`) | 売主払出 (`seller_payout`) | 返金累計 (`refunded`) | 左辺合計 == 右辺？ |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| 0 | 初期状態 | 0 | 0 | 0 | 0 | 0 | 0 | 0 == 0 ✓ |
| 1 | Alice 一次購入 (12,000) | 12,000 | **12,000** | 0 | 0 | 0 | 0 | 12,000 == 12,000 ✓ |
| 2 | Alice 10,000 円で出品 | 12,000 | **12,000** | 0 | 0 | 0 | 0 | 12,000 == 12,000 ✓ |
| 3 | Bob リセール購入 (10,000) | 22,000 | **12,000** | 0 | **500** (5%) | **9,500** | 0 | 22,000 == 22,000 ✓ |
| 4 | 主催者チェックイン | 22,000 | **0** | **10,800** (90%) | **1,700** (+1,200) | 9,500 | 0 | 22,000 == 22,000 ✓ |

* リセールが何度成立しても、一次購入の原価 12,000 円はイベント入場まで **エスクロー口座に留保され続ける** ため、主催者への精算原資が絶対に消えません。
* もし 300 円の安価なチケットを返金しても、返金手数料は `min(paid_amount, 500) = 300` にクランプされるため、**マイナス（アンダーフロー）が絶対に起きません**。

### 4.3 Verus が無界証明している 4 大不変条件（`EscrowLedger::inv()`）

任意の座席数（最大 10,000 席）、任意の定価（1〜1,000 万円）、任意の操作回数において、以下の 4 つが **例外なく常に真** であることを Z3 SMT ソルバで証明しています（**74 verified, 0 errors**）：

1. **座席在庫保存則**：6 状態の座席数合計 == 登録座席総数（オーバーブッキング・座席消失ゼロ）
2. **複式会計保存則**：`escrow_held + organizer_payable + platform_fee_total + seller_payout_total + refunded_total == total_buyer_paid`
3. **エスクロー厳密一致**：`escrow_held == sum(status ∈ {Issued, ListedForResale} の座席の paid_amount)`（帰納補題 `lemma_sum_escrow_update` により任意の配列長で証明）
4. **JS 53bit 安全整数＆状態整合性**：`total_buyer_paid <= MAX_LEDGER_TOTAL <= 2^53 - 1`、かつ `ListedForResale` の価格は常に `0 < listed_price <= face_price`（ダフ屋価格の混入ゼロ）

### 4.4 TLA+ / TLC が補完している並行・時系列保証（`specs/TicketEscrow.tla`）

Verus は「1 回の操作が台帳不変条件を保つこと」を証明しますが、「複数ユーザーが同時に操作したり、タイムアウトと決済がレースしたり、ネットワーク再送で同じ決済確定が 2 回届いたときどうなるか」は **TLA+ / TLC** で全状態探索しています（**25 distinct states, 0 errors**）：
* **Safety**：`AccountingConservation`（金額保存）、`EscrowMatchesSeat`（エスクロー一致）、`NoDoubleSettlement`（入場精算と返金の二重発生ゼロ）、冪等キーによる重複決済防止
* **Liveness**：`HoldEventuallyResolves`（仮押さえ `Held` は `ExpireHold` の弱公平性のもとで、永遠にロックされず必ず解決される）

---

## 5. このリポジトリの「見方・歩き方」ガイド（15 分ルート）

このリポジトリは **従来のアプリのように `src/` を上から全部読む必要はありません**（むしろ実装コードや証明の中身から読むと木を見て森を見失います）。次の順番で見ると、意図と全体像が最短で頭に入ります。

### Step 1：まず「結果（自動生成アーティファクト）」から見る（3 分）
コードを読む前に、機械が吐き出した 4 つの証拠を開きます。
1. [`artifacts/state-chart.md`](../artifacts/state-chart.md) — このアプリのルール・状態遷移・上限値が 1 ページで分かります。
2. [`artifacts/verus-report.txt`](../artifacts/verus-report.txt) — `74 verified, 0 errors` の証明ログ。
3. [`artifacts/tla-report.txt`](../artifacts/tla-report.txt) — TLA+ の全状態探索結果。
4. [`artifacts/e2e/report.md`](../artifacts/e2e/report.md) — ブラウザ E2E で実際に通した業務シナリオ一覧。

### Step 2：「核の仕様（契約ヘッダ）」と Golden Example だけ読む（4 分）
* [`crates/verified-core/src/ticket_state.rs`](../crates/verified-core/src/ticket_state.rs) の `next_ticket_state_spec` と末尾の 4 つの `lemma_*` のシグネチャ
* [`crates/verified-core/src/pricing.rs`](../crates/verified-core/src/pricing.rs) の定数と `ensures` 節
* [`crates/verified-core/src/escrow_ledger.rs`](../crates/verified-core/src/escrow_ledger.rs) の `EscrowLedger::inv(&self)`（関数本体の `proof { ... }` は読み飛ばして OK）
* [`crates/verified-core/src/lib.rs`](../crates/verified-core/src/lib.rs) の `golden_primary_resale_and_checkin`（具体的な金額の動きで仕様の勘違いがないか確認）

### Step 3：「境界（Trust Boundary）」を見る（3 分）
形式証明の「外」と「内」がどう繋がっているかを確認します。
* [`crates/wasm-bridge/src/lib.rs`](../crates/wasm-bridge/src/lib.rs) — ロジックが一切なく、ただ `verified-core` へ委譲している薄さを確認
* [`packages/shared/src/wasmClient.ts`](../packages/shared/src/wasmClient.ts) — `toSafeBigInt` と Zod パースによる TS ⇔ WASM 境界防御
* [`packages/api/src/adapters/eventRepository.ts`](../packages/api/src/adapters/eventRepository.ts) — 冪等キー管理と `VerifiedLedgerHandle` の呼び出し方

### Step 4：「ガードレール（番人）」を見る（3 分）
AI や人間のミスをどうやって物理遮断しているかを覗きます。
* [`crates/xtask/src/main.rs`](../crates/xtask/src/main.rs) — `assume()` 禁止・`wasm-bridge` 薄さ検査・`feature-map.json` 検査・`statechart` 生成
* [`tools/check-guards.mjs`](../tools/check-guards.mjs) & [`tools/eslint-plugin-slop-guard/index.mjs`](../tools/eslint-plugin-slop-guard/index.mjs) — TS 側チート禁止と React スロップ禁止
* [`tests/arch/`](../tests/arch/hexagonal.test.ts) — ヘキサゴナル境界・SQL 隔離・UI トークン隔離の 3 本

### Step 5：実際に動かして「わざと壊して」体感する（2 分〜）

```bash
cd ticket-escrow-app

# 1. 全ゲートを実行してみる
npm run verify:fast   # 約 5〜15 秒
npm run verify:deep   # 全 6 層（Verus + PBT + E2E + TLA+）

# 2. アプリを起動してブラウザで触る（2 ターミナル）
npm run dev:api       # http://127.0.0.1:4320
npm run dev:ui        # http://localhost:5178
```

**おすすめの「わざと壊す実験」**（このテンプレートの威力が一番実感できます）：
1. **画面上でダフ屋価格を入力**：S-1（定価 ¥12,000）購入後、リセール欄に `15000` と打つと、API を叩く前からブラウザ上の WASM が `BLOCKED BY VERIFIED CORE: ExceedsFaceValue` を即返し、ボタンを押しても API が `409` で拒否します。
2. **コードに `useEffect` や `#ff0000` や `assume(false)` を 1 行足して `npm run verify:fast`**：どの層がどのメッセージで即座に止めるかを体感できます。
3. **`ticket_state.rs` の遷移を 1 つ変えて `npm run verify:fast`**：`statechart:check` が「実装と図がズレた」と即座に検知して落とします。

---

## 6. 本番プロダクションへ持っていくときの拡張ポイント

本サンプルはローカルで外部サービス不要・ゼロ設定で動くようにしています。実プロダクトへ展開する際は、主に以下の 3 箇所（＝[人間レビューガイド](./human-review-guide.md) の「チェック③ Trust Boundary」）を本番実装へ差し替えます。

1. **永続化と排他制御の差し替え（`packages/api/src/adapters/`）**
   * `InMemoryEventRepository` を **Cloudflare Durable Objects + D1**（イベント ID 単位の単一スレッド直列実行）または **PostgreSQL / SQLite トランザクション（`SELECT ... FOR UPDATE` / 楽観ロック）** 実装へ差し替えます。
   * SQL クエリは必ず `packages/api/src/db/queries/` 配下に隔離し（`sqlIsolation.test.ts` が強制）、冪等キー（`idempotency_keys`）を状態更新と同一トランザクションで記録します。
2. **認証・認可の入口（`packages/api/src/app.ts`）**
   * デモでは画面のアクター切替ボタンから `actorId` / `isOrganizer` を受け取っていますが、本番では検証済みセッション Cookie または JWT クレームのみから導出します。
3. **さらなる検証強化（Gate 3 拡張候補）**
   * 形式証明を掛けない TS 殻のテスト品質を測る **Stryker（ミューテーションテスト）** や、DB 障害・リトライ遅延を仮想環境で叩く **決定論的シミュレーションテスト (DST)** を `verify:deep` に追加すると、さらに盤石になります。
