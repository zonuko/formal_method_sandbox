use domain_core::{
    build_payout_csv, verify_payout_csv_total, AccountLedger, PayoutExportRow, PayoutStatus,
    BANK_TRANSFER_FEE_YEN, MIN_PAYOUT_YEN, RETURN_FEE_YEN,
};
use gloo_net::http::Request;
use leptos::prelude::*;
use protocol::{
    ClosePeriodRequest, CreatorProfile, CreatorSummaryResponse, ExportPayoutRequest,
    MutationResponse, PayoutHistoryRow, PayoutOutcome, PayoutResultRequest, RecordSaleRequest,
    SaleRecord,
};
use wasm_bindgen_futures::spawn_local;

#[derive(Clone, PartialEq, Eq)]
struct LocalCreatorState {
    profile: CreatorProfile,
    ledger: AccountLedger,
    sales: Vec<SaleRecord>,
    payouts: Vec<PayoutHistoryRow>,
    next_sale_id: i64,
}

fn initial_local_creators() -> Vec<LocalCreatorState> {
    vec![
        LocalCreatorState {
            profile: CreatorProfile {
                id: "circle-alice".into(),
                display_name: "アリス書房（技術同人）".into(),
                bank_code: "0001".into(),
                branch_code: "101".into(),
                account_number: "1234567".into(),
                account_holder: "アリスショボウ".into(),
            },
            ledger: AccountLedger::new(),
            sales: vec![],
            payouts: vec![],
            next_sale_id: 1,
        },
        LocalCreatorState {
            profile: CreatorProfile {
                id: "circle-bob".into(),
                display_name: "ボブ製作所（数学マンガ）".into(),
                bank_code: "0005".into(),
                branch_code: "202".into(),
                account_number: "7654321".into(),
                account_holder: "ボブセイサクショ".into(),
            },
            ledger: AccountLedger::new(),
            sales: vec![],
            payouts: vec![],
            next_sale_id: 1,
        },
    ]
}

fn format_yen(v: u64) -> String {
    format!("¥{v}")
}

#[component]
fn App() -> impl IntoView {
    // モード切替: true = ローカル WASM デモ (Workers 未起動でも domain-core で完全動作)
    //             false = Cloudflare Workers API (/api/*) 接続モード
    let (local_mode, set_local_mode) = signal(true);
    let (creators, set_creators) = signal(initial_local_creators());
    let (selected_id, set_selected_id) = signal("circle-alice".to_string());
    let (api_summary, set_api_summary) = signal(Option::<CreatorSummaryResponse>::None);

    // フォーム入力状態
    let (sale_period, set_sale_period) = signal("202611".to_string());
    let (book_title, set_book_title) = signal("Lean 4 と形式証明入門 Vol.1".to_string());
    let (sale_gross, set_sale_gross) = signal("2000".to_string());
    let (close_period_input, set_close_period_input) = signal("202611".to_string());
    let (return_reason, set_return_reason) = signal("口座名義相違".to_string());

    let (status_msg, set_status_msg) = signal(
        "ローカル WASM デモモードで稼働中（Verus / Kani 検証済み domain-core をブラウザ内で直接実行）".to_string(),
    );
    let (csv_preview, set_csv_preview) = signal(Option::<(String, bool)>::None);

    // 選択中クリエイターの現在ビュー（ローカル or API から統合）
    let current_summary = Memo::new(move |_| -> Option<CreatorSummaryResponse> {
        if local_mode.get() {
            let id = selected_id.get();
            creators
                .get()
                .into_iter()
                .find(|c| c.profile.id == id)
                .map(|c| CreatorSummaryResponse {
                    invariant_ok: c.ledger.audit_invariant(),
                    profile: c.profile,
                    ledger: c.ledger,
                    sales: c.sales,
                    payouts: c.payouts,
                })
        } else {
            api_summary.get()
        }
    });

    // API モード時の再読込ヘルパー
    let refresh_api = move |cid: String| {
        spawn_local(async move {
            let url = format!("/api/creators/{cid}/summary");
            match Request::get(&url).send().await {
                Ok(resp) if resp.ok() => match resp.json::<CreatorSummaryResponse>().await {
                    Ok(summary) => set_api_summary.set(Some(summary)),
                    Err(e) => set_status_msg.set(format!("JSON 解析エラー: {e}")),
                },
                Ok(resp) => set_status_msg.set(format!("API エラー: HTTP {}", resp.status())),
                Err(e) => set_status_msg.set(format!("通信エラー: {e}")),
            }
        });
    };

    // 1. 売上計上
    let on_record_sale = move |_| {
        let cid = selected_id.get();
        let period: u32 = sale_period.get().parse().unwrap_or(0);
        let gross: u64 = sale_gross.get().parse().unwrap_or(0);
        let title = book_title.get();

        if local_mode.get() {
            set_creators.update(|list| {
                if let Some(c) = list.iter_mut().find(|c| c.profile.id == cid) {
                    match c.ledger.record_sale(period, gross) {
                        Ok(bd) => {
                            let sid = c.next_sale_id;
                            c.next_sale_id += 1;
                            c.sales.insert(
                                0,
                                SaleRecord {
                                    id: sid,
                                    creator_id: cid.clone(),
                                    period,
                                    book_title: title,
                                    gross_yen: bd.gross_yen,
                                    platform_fee_yen: bd.platform_fee_yen,
                                    creator_net_yen: bd.creator_net_yen,
                                },
                            );
                            set_status_msg.set(format!(
                                "売上計上完了: 総額 ¥{}（手数料 ¥{} / 取り分 ¥{}）",
                                bd.gross_yen, bd.platform_fee_yen, bd.creator_net_yen
                            ));
                        }
                        Err(e) => set_status_msg.set(format!("ドメイン制約により拒否: {e:?}")),
                    }
                }
            });
        } else {
            let req_body = RecordSaleRequest {
                idempotency_key: format!("sale-{cid}-{period}-{gross}-{}", title.len()),
                period,
                book_title: title,
                gross_yen: gross,
            };
            spawn_local(async move {
                let url = format!("/api/creators/{cid}/sales");
                match Request::post(&url).json(&req_body) {
                    Ok(req) => match req.send().await {
                        Ok(resp) => {
                            let text = resp.text().await.unwrap_or_default();
                            if resp.ok() {
                                if let Ok(mr) = serde_json::from_str::<MutationResponse>(&text) {
                                    set_status_msg.set(mr.message);
                                }
                                refresh_api(cid);
                            } else {
                                set_status_msg.set(format!("拒否 ({}): {text}", resp.status()));
                            }
                        }
                        Err(e) => set_status_msg.set(format!("通信エラー: {e}")),
                    },
                    Err(e) => set_status_msg.set(format!("シリアライズエラー: {e}")),
                }
            });
        }
    };

    // 2. 月次締め
    let on_close_period = move |_| {
        let cid = selected_id.get();
        let period: u32 = close_period_input.get().parse().unwrap_or(0);

        if local_mode.get() {
            set_creators.update(|list| {
                if let Some(c) = list.iter_mut().find(|c| c.profile.id == cid) {
                    match c.ledger.close_period(period) {
                        Ok(closed) => {
                            set_status_msg.set(format!(
                                "期間 {period} を締め確定しました（未払残高へ +¥{} 移管）",
                                closed.creator_net_yen
                            ));
                        }
                        Err(e) => set_status_msg.set(format!("締め不可: {e:?}")),
                    }
                }
            });
        } else {
            let req_body = ClosePeriodRequest { period };
            spawn_local(async move {
                let url = format!("/api/creators/{cid}/close");
                if let Ok(req) = Request::post(&url).json(&req_body) {
                    if let Ok(resp) = req.send().await {
                        let text = resp.text().await.unwrap_or_default();
                        set_status_msg.set(text);
                        refresh_api(cid);
                    }
                }
            });
        }
    };

    // 3. 支払バッチ出力
    let on_export_payout = move |_| {
        let cid = selected_id.get();
        if local_mode.get() {
            set_creators.update(|list| {
                if let Some(c) = list.iter_mut().find(|c| c.profile.id == cid) {
                    match c.ledger.export_payout() {
                        Ok(batch) => {
                            c.payouts.insert(
                                0,
                                PayoutHistoryRow {
                                    batch_id: batch.batch_id,
                                    creator_id: cid.clone(),
                                    gross_payout_yen: batch.gross_payout_yen,
                                    bank_fee_yen: batch.bank_fee_yen,
                                    transfer_amount_yen: batch.transfer_amount_yen,
                                    return_fee_yen: 0,
                                    refunded_yen: 0,
                                    status: batch.status,
                                    note: "振込データ出力済み".into(),
                                },
                            );
                            set_status_msg.set(format!(
                                "支払バッチ #{} を出力しました（振込額 ¥{} / 振込手数料 ¥{}）",
                                batch.batch_id, batch.transfer_amount_yen, batch.bank_fee_yen
                            ));
                        }
                        Err(e) => set_status_msg.set(format!("支払出力不可: {e:?}")),
                    }
                }
            });
        } else {
            let req_body = ExportPayoutRequest {
                idempotency_key: format!("export-{cid}-{}", close_period_input.get()),
            };
            spawn_local(async move {
                let url = format!("/api/creators/{cid}/payouts/export");
                if let Ok(req) = Request::post(&url).json(&req_body) {
                    if let Ok(resp) = req.send().await {
                        let text = resp.text().await.unwrap_or_default();
                        set_status_msg.set(text);
                        refresh_api(cid);
                    }
                }
            });
        }
    };

    // 4. 支払結果取込（振込完了 or 組戻）
    let handle_outcome = move |outcome: PayoutOutcome| {
        let cid = selected_id.get();
        let reason = return_reason.get();
        let Some(summary) = current_summary.get() else {
            return;
        };
        let Some(active) = summary.ledger.active_payout else {
            set_status_msg.set("処理待ち（Exported）の支払バッチがありません".into());
            return;
        };
        let batch_id = active.batch_id;

        if local_mode.get() {
            set_creators.update(|list| {
                if let Some(c) = list.iter_mut().find(|c| c.profile.id == cid) {
                    let res = match outcome {
                        PayoutOutcome::Settled => c.ledger.settle_payout(batch_id),
                        PayoutOutcome::Returned => c.ledger.return_payout(batch_id),
                    };
                    match res {
                        Ok(batch) => {
                            if let Some(row) = c.payouts.iter_mut().find(|r| r.batch_id == batch_id)
                            {
                                row.status = batch.status;
                                row.return_fee_yen = batch.return_fee_yen;
                                row.refunded_yen = batch.refunded_yen;
                                row.note = match outcome {
                                    PayoutOutcome::Settled => "振込完了".into(),
                                    PayoutOutcome::Returned => format!("組戻: {reason}"),
                                };
                            }
                            let msg = match outcome {
                                PayoutOutcome::Settled => format!(
                                    "バッチ #{batch_id} 振込完了（支払済 +¥{}）",
                                    batch.transfer_amount_yen
                                ),
                                PayoutOutcome::Returned => format!(
                                    "バッチ #{batch_id} 組戻処理完了（組戻手数料 ¥{} / 未払残高へ +¥{} 返戻）",
                                    batch.return_fee_yen, batch.refunded_yen
                                ),
                            };
                            set_status_msg.set(msg);
                        }
                        Err(e) => set_status_msg.set(format!("結果取込エラー: {e:?}")),
                    }
                }
            });
        } else {
            let req_body = PayoutResultRequest {
                batch_id,
                outcome,
                reason: Some(reason),
            };
            spawn_local(async move {
                let url = format!("/api/creators/{cid}/payouts/result");
                if let Ok(req) = Request::post(&url).json(&req_body) {
                    if let Ok(resp) = req.send().await {
                        let text = resp.text().await.unwrap_or_default();
                        set_status_msg.set(text);
                        refresh_api(cid);
                    }
                }
            });
        }
    };

    // 5. 全クリエイターの振込 CSV 生成＆証明書検算
    let on_preview_csv = move |_| {
        if local_mode.get() {
            let mut rows = Vec::new();
            for c in creators.get() {
                if let Some(batch) = c.ledger.active_payout {
                    if batch.status == PayoutStatus::Exported {
                        rows.push(PayoutExportRow {
                            batch_id: batch.batch_id,
                            creator_id: c.profile.id,
                            bank_code: c.profile.bank_code,
                            branch_code: c.profile.branch_code,
                            account_number: c.profile.account_number,
                            account_holder: c.profile.account_holder,
                            transfer_amount_yen: batch.transfer_amount_yen,
                        });
                    }
                }
            }
            let expected: u64 = rows.iter().map(|r| r.transfer_amount_yen).sum();
            let csv = build_payout_csv(&rows);
            let verified = verify_payout_csv_total(&csv, expected);
            set_csv_preview.set(Some((csv, verified)));
        } else {
            spawn_local(async move {
                if let Ok(resp) = Request::get("/api/payouts/export.csv").send().await {
                    if let Ok(csv) = resp.text().await {
                        set_csv_preview.set(Some((csv, resp.ok())));
                    }
                }
            });
        }
    };

    view! {
        <header class="topbar">
            <div>
                <h1>"同人電子書籍 クリエイター売上管理・支払／組戻基盤"</h1>
                <div class="subtitle">"Full Rust (Leptos WASM + Cloudflare Workers / D1 / Durable Objects) + Verus / Kani / TLA+"</div>
            </div>
            <div class="form-row" style="margin-bottom:0;">
                <select
                    on:change=move |ev| {
                        let val = event_target_value(&ev);
                        set_selected_id.set(val.clone());
                        if !local_mode.get() {
                            refresh_api(val);
                        }
                    }
                >
                    <option value="circle-alice">"アリス書房（circle-alice）"</option>
                    <option value="circle-bob">"ボブ製作所（circle-bob）"</option>
                </select>
                <button
                    class="secondary"
                    on:click=move |_| {
                        let next = !local_mode.get();
                        set_local_mode.set(next);
                        if next {
                            set_status_msg.set("ローカル WASM デモモードに切替（ブラウザ内完結）".into());
                        } else {
                            set_status_msg.set("Cloudflare Workers API モードに切替（/api/* 接続）".into());
                            refresh_api(selected_id.get());
                        }
                    }
                >
                    {move || if local_mode.get() { "現在: ローカル WASM デモ（APIへ切替）" } else { "現在: Cloudflare API（デモへ切替）" }}
                </button>
            </div>
        </header>

        <main class="container">
            <div class="message-bar">{move || status_msg.get()}</div>

            {move || match current_summary.get() {
                None => view! { <div class="card">"データを読み込み中です..."</div> }.into_any(),
                Some(summary) => {
                    let l = summary.ledger;
                    let rhs_sum = l.payable_balance_yen
                        + l.in_transit_balance_yen
                        + l.paid_out_total_yen
                        + l.bank_fee_total_yen
                        + l.return_fee_total_yen;
                    let audit_cls = if summary.invariant_ok {
                        "audit-banner audit-ok"
                    } else {
                        "audit-banner audit-ng"
                    };
                    view! {
                        <div class=audit_cls>
                            <strong>
                                {if summary.invariant_ok {
                                    "✓ 会計恒等式 (Verus / Kani 証明済み不変条件) 成立中"
                                } else {
                                    "✗ 会計恒等式違反を検出！"
                                }}
                            </strong>
                            <div>
                                {format!(
                                    "確定クリエイター取り分 {} == 未払 {} + 処理中 {} + 支払済 {} + 振込手数料 {} + 組戻手数料 {} (右辺計 {})",
                                    format_yen(l.total_confirmed_net_yen),
                                    format_yen(l.payable_balance_yen),
                                    format_yen(l.in_transit_balance_yen),
                                    format_yen(l.paid_out_total_yen),
                                    format_yen(l.bank_fee_total_yen),
                                    format_yen(l.return_fee_total_yen),
                                    format_yen(rhs_sum)
                                )}
                            </div>
                        </div>

                        <div class="card">
                            <h2>{format!("口座サマリー: {}（振込先: {}-{} {} {}）",
                                summary.profile.display_name,
                                summary.profile.bank_code,
                                summary.profile.branch_code,
                                summary.profile.account_number,
                                summary.profile.account_holder
                            )}</h2>
                            <div class="metrics">
                                <div class="metric">
                                    <div class="label">"締め済み期間"</div>
                                    <div class="value">{if l.closed_through_period == 0 { "未締め".to_string() } else { l.closed_through_period.to_string() }}</div>
                                </div>
                                <div class="metric">
                                    <div class="label">"未締め売上（取り分）"</div>
                                    <div class="value">{format_yen(l.unclosed_net_yen)}</div>
                                </div>
                                <div class="metric">
                                    <div class="label">"未払残高（振込可能）"</div>
                                    <div class="value">{format_yen(l.payable_balance_yen)}</div>
                                </div>
                                <div class="metric">
                                    <div class="label">"支払処理中（仮勘定）"</div>
                                    <div class="value">{format_yen(l.in_transit_balance_yen)}</div>
                                </div>
                                <div class="metric">
                                    <div class="label">"支払済累計"</div>
                                    <div class="value">{format_yen(l.paid_out_total_yen)}</div>
                                </div>
                                <div class="metric">
                                    <div class="label">"手数料累計（振込+組戻）"</div>
                                    <div class="value">{format_yen(l.bank_fee_total_yen + l.return_fee_total_yen)}</div>
                                </div>
                            </div>
                        </div>

                        <div class="grid-2">
                            <div class="card">
                                <h2>"1. 売上計上 & 2. 月次締め"</h2>
                                <div class="form-row">
                                    <label>"年月:"</label>
                                    <input
                                        type="text"
                                        style="width:90px;"
                                        prop:value=move || sale_period.get()
                                        on:input=move |ev| set_sale_period.set(event_target_value(&ev))
                                    />
                                    <label>"金額(円):"</label>
                                    <input
                                        type="number"
                                        style="width:100px;"
                                        prop:value=move || sale_gross.get()
                                        on:input=move |ev| set_sale_gross.set(event_target_value(&ev))
                                    />
                                </div>
                                <div class="form-row">
                                    <input
                                        type="text"
                                        style="flex:1;"
                                        prop:value=move || book_title.get()
                                        on:input=move |ev| set_book_title.set(event_target_value(&ev))
                                    />
                                    <button on:click=on_record_sale>"売上を計上 (手数料15%)"</button>
                                </div>
                                <hr style="border:none;border-top:1px solid var(--border);margin:14px 0;" />
                                <div class="form-row">
                                    <label>"締め対象年月:"</label>
                                    <input
                                        type="text"
                                        style="width:100px;"
                                        prop:value=move || close_period_input.get()
                                        on:input=move |ev| set_close_period_input.set(event_target_value(&ev))
                                    />
                                    <button class="secondary" on:click=on_close_period>"月次締めを実行"</button>
                                </div>
                            </div>

                            <div class="card">
                                <h2>"3. 支払出力 & 4. 銀行結果取込（成功／組戻）"</h2>
                                <div class="form-row">
                                    <button on:click=on_export_payout>
                                        {format!("支払バッチを出力 (最低¥{} / 手数料¥{})", MIN_PAYOUT_YEN, BANK_TRANSFER_FEE_YEN)}
                                    </button>
                                    <button class="secondary" on:click=on_preview_csv>"振込CSVプレビュー＆検算"</button>
                                </div>
                                <hr style="border:none;border-top:1px solid var(--border);margin:14px 0;" />
                                <div class="form-row">
                                    <input
                                        type="text"
                                        style="flex:1;"
                                        placeholder="組戻理由"
                                        prop:value=move || return_reason.get()
                                        on:input=move |ev| set_return_reason.set(event_target_value(&ev))
                                    />
                                </div>
                                <div class="form-row">
                                    <button class="success" on:click=move |_| handle_outcome(PayoutOutcome::Settled)>
                                        "銀行結果: 振込完了 (Settled)"
                                    </button>
                                    <button class="danger" on:click=move |_| handle_outcome(PayoutOutcome::Returned)>
                                        {format!("銀行結果: 組戻 (手数料¥{})", RETURN_FEE_YEN)}
                                    </button>
                                </div>
                            </div>
                        </div>

                        {move || csv_preview.get().map(|(csv, verified)| view! {
                            <div class="card">
                                <h2>{if verified { "振込データ CSV（合計額検算 OK）" } else { "振込データ CSV（検算エラー！）" }}</h2>
                                <pre class="csv-box">{csv}</pre>
                            </div>
                        })}

                        <div class="grid-2">
                            <div class="card">
                                <h2>"支払バッチ履歴（出力・完了・組戻）"</h2>
                                <table>
                                    <thead>
                                        <tr>
                                            <th>"ID"</th>
                                            <th>"状態"</th>
                                            <th>"振込額"</th>
                                            <th>"組戻手数料"</th>
                                            <th>"残高返戻"</th>
                                            <th>"備考"</th>
                                        </tr>
                                    </thead>
                                    <tbody>
                                        {summary.payouts.into_iter().map(|p| {
                                            let (cls, label) = match p.status {
                                                PayoutStatus::Exported => ("badge badge-exported", "出力済"),
                                                PayoutStatus::Settled => ("badge badge-settled", "振込完了"),
                                                PayoutStatus::Returned => ("badge badge-returned", "組戻"),
                                            };
                                            view! {
                                                <tr>
                                                    <td>{format!("#{}", p.batch_id)}</td>
                                                    <td><span class=cls>{label}</span></td>
                                                    <td>{format_yen(p.transfer_amount_yen)}</td>
                                                    <td>{format_yen(p.return_fee_yen)}</td>
                                                    <td>{format_yen(p.refunded_yen)}</td>
                                                    <td>{p.note}</td>
                                                </tr>
                                            }
                                        }).collect_view()}
                                    </tbody>
                                </table>
                            </div>

                            <div class="card">
                                <h2>"売上明細"</h2>
                                <table>
                                    <thead>
                                        <tr>
                                            <th>"年月"</th>
                                            <th>"作品名"</th>
                                            <th>"販売額"</th>
                                            <th>"手数料"</th>
                                            <th>"取り分"</th>
                                        </tr>
                                    </thead>
                                    <tbody>
                                        {summary.sales.into_iter().map(|s| view! {
                                            <tr>
                                                <td>{s.period}</td>
                                                <td>{s.book_title}</td>
                                                <td>{format_yen(s.gross_yen)}</td>
                                                <td>{format_yen(s.platform_fee_yen)}</td>
                                                <td>{format_yen(s.creator_net_yen)}</td>
                                            </tr>
                                        }).collect_view()}
                                    </tbody>
                                </table>
                            </div>
                        </div>
                    }.into_any()
                }
            }}
        </main>
    }
}

fn main() {
    console_error_panic_hook::set_once();
    mount_to_body(App);
}
