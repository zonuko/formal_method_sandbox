mod creator_do;

pub use creator_do::CreatorLedgerDO;

use domain_core::{
    build_payout_csv, verify_payout_csv_total, AccountLedger, PayoutExportRow, PayoutStatus,
};
use protocol::{
    ApiErrorResponse, ClosePeriodRequest, CreateCreatorRequest, CreatorProfile,
    CreatorSummaryResponse, ExportPayoutRequest, MutationResponse, PayoutHistoryRow,
    PayoutResultRequest, RecordSaleRequest, SaleRecord,
};
use serde::Deserialize;
use worker::*;

#[derive(Deserialize)]
struct D1PayoutRow {
    batch_id: i64,
    creator_id: String,
    gross_payout_yen: i64,
    bank_fee_yen: i64,
    transfer_amount_yen: i64,
    return_fee_yen: i64,
    refunded_yen: i64,
    status: String,
    note: String,
}

#[derive(Deserialize)]
struct D1ExportJoinRow {
    batch_id: i64,
    creator_id: String,
    bank_code: String,
    branch_code: String,
    account_number: String,
    account_holder: String,
    transfer_amount_yen: i64,
}

#[derive(Deserialize)]
struct D1SaleRow {
    id: i64,
    creator_id: String,
    period: i64,
    book_title: String,
    gross_yen: i64,
    platform_fee_yen: i64,
    creator_net_yen: i64,
}

fn parse_status(s: &str) -> PayoutStatus {
    match s {
        "Settled" => PayoutStatus::Settled,
        "Returned" => PayoutStatus::Returned,
        _ => PayoutStatus::Exported,
    }
}

fn status_str(s: PayoutStatus) -> &'static str {
    match s {
        PayoutStatus::Exported => "Exported",
        PayoutStatus::Settled => "Settled",
        PayoutStatus::Returned => "Returned",
    }
}

fn creator_stub(env: &Env, creator_id: &str) -> Result<Stub> {
    let ns = env.durable_object("CREATOR_LEDGER")?;
    let id = ns.id_from_name(creator_id)?;
    id.get_stub()
}

async fn post_to_do<T: serde::Serialize>(
    stub: &Stub,
    path: &str,
    payload: &T,
) -> Result<(u16, String)> {
    let json = serde_json::to_string(payload).map_err(|e| Error::RustError(e.to_string()))?;
    let mut init = RequestInit::new();
    init.with_method(Method::Post)
        .with_body(Some(json.into()));
    let req = Request::new_with_init(&format!("https://do.internal{path}"), &init)?;
    let mut resp = stub.fetch_with_request(req).await?;
    let status = resp.status_code();
    let text = resp.text().await?;
    Ok((status, text))
}

fn add_cors(resp: Response) -> Result<Response> {
    let headers = resp.headers().clone();
    headers.set("Access-Control-Allow-Origin", "*")?;
    headers.set("Access-Control-Allow-Methods", "GET, POST, OPTIONS")?;
    headers.set("Access-Control-Allow-Headers", "Content-Type")?;
    Ok(resp.with_headers(headers))
}

#[event(fetch)]
async fn main(req: Request, env: Env, _ctx: Context) -> Result<Response> {
    if req.method() == Method::Options {
        return add_cors(Response::empty()?);
    }

    let router = Router::new();
    let resp = router
        .get("/api/health", |_, _| Response::ok("ok"))
        // 1. 全クリエイター一覧 (D1 横断検索)
        .get_async("/api/creators", |_req, ctx| async move {
            let db = ctx.env.d1("DB")?;
            let res = db
                .prepare("SELECT id, display_name, bank_code, branch_code, account_number, account_holder FROM creators ORDER BY id")
                .all()
                .await?;
            let creators: Vec<CreatorProfile> = res.results()?;
            Response::from_json(&creators)
        })
        // 2. 新規クリエイター登録 (D1)
        .post_async("/api/creators", |mut req, ctx| async move {
            let body: CreateCreatorRequest = req.json().await?;
            let db = ctx.env.d1("DB")?;
            db.prepare("INSERT INTO creators (id, display_name, bank_code, branch_code, account_number, account_holder) VALUES (?1, ?2, ?3, ?4, ?5, ?6)")
                .bind(&[
                    body.id.clone().into(),
                    body.display_name.clone().into(),
                    body.bank_code.clone().into(),
                    body.branch_code.clone().into(),
                    body.account_number.clone().into(),
                    body.account_holder.clone().into(),
                ])?
                .run()
                .await?;
            Response::from_json(&body)
        })
        // 3. クリエイター詳細（DO の検証済み台帳 + D1 の明細・履歴を統合）
        .get_async("/api/creators/:id/summary", |_req, ctx| async move {
            let id = ctx.param("id").ok_or_else(|| Error::RustError("missing id".into()))?.to_string();
            let db = ctx.env.d1("DB")?;

            let profile: Option<CreatorProfile> = db
                .prepare("SELECT id, display_name, bank_code, branch_code, account_number, account_holder FROM creators WHERE id = ?1")
                .bind(&[id.clone().into()])?
                .first(None)
                .await?;
            let Some(profile) = profile else {
                return Ok(Response::from_json(&ApiErrorResponse { error: "Creator not found".into() })?.with_status(404));
            };

            // Durable Object から最新台帳を取得
            let stub = creator_stub(&ctx.env, &id)?;
            let mut do_resp = stub.fetch_with_str("https://do.internal/ledger").await?;
            let ledger: AccountLedger = do_resp.json().await?;
            let invariant_ok = ledger.audit_invariant();

            // D1 から売上明細一覧と支払履歴を取得
            let sale_rows: Vec<D1SaleRow> = db
                .prepare("SELECT id, creator_id, period, book_title, gross_yen, platform_fee_yen, creator_net_yen FROM sales WHERE creator_id = ?1 ORDER BY id DESC LIMIT 100")
                .bind(&[id.clone().into()])?
                .all()
                .await?
                .results()?;
            let sales = sale_rows
                .into_iter()
                .map(|r| SaleRecord {
                    id: r.id,
                    creator_id: r.creator_id,
                    period: r.period as u32,
                    book_title: r.book_title,
                    gross_yen: r.gross_yen as u64,
                    platform_fee_yen: r.platform_fee_yen as u64,
                    creator_net_yen: r.creator_net_yen as u64,
                })
                .collect();

            let payout_rows: Vec<D1PayoutRow> = db
                .prepare("SELECT batch_id, creator_id, gross_payout_yen, bank_fee_yen, transfer_amount_yen, return_fee_yen, refunded_yen, status, note FROM payout_batches WHERE creator_id = ?1 ORDER BY batch_id DESC LIMIT 100")
                .bind(&[id.into()])?
                .all()
                .await?
                .results()?;
            let payouts = payout_rows
                .into_iter()
                .map(|r| PayoutHistoryRow {
                    batch_id: r.batch_id as u64,
                    creator_id: r.creator_id,
                    gross_payout_yen: r.gross_payout_yen as u64,
                    bank_fee_yen: r.bank_fee_yen as u64,
                    transfer_amount_yen: r.transfer_amount_yen as u64,
                    return_fee_yen: r.return_fee_yen as u64,
                    refunded_yen: r.refunded_yen as u64,
                    status: parse_status(&r.status),
                    note: r.note,
                })
                .collect();

            Response::from_json(&CreatorSummaryResponse {
                profile,
                ledger,
                invariant_ok,
                sales,
                payouts,
            })
        })
        // 4. 売上計上（DO で検証＆更新 → D1 明細へ追記）
        .post_async("/api/creators/:id/sales", |mut req, ctx| async move {
            let id = ctx.param("id").ok_or_else(|| Error::RustError("missing id".into()))?.to_string();
            let body: RecordSaleRequest = req.json().await?;
            let stub = creator_stub(&ctx.env, &id)?;
            let (status, text) = post_to_do(&stub, "/sale", &body).await?;
            if status != 200 {
                return Ok(Response::ok(text)?.with_status(status));
            }
            let mut_res: MutationResponse = serde_json::from_str(&text)
                .map_err(|e| Error::RustError(e.to_string()))?;

            if let Some(bd) = mut_res.breakdown {
                let db = ctx.env.d1("DB")?;
                db.prepare("INSERT OR IGNORE INTO sales (idempotency_key, creator_id, period, book_title, gross_yen, platform_fee_yen, creator_net_yen) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)")
                    .bind(&[
                        body.idempotency_key.into(),
                        id.into(),
                        (body.period as f64).into(),
                        body.book_title.into(),
                        (bd.gross_yen as f64).into(),
                        (bd.platform_fee_yen as f64).into(),
                        (bd.creator_net_yen as f64).into(),
                    ])?
                    .run()
                    .await?;
            }
            Response::from_json(&mut_res)
        })
        // 5. 月次締め（DO で確定）
        .post_async("/api/creators/:id/close", |mut req, ctx| async move {
            let id = ctx.param("id").ok_or_else(|| Error::RustError("missing id".into()))?.to_string();
            let body: ClosePeriodRequest = req.json().await?;
            let stub = creator_stub(&ctx.env, &id)?;
            let (status, text) = post_to_do(&stub, "/close", &body).await?;
            Ok(Response::ok(text)?.with_status(status))
        })
        // 6. 支払バッチ出力（DO で二重出力防止＆仮勘定移管 → D1 へ記録）
        .post_async("/api/creators/:id/payouts/export", |mut req, ctx| async move {
            let id = ctx.param("id").ok_or_else(|| Error::RustError("missing id".into()))?.to_string();
            let body: ExportPayoutRequest = req.json().await?;
            let stub = creator_stub(&ctx.env, &id)?;
            let (status, text) = post_to_do(&stub, "/export", &body).await?;
            if status != 200 {
                return Ok(Response::ok(text)?.with_status(status));
            }
            let mut_res: MutationResponse = serde_json::from_str(&text)
                .map_err(|e| Error::RustError(e.to_string()))?;

            if let Some(batch) = mut_res.batch {
                let db = ctx.env.d1("DB")?;
                db.prepare("INSERT OR IGNORE INTO payout_batches (batch_id, creator_id, gross_payout_yen, bank_fee_yen, transfer_amount_yen, return_fee_yen, refunded_yen, status, note) VALUES (?1, ?2, ?3, ?4, ?5, 0, 0, ?6, '振込データ出力済み')")
                    .bind(&[
                        (batch.batch_id as f64).into(),
                        id.into(),
                        (batch.gross_payout_yen as f64).into(),
                        (batch.bank_fee_yen as f64).into(),
                        (batch.transfer_amount_yen as f64).into(),
                        status_str(batch.status).into(),
                    ])?
                    .run()
                    .await?;
            }
            Response::from_json(&mut_res)
        })
        // 7. 銀行からの支払結果取込（振込成功 or 組戻）
        .post_async("/api/creators/:id/payouts/result", |mut req, ctx| async move {
            let id = ctx.param("id").ok_or_else(|| Error::RustError("missing id".into()))?.to_string();
            let body: PayoutResultRequest = req.json().await?;
            let stub = creator_stub(&ctx.env, &id)?;
            let (status, text) = post_to_do(&stub, "/result", &body).await?;
            if status != 200 {
                return Ok(Response::ok(text)?.with_status(status));
            }
            let mut_res: MutationResponse = serde_json::from_str(&text)
                .map_err(|e| Error::RustError(e.to_string()))?;

            if let Some(batch) = mut_res.batch {
                let note = body.reason.unwrap_or_else(|| match batch.status {
                    PayoutStatus::Settled => "振込完了".into(),
                    PayoutStatus::Returned => "組戻（口座不備等）".into(),
                    PayoutStatus::Exported => "出力済み".into(),
                });
                let db = ctx.env.d1("DB")?;
                db.prepare("UPDATE payout_batches SET status = ?1, return_fee_yen = ?2, refunded_yen = ?3, note = ?4, updated_at = datetime('now') WHERE creator_id = ?5 AND batch_id = ?6")
                    .bind(&[
                        status_str(batch.status).into(),
                        (batch.return_fee_yen as f64).into(),
                        (batch.refunded_yen as f64).into(),
                        note.into(),
                        id.into(),
                        (batch.batch_id as f64).into(),
                    ])?
                    .run()
                    .await?;
            }
            Response::from_json(&mut_res)
        })
        // 8. 全クリエイターの未確定振込バッチを全銀風 CSV 出力（証明書検算付き！）
        .get_async("/api/payouts/export.csv", |_req, ctx| async move {
            let db = ctx.env.d1("DB")?;
            let rows: Vec<D1ExportJoinRow> = db
                .prepare("SELECT p.batch_id, p.creator_id, c.bank_code, c.branch_code, c.account_number, c.account_holder, p.transfer_amount_yen FROM payout_batches p JOIN creators c ON p.creator_id = c.id WHERE p.status = 'Exported' ORDER BY p.creator_id, p.batch_id")
                .all()
                .await?
                .results()?;
            let export_rows: Vec<PayoutExportRow> = rows
                .into_iter()
                .map(|r| PayoutExportRow {
                    batch_id: r.batch_id as u64,
                    creator_id: r.creator_id,
                    bank_code: r.bank_code,
                    branch_code: r.branch_code,
                    account_number: r.account_number,
                    account_holder: r.account_holder,
                    transfer_amount_yen: r.transfer_amount_yen as u64,
                })
                .collect();
            let expected_total: u64 = export_rows.iter().map(|r| r.transfer_amount_yen).sum();
            let csv = build_payout_csv(&export_rows);

            // Result Checking: 出力 CSV の合計額が確定額と 1 円単位で一致することを検算！
            if !verify_payout_csv_total(&csv, expected_total) {
                return Response::error("CSV total verification failed", 500);
            }

            let headers = Headers::new();
            headers.set("Content-Type", "text/csv; charset=utf-8")?;
            headers.set("Content-Disposition", "attachment; filename=\"payouts.csv\"")?;
            Ok(Response::ok(csv)?.with_headers(headers))
        })
        .run(req, env)
        .await?;

    add_cors(resp)
}
