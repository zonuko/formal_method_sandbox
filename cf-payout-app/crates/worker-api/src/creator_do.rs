use domain_core::{AccountLedger, DomainError};
use protocol::{
    ApiErrorResponse, ClosePeriodRequest, ExportPayoutRequest, MutationResponse, PayoutOutcome,
    PayoutResultRequest, RecordSaleRequest,
};
use worker::*;

/// クリエイター 1 名ごとにグローバルで単一インスタンスとして動く Durable Object。
///
/// すべての残高更新・月次締め・支払バッチ出力・結果取込（成功／組戻）を
/// **単一スレッドで完全直列化** し、内部で Verus / Kani 検証済みの `AccountLedger` を実行する。
/// これにより、同時リクエストによる二重締め・二重振込・残高不整合を構造的に防止する。
#[durable_object]
pub struct CreatorLedgerDO {
    state: State,
    _env: Env,
}

impl CreatorLedgerDO {
    async fn load_ledger(&self) -> Result<AccountLedger> {
        Ok(self
            .state
            .storage()
            .get::<AccountLedger>("ledger")
            .await?
            .unwrap_or_else(AccountLedger::new))
    }

    async fn save_ledger(&self, ledger: &AccountLedger) -> Result<()> {
        if !ledger.audit_invariant() {
            return Err(Error::RustError(
                "CRITICAL: accounting invariant violated".into(),
            ));
        }
        self.state.storage().put("ledger", ledger).await
    }

    async fn has_idempotency_key(&self, key: &str) -> Result<bool> {
        let storage_key = format!("idem:{key}");
        Ok(self
            .state
            .storage()
            .get::<bool>(&storage_key)
            .await?
            .unwrap_or(false))
    }

    async fn mark_idempotency_key(&self, key: &str) -> Result<()> {
        let storage_key = format!("idem:{key}");
        self.state.storage().put(&storage_key, true).await
    }
}

fn domain_err_response(err: DomainError) -> Result<Response> {
    let body = ApiErrorResponse {
        error: format!("{err:?}"),
    };
    Ok(Response::from_json(&body)?.with_status(409))
}

impl DurableObject for CreatorLedgerDO {
    fn new(state: State, env: Env) -> Self {
        Self { state, _env: env }
    }

    async fn fetch(&self, mut req: Request) -> Result<Response> {
        let path = req.path();
        match (req.method(), path.as_str()) {
            (Method::Get, "/ledger") => {
                let ledger = self.load_ledger().await?;
                Response::from_json(&ledger)
            }
            (Method::Post, "/sale") => {
                let body: RecordSaleRequest = req.json().await?;
                let mut ledger = self.load_ledger().await?;

                // 冪等性チェック（ネットワークリトライでの二重計上を防止）
                if self.has_idempotency_key(&body.idempotency_key).await? {
                    return Response::from_json(&MutationResponse {
                        invariant_ok: ledger.audit_invariant(),
                        ledger,
                        breakdown: None,
                        batch: None,
                        message: "Duplicate idempotency_key ignored (idempotent)".into(),
                    });
                }

                match ledger.record_sale(body.period, body.gross_yen) {
                    Ok(breakdown) => {
                        self.save_ledger(&ledger).await?;
                        self.mark_idempotency_key(&body.idempotency_key).await?;
                        Response::from_json(&MutationResponse {
                            invariant_ok: ledger.audit_invariant(),
                            ledger,
                            breakdown: Some(breakdown),
                            batch: None,
                            message: "Sale recorded".into(),
                        })
                    }
                    Err(e) => domain_err_response(e),
                }
            }
            (Method::Post, "/close") => {
                let body: ClosePeriodRequest = req.json().await?;
                let mut ledger = self.load_ledger().await?;
                match ledger.close_period(body.period) {
                    Ok(closed) => {
                        self.save_ledger(&ledger).await?;
                        Response::from_json(&MutationResponse {
                            invariant_ok: ledger.audit_invariant(),
                            ledger,
                            breakdown: Some(closed),
                            batch: None,
                            message: format!("Period {} closed", body.period),
                        })
                    }
                    Err(e) => domain_err_response(e),
                }
            }
            (Method::Post, "/export") => {
                let body: ExportPayoutRequest = req.json().await?;
                let mut ledger = self.load_ledger().await?;

                if self.has_idempotency_key(&body.idempotency_key).await? {
                    return Response::from_json(&MutationResponse {
                        invariant_ok: ledger.audit_invariant(),
                        batch: ledger.active_payout,
                        ledger,
                        breakdown: None,
                        message: "Duplicate export request ignored (idempotent)".into(),
                    });
                }

                match ledger.export_payout() {
                    Ok(batch) => {
                        self.save_ledger(&ledger).await?;
                        self.mark_idempotency_key(&body.idempotency_key).await?;
                        Response::from_json(&MutationResponse {
                            invariant_ok: ledger.audit_invariant(),
                            ledger,
                            breakdown: None,
                            batch: Some(batch),
                            message: format!("Payout batch #{} exported", batch.batch_id),
                        })
                    }
                    Err(e) => domain_err_response(e),
                }
            }
            (Method::Post, "/result") => {
                let body: PayoutResultRequest = req.json().await?;
                let mut ledger = self.load_ledger().await?;
                let res = match body.outcome {
                    PayoutOutcome::Settled => ledger.settle_payout(body.batch_id),
                    PayoutOutcome::Returned => ledger.return_payout(body.batch_id),
                };
                match res {
                    Ok(batch) => {
                        self.save_ledger(&ledger).await?;
                        let msg = match body.outcome {
                            PayoutOutcome::Settled => {
                                format!("Payout batch #{} settled", batch.batch_id)
                            }
                            PayoutOutcome::Returned => format!(
                                "Payout batch #{} returned (fee={} yen, refunded={} yen)",
                                batch.batch_id, batch.return_fee_yen, batch.refunded_yen
                            ),
                        };
                        Response::from_json(&MutationResponse {
                            invariant_ok: ledger.audit_invariant(),
                            ledger,
                            breakdown: None,
                            batch: Some(batch),
                            message: msg,
                        })
                    }
                    Err(e) => domain_err_response(e),
                }
            }
            _ => Response::error("Not Found", 404),
        }
    }
}
