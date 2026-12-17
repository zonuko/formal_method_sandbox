use domain_core::{AccountLedger, PayoutBatch, PayoutStatus, SaleBreakdown};
use serde::{Deserialize, Serialize};

/// クリエイター（サークル）基本情報
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CreatorProfile {
    pub id: String,
    pub display_name: String,
    pub bank_code: String,
    pub branch_code: String,
    pub account_number: String,
    pub account_holder: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CreateCreatorRequest {
    pub id: String,
    pub display_name: String,
    pub bank_code: String,
    pub branch_code: String,
    pub account_number: String,
    pub account_holder: String,
}

/// 売上計上リクエスト（冪等キー付き）
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RecordSaleRequest {
    pub idempotency_key: String,
    pub period: u32,
    pub book_title: String,
    pub gross_yen: u64,
}

/// 月次締めリクエスト
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosePeriodRequest {
    pub period: u32,
}

/// 支払バッチ出力リクエスト（冪等キー付き）
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportPayoutRequest {
    pub idempotency_key: String,
}

/// 銀行からの支払結果取込リクエスト（成功 or 組戻）
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum PayoutOutcome {
    Settled,
    Returned,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PayoutResultRequest {
    pub batch_id: u64,
    pub outcome: PayoutOutcome,
    pub reason: Option<String>,
}

/// D1 に記録する売上明細行
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SaleRecord {
    pub id: i64,
    pub creator_id: String,
    pub period: u32,
    pub book_title: String,
    pub gross_yen: u64,
    pub platform_fee_yen: u64,
    pub creator_net_yen: u64,
}

/// D1 に記録する支払バッチ履歴行
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PayoutHistoryRow {
    pub batch_id: u64,
    pub creator_id: String,
    pub gross_payout_yen: u64,
    pub bank_fee_yen: u64,
    pub transfer_amount_yen: u64,
    pub return_fee_yen: u64,
    pub refunded_yen: u64,
    pub status: PayoutStatus,
    pub note: String,
}

/// クリエイター詳細ダッシュボード応答（DO の検証済み台帳＋D1 の明細・履歴）
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CreatorSummaryResponse {
    pub profile: CreatorProfile,
    pub ledger: AccountLedger,
    pub invariant_ok: bool,
    pub sales: Vec<SaleRecord>,
    pub payouts: Vec<PayoutHistoryRow>,
}

/// 状態変更系 API の共通応答
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationResponse {
    pub ledger: AccountLedger,
    pub invariant_ok: bool,
    pub breakdown: Option<SaleBreakdown>,
    pub batch: Option<PayoutBatch>,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ApiErrorResponse {
    pub error: String,
}
