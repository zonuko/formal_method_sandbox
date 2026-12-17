use serde::{Deserialize, Serialize};

/// プラットフォーム手数料率: 15.00% (= 1500 bps / 10000)
pub const PLATFORM_FEE_BPS: u64 = 1500;
/// 最低振込可能額: 1,000 円
pub const MIN_PAYOUT_YEN: u64 = 1_000;
/// 振込手数料: 220 円
pub const BANK_TRANSFER_FEE_YEN: u64 = 220;
/// 組戻（返戻）手数料: 550 円
pub const RETURN_FEE_YEN: u64 = 550;
/// オーバーフロー防止のための 1 口座あたり累計売上上限 (10 兆円)
pub const MAX_TOTAL_YEN: u64 = 10_000_000_000_000;

/// 売上 1 件の手数料・手取り内訳
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SaleBreakdown {
    pub gross_yen: u64,
    pub platform_fee_yen: u64,
    pub creator_net_yen: u64,
}

/// 支払バッチのライフサイクル状態
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum PayoutStatus {
    /// 振込データ出力済み・銀行処理待ち
    Exported,
    /// 振込完了（確定）
    Settled,
    /// 組戻（口座不備等で返戻・再振込待ち）
    Returned,
}

/// 支払バッチ 1 件のデータ
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct PayoutBatch {
    pub batch_id: u64,
    /// 未払残高から引き当てた総額（= transfer_amount + bank_fee）
    pub gross_payout_yen: u64,
    /// 振込手数料
    pub bank_fee_yen: u64,
    /// 実際に銀行へ送金依頼した金額
    pub transfer_amount_yen: u64,
    /// 組戻時に控除された実組戻手数料（通常は 0）
    pub return_fee_yen: u64,
    /// 組戻時に未払残高へ戻した金額（通常は 0）
    pub refunded_yen: u64,
    pub status: PayoutStatus,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DomainError {
    ZeroAmount,
    AmountExceedsLimit,
    PeriodAlreadyClosed { period: u32, closed_through: u32 },
    InvalidClosePeriod { period: u32, closed_through: u32 },
    NothingToClose,
    ActivePayoutExists { batch_id: u64 },
    BelowMinimumPayout { payable: u64, minimum: u64 },
    NoActivePayout,
    BatchIdMismatch { expected: u64, actual: u64 },
    PayoutAlreadyFinalized,
}

/// クリエイター 1 名分の売上・精算台帳（Durable Object のコア状態）
///
/// ## 絶対に守るべき会計恒等式（不変条件）
/// 1. `total_confirmed_gross == total_confirmed_net + total_platform_fee`
/// 2. `total_confirmed_net == payable_balance + in_transit_balance + paid_out_total + bank_fee_total + return_fee_total`
/// 3. `unclosed_gross == unclosed_net + unclosed_fee`
/// 4. アクティブな支払バッチが `Exported` のとき `in_transit_balance == batch.gross_payout_yen`、
///    それ以外のとき `in_transit_balance == 0`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AccountLedger {
    /// 締め済みの最新年月 (例: 202611。未締めなら 0)
    pub closed_through_period: u32,
    /// 未締め売上（今月分など、まだ確定していない売上）
    pub unclosed_gross_yen: u64,
    pub unclosed_fee_yen: u64,
    pub unclosed_net_yen: u64,
    /// 締め確定済みの累計売上・手数料・クリエイター取り分
    pub total_confirmed_gross_yen: u64,
    pub total_platform_fee_yen: u64,
    pub total_confirmed_net_yen: u64,
    /// 現在の未払残高（クリエイターに支払うべき確定残高）
    pub payable_balance_yen: u64,
    /// 振込出力済み・結果待ちの仮勘定残高
    pub in_transit_balance_yen: u64,
    /// 振込完了済みの手取り累計
    pub paid_out_total_yen: u64,
    /// 銀行振込手数料の累計
    pub bank_fee_total_yen: u64,
    /// 組戻手数料の累計
    pub return_fee_total_yen: u64,
    /// 次に採番する支払バッチ ID
    pub next_batch_id: u64,
    /// 進行中の支払バッチ（同時 1 件までに制限して二重出力を防止）
    pub active_payout: Option<PayoutBatch>,
}

impl Default for AccountLedger {
    fn default() -> Self {
        Self::new()
    }
}

impl AccountLedger {
    pub fn new() -> Self {
        Self {
            closed_through_period: 0,
            unclosed_gross_yen: 0,
            unclosed_fee_yen: 0,
            unclosed_net_yen: 0,
            total_confirmed_gross_yen: 0,
            total_platform_fee_yen: 0,
            total_confirmed_net_yen: 0,
            payable_balance_yen: 0,
            in_transit_balance_yen: 0,
            paid_out_total_yen: 0,
            bank_fee_total_yen: 0,
            return_fee_total_yen: 0,
            next_batch_id: 1,
            active_payout: None,
        }
    }

    /// 売上 1 件の手数料・手取り計算（128-bit 経由でオーバーフローを完全防止）
    pub fn calc_sale_breakdown(gross_yen: u64) -> Result<SaleBreakdown, DomainError> {
        if gross_yen == 0 {
            return Err(DomainError::ZeroAmount);
        }
        if gross_yen > MAX_TOTAL_YEN {
            return Err(DomainError::AmountExceedsLimit);
        }
        let fee = ((gross_yen as u128) * (PLATFORM_FEE_BPS as u128) / 10_000u128) as u64;
        let net = gross_yen - fee;
        Ok(SaleBreakdown {
            gross_yen,
            platform_fee_yen: fee,
            creator_net_yen: net,
        })
    }

    /// ランタイム監査用：すべての会計恒等式（不変条件）が 1 円の狂いもなく成立するか検証
    pub fn audit_invariant(&self) -> bool {
        let unclosed_ok = self.unclosed_gross_yen == self.unclosed_net_yen + self.unclosed_fee_yen;
        let gross_ok = self.total_confirmed_gross_yen
            == self.total_confirmed_net_yen + self.total_platform_fee_yen;

        let rhs = self
            .payable_balance_yen
            .checked_add(self.in_transit_balance_yen)
            .and_then(|v| v.checked_add(self.paid_out_total_yen))
            .and_then(|v| v.checked_add(self.bank_fee_total_yen))
            .and_then(|v| v.checked_add(self.return_fee_total_yen));
        let conservation_ok = rhs == Some(self.total_confirmed_net_yen);

        let transit_ok = match self.active_payout {
            Some(batch) => {
                batch.status == PayoutStatus::Exported
                    && batch.gross_payout_yen == batch.transfer_amount_yen + batch.bank_fee_yen
                    && self.in_transit_balance_yen == batch.gross_payout_yen
            }
            None => self.in_transit_balance_yen == 0,
        };

        let bounded_ok = self.total_confirmed_gross_yen <= MAX_TOTAL_YEN
            && self.unclosed_gross_yen <= MAX_TOTAL_YEN
            && self.total_confirmed_gross_yen + self.unclosed_gross_yen <= MAX_TOTAL_YEN;

        unclosed_ok && gross_ok && conservation_ok && transit_ok && bounded_ok
    }

    /// 1. 売上計上（締め済み期間への混入を拒否）
    pub fn record_sale(&mut self, period: u32, gross_yen: u64) -> Result<SaleBreakdown, DomainError> {
        if period == 0 || period <= self.closed_through_period {
            return Err(DomainError::PeriodAlreadyClosed {
                period,
                closed_through: self.closed_through_period,
            });
        }
        let breakdown = Self::calc_sale_breakdown(gross_yen)?;
        let projected_total = self
            .total_confirmed_gross_yen
            .saturating_add(self.unclosed_gross_yen)
            .saturating_add(breakdown.gross_yen);
        if projected_total > MAX_TOTAL_YEN {
            return Err(DomainError::AmountExceedsLimit);
        }

        self.unclosed_gross_yen += breakdown.gross_yen;
        self.unclosed_fee_yen += breakdown.platform_fee_yen;
        self.unclosed_net_yen += breakdown.creator_net_yen;
        Ok(breakdown)
    }

    /// 2. 月次締め：未締め売上を確定し、クリエイター取り分を未払残高へ移管
    pub fn close_period(&mut self, period: u32) -> Result<SaleBreakdown, DomainError> {
        if period == 0 || period <= self.closed_through_period {
            return Err(DomainError::InvalidClosePeriod {
                period,
                closed_through: self.closed_through_period,
            });
        }
        if self.unclosed_gross_yen == 0 {
            return Err(DomainError::NothingToClose);
        }

        let closed = SaleBreakdown {
            gross_yen: self.unclosed_gross_yen,
            platform_fee_yen: self.unclosed_fee_yen,
            creator_net_yen: self.unclosed_net_yen,
        };

        self.total_confirmed_gross_yen += closed.gross_yen;
        self.total_platform_fee_yen += closed.platform_fee_yen;
        self.total_confirmed_net_yen += closed.creator_net_yen;
        self.payable_balance_yen += closed.creator_net_yen;

        self.unclosed_gross_yen = 0;
        self.unclosed_fee_yen = 0;
        self.unclosed_net_yen = 0;
        self.closed_through_period = period;
        Ok(closed)
    }

    /// 3. 支払バッチ作成＆振込データ出力（二重出力禁止・最低振込額チェック）
    pub fn export_payout(&mut self) -> Result<PayoutBatch, DomainError> {
        if let Some(active) = self.active_payout {
            return Err(DomainError::ActivePayoutExists {
                batch_id: active.batch_id,
            });
        }
        if self.payable_balance_yen < MIN_PAYOUT_YEN {
            return Err(DomainError::BelowMinimumPayout {
                payable: self.payable_balance_yen,
                minimum: MIN_PAYOUT_YEN,
            });
        }

        let gross_payout = self.payable_balance_yen;
        let bank_fee = BANK_TRANSFER_FEE_YEN;
        let transfer_amount = gross_payout - bank_fee;
        let batch_id = self.next_batch_id;

        let batch = PayoutBatch {
            batch_id,
            gross_payout_yen: gross_payout,
            bank_fee_yen: bank_fee,
            transfer_amount_yen: transfer_amount,
            return_fee_yen: 0,
            refunded_yen: 0,
            status: PayoutStatus::Exported,
        };

        self.payable_balance_yen = 0;
        self.in_transit_balance_yen = gross_payout;
        self.next_batch_id = batch_id.saturating_add(1);
        self.active_payout = Some(batch);
        Ok(batch)
    }

    /// 4. 支払結果取込（振込成功）：仮勘定から支払済＋振込手数料へ確定
    pub fn settle_payout(&mut self, batch_id: u64) -> Result<PayoutBatch, DomainError> {
        let mut batch = self.active_payout.ok_or(DomainError::NoActivePayout)?;
        if batch.batch_id != batch_id {
            return Err(DomainError::BatchIdMismatch {
                expected: batch.batch_id,
                actual: batch_id,
            });
        }
        if batch.status != PayoutStatus::Exported {
            return Err(DomainError::PayoutAlreadyFinalized);
        }

        self.in_transit_balance_yen = 0;
        self.paid_out_total_yen += batch.transfer_amount_yen;
        self.bank_fee_total_yen += batch.bank_fee_yen;
        batch.status = PayoutStatus::Settled;
        self.active_payout = None;
        Ok(batch)
    }

    /// 5. 支払結果取込（組戻／返戻）：振込手数料＋組戻手数料を差し引いて未払残高へ安全に返戻
    pub fn return_payout(&mut self, batch_id: u64) -> Result<PayoutBatch, DomainError> {
        let mut batch = self.active_payout.ok_or(DomainError::NoActivePayout)?;
        if batch.batch_id != batch_id {
            return Err(DomainError::BatchIdMismatch {
                expected: batch.batch_id,
                actual: batch_id,
            });
        }
        if batch.status != PayoutStatus::Exported {
            return Err(DomainError::PayoutAlreadyFinalized);
        }

        // 組戻手数料が送金額を上回っても負債・アンダーフローさせない上限クランプ
        let actual_return_fee = if batch.transfer_amount_yen >= RETURN_FEE_YEN {
            RETURN_FEE_YEN
        } else {
            batch.transfer_amount_yen
        };
        let refund = batch.transfer_amount_yen - actual_return_fee;

        self.in_transit_balance_yen = 0;
        self.bank_fee_total_yen += batch.bank_fee_yen;
        self.return_fee_total_yen += actual_return_fee;
        self.payable_balance_yen += refund;

        batch.return_fee_yen = actual_return_fee;
        batch.refunded_yen = refund;
        batch.status = PayoutStatus::Returned;
        self.active_payout = None;
        Ok(batch)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_full_lifecycle_including_return_and_retry() {
        let mut ledger = AccountLedger::new();
        assert!(ledger.audit_invariant());

        // 1. 2026年11月の売上計上: 2,000円（手数料 300円 / 取り分 1,700円）
        let s1 = ledger.record_sale(202611, 2_000).unwrap();
        assert_eq!(s1.platform_fee_yen, 300);
        assert_eq!(s1.creator_net_yen, 1_700);
        assert!(ledger.audit_invariant());

        // 2. 月次締め
        ledger.close_period(202611).unwrap();
        assert_eq!(ledger.payable_balance_yen, 1_700);
        assert!(ledger.audit_invariant());

        // 締め済み月への計上は拒否される
        assert!(matches!(
            ledger.record_sale(202611, 500),
            Err(DomainError::PeriodAlreadyClosed { .. })
        ));

        // 3. 支払バッチ出力: 振込額 = 1,700 - 220 = 1,480円
        let b1 = ledger.export_payout().unwrap();
        assert_eq!(b1.batch_id, 1);
        assert_eq!(b1.transfer_amount_yen, 1_480);
        assert_eq!(ledger.payable_balance_yen, 0);
        assert_eq!(ledger.in_transit_balance_yen, 1_700);
        assert!(ledger.audit_invariant());

        // 二重出力は拒否される
        assert!(matches!(
            ledger.export_payout(),
            Err(DomainError::ActivePayoutExists { batch_id: 1 })
        ));

        // 4. 組戻発生！組戻手数料 550円 → 返戻額 = 1,480 - 550 = 930円が未払残高へ戻る
        let ret = ledger.return_payout(1).unwrap();
        assert_eq!(ret.status, PayoutStatus::Returned);
        assert_eq!(ret.return_fee_yen, 550);
        assert_eq!(ret.refunded_yen, 930);
        assert_eq!(ledger.payable_balance_yen, 930);
        assert_eq!(ledger.bank_fee_total_yen, 220);
        assert_eq!(ledger.return_fee_total_yen, 550);
        // 検算: 930 + 0 + 0 + 220 + 550 = 1,700 == total_confirmed_net_yen!
        assert!(ledger.audit_invariant());

        // 930円は最低振込額(1,000円)未満なのでまだ再振込できない
        assert!(matches!(
            ledger.export_payout(),
            Err(DomainError::BelowMinimumPayout { .. })
        ));

        // 5. 翌月(2026年12月)に 1,000円売れて締め → 取り分 850円が足されて 1,780円に！
        ledger.record_sale(202612, 1_000).unwrap();
        ledger.close_period(202612).unwrap();
        assert_eq!(ledger.payable_balance_yen, 1_780);
        assert!(ledger.audit_invariant());

        // 6. 再振込出力 & 振込完了！
        let b2 = ledger.export_payout().unwrap();
        assert_eq!(b2.batch_id, 2);
        assert_eq!(b2.transfer_amount_yen, 1_560);
        let settled = ledger.settle_payout(2).unwrap();
        assert_eq!(settled.status, PayoutStatus::Settled);
        assert_eq!(ledger.paid_out_total_yen, 1_560);
        assert_eq!(ledger.bank_fee_total_yen, 440);
        assert_eq!(ledger.return_fee_total_yen, 550);
        // 検算: 0 + 0 + 1,560 + 440 + 550 = 2,550 == 1,700 + 850!
        assert!(ledger.audit_invariant());
    }
}

#[cfg(kani)]
mod kani_verification {
    use super::*;

    /// 任意の売上額に対して、手数料計算がオーバーフローせず fee + net == gross を満たす
    #[kani::proof]
    fn verify_sale_breakdown_exact() {
        let gross: u64 = kani::any();
        if let Ok(b) = AccountLedger::calc_sale_breakdown(gross) {
            assert!(b.gross_yen > 0 && b.gross_yen <= MAX_TOTAL_YEN);
            assert_eq!(b.platform_fee_yen + b.creator_net_yen, b.gross_yen);
            assert!(b.platform_fee_yen <= b.gross_yen);
        }
    }

    /// 任意の 5 ステップ操作列（計上・締め・出力・成功・組戻の任意順序×任意金額）で、
    /// パニック・オーバーフローが絶対に起きず、毎ステップ会計恒等式が 100% 保存される！
    #[kani::proof]
    #[kani::unwind(7)]
    fn verify_arbitrary_ledger_sequence_preserves_invariants() {
        let mut ledger = AccountLedger::new();
        assert!(ledger.audit_invariant());

        for _ in 0..5 {
            let op: u8 = kani::any();
            match op % 5 {
                0 => {
                    let period: u32 = kani::any();
                    let gross: u64 = kani::any();
                    let _ = ledger.record_sale(period, gross);
                }
                1 => {
                    let period: u32 = kani::any();
                    let _ = ledger.close_period(period);
                }
                2 => {
                    let _ = ledger.export_payout();
                }
                3 => {
                    let batch_id: u64 = kani::any();
                    let _ = ledger.settle_payout(batch_id);
                }
                _ => {
                    let batch_id: u64 = kani::any();
                    let _ = ledger.return_payout(batch_id);
                }
            }
            assert!(ledger.audit_invariant());
        }
    }
}
