//! Verus による無界演繹証明 (Unbounded Deductive Verification)
//!
//! `crates/domain-core/src/ledger.rs` の売上管理・月次締め・支払出力・振込確定・組戻ロジックに対して、
//! **任意の u64 金額（上限 MAX_TOTAL_YEN 以下）および任意の操作順序** において、
//!   1. オーバーフロー・アンダーフローが絶対に起きないこと
//!   2. 会計恒等式（1 円のズレも許さない金額保存則）が常に保存されること
//!   3. 締め済み期間への混入・二重支払出力・二重確定/組戻が絶対に起きないこと
//! を SMT ソルバー (Z3) で無界証明する。

use vstd::prelude::*;

verus! {

pub const PLATFORM_FEE_BPS: u64 = 1500;
pub const MIN_PAYOUT_YEN: u64 = 1_000;
pub const BANK_TRANSFER_FEE_YEN: u64 = 220;
pub const RETURN_FEE_YEN: u64 = 550;
pub const MAX_TOTAL_YEN: u64 = 10_000_000_000_000;

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct SaleBreakdown {
    pub gross_yen: u64,
    pub platform_fee_yen: u64,
    pub creator_net_yen: u64,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum PayoutStatus {
    Exported,
    Settled,
    Returned,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct PayoutBatch {
    pub batch_id: u64,
    pub gross_payout_yen: u64,
    pub bank_fee_yen: u64,
    pub transfer_amount_yen: u64,
    pub return_fee_yen: u64,
    pub refunded_yen: u64,
    pub status: PayoutStatus,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum DomainError {
    ZeroAmount,
    AmountExceedsLimit,
    PeriodAlreadyClosed,
    InvalidClosePeriod,
    NothingToClose,
    ActivePayoutExists,
    BelowMinimumPayout,
    NoActivePayout,
    BatchIdMismatch,
    PayoutAlreadyFinalized,
}

pub struct AccountLedger {
    pub closed_through_period: u32,
    pub unclosed_gross_yen: u64,
    pub unclosed_fee_yen: u64,
    pub unclosed_net_yen: u64,
    pub total_confirmed_gross_yen: u64,
    pub total_platform_fee_yen: u64,
    pub total_confirmed_net_yen: u64,
    pub payable_balance_yen: u64,
    pub in_transit_balance_yen: u64,
    pub paid_out_total_yen: u64,
    pub bank_fee_total_yen: u64,
    pub return_fee_total_yen: u64,
    pub next_batch_id: u64,
    pub active_payout: Option<PayoutBatch>,
}

impl AccountLedger {
    /// 台帳の絶対不変条件（会計恒等式・上限・支払処理中残高の一致）
    pub open spec fn inv(&self) -> bool {
        &&& self.unclosed_gross_yen as int == self.unclosed_net_yen as int + self.unclosed_fee_yen as int
        &&& self.total_confirmed_gross_yen as int
            == self.total_confirmed_net_yen as int + self.total_platform_fee_yen as int
        // 核心の会計恒等式：確定売上取り分 == 未払 + 処理中 + 支払済 + 振込手数料 + 組戻手数料
        &&& self.total_confirmed_net_yen as int
            == self.payable_balance_yen as int
                + self.in_transit_balance_yen as int
                + self.paid_out_total_yen as int
                + self.bank_fee_total_yen as int
                + self.return_fee_total_yen as int
        &&& self.total_confirmed_gross_yen <= MAX_TOTAL_YEN
        &&& self.unclosed_gross_yen <= MAX_TOTAL_YEN
        &&& self.total_confirmed_gross_yen as int + self.unclosed_gross_yen as int <= MAX_TOTAL_YEN as int
        &&& match self.active_payout {
            Some(batch) => {
                &&& batch.status == PayoutStatus::Exported
                &&& batch.gross_payout_yen as int
                    == batch.transfer_amount_yen as int + batch.bank_fee_yen as int
                &&& self.in_transit_balance_yen == batch.gross_payout_yen
            }
            None => self.in_transit_balance_yen == 0,
        }
    }

    pub fn new() -> (res: Self)
        ensures
            res.inv(),
            res.closed_through_period == 0,
            res.payable_balance_yen == 0,
            res.active_payout.is_none(),
    {
        AccountLedger {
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

    /// 売上 1 件の手数料・手取り計算（オーバーフローなし & fee + net == gross）
    pub fn calc_sale_breakdown(gross_yen: u64) -> (res: Result<SaleBreakdown, DomainError>)
        ensures
            match res {
                Ok(b) => {
                    &&& b.gross_yen == gross_yen
                    &&& b.gross_yen > 0
                    &&& b.gross_yen <= MAX_TOTAL_YEN
                    &&& b.platform_fee_yen as int + b.creator_net_yen as int == b.gross_yen as int
                }
                Err(_) => gross_yen == 0 || gross_yen > MAX_TOTAL_YEN,
            }
    {
        if gross_yen == 0 {
            return Err(DomainError::ZeroAmount);
        }
        if gross_yen > MAX_TOTAL_YEN {
            return Err(DomainError::AmountExceedsLimit);
        }
        let prod: u128 = (gross_yen as u128) * (PLATFORM_FEE_BPS as u128);
        let fee128: u128 = prod / 10_000u128;
        assert(fee128 <= gross_yen as u128) by (nonlinear_arith)
            requires
                prod == (gross_yen as u128) * 1500u128,
                fee128 == prod / 10_000u128,
                gross_yen <= 10_000_000_000_000u64,
        ;
        let fee: u64 = fee128 as u64;
        let net: u64 = gross_yen - fee;
        Ok(SaleBreakdown {
            gross_yen,
            platform_fee_yen: fee,
            creator_net_yen: net,
        })
    }

    /// 1. 売上計上：締め済み期間には絶対に計上できず、不変条件を保存する
    pub fn record_sale(&mut self, period: u32, gross_yen: u64) -> (res: Result<SaleBreakdown, DomainError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            period <= old(self).closed_through_period ==> res.is_err(),
            res.is_err() ==> *final(self) == *old(self),
            match res {
                Ok(b) => {
                    &&& final(self).unclosed_gross_yen as int == old(self).unclosed_gross_yen as int + b.gross_yen as int
                    &&& final(self).unclosed_net_yen as int == old(self).unclosed_net_yen as int + b.creator_net_yen as int
                    &&& final(self).payable_balance_yen == old(self).payable_balance_yen
                }
                Err(_) => true,
            }
    {
        if period == 0 || period <= self.closed_through_period {
            return Err(DomainError::PeriodAlreadyClosed);
        }
        let breakdown = match Self::calc_sale_breakdown(gross_yen) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        let used: u64 = self.total_confirmed_gross_yen + self.unclosed_gross_yen;
        if breakdown.gross_yen > MAX_TOTAL_YEN - used {
            return Err(DomainError::AmountExceedsLimit);
        }

        self.unclosed_gross_yen = self.unclosed_gross_yen + breakdown.gross_yen;
        self.unclosed_fee_yen = self.unclosed_fee_yen + breakdown.platform_fee_yen;
        self.unclosed_net_yen = self.unclosed_net_yen + breakdown.creator_net_yen;
        Ok(breakdown)
    }

    /// 2. 月次締め：未締め売上を確定し、未払残高へ 1 円の誤差もなく移管する
    pub fn close_period(&mut self, period: u32) -> (res: Result<SaleBreakdown, DomainError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            period <= old(self).closed_through_period ==> res.is_err(),
            res.is_err() ==> *final(self) == *old(self),
            match res {
                Ok(c) => {
                    &&& final(self).closed_through_period == period
                    &&& final(self).unclosed_gross_yen == 0
                    &&& final(self).payable_balance_yen as int == old(self).payable_balance_yen as int + c.creator_net_yen as int
                }
                Err(_) => true,
            }
    {
        if period == 0 || period <= self.closed_through_period {
            return Err(DomainError::InvalidClosePeriod);
        }
        if self.unclosed_gross_yen == 0 {
            return Err(DomainError::NothingToClose);
        }

        let closed = SaleBreakdown {
            gross_yen: self.unclosed_gross_yen,
            platform_fee_yen: self.unclosed_fee_yen,
            creator_net_yen: self.unclosed_net_yen,
        };

        self.total_confirmed_gross_yen = self.total_confirmed_gross_yen + closed.gross_yen;
        self.total_platform_fee_yen = self.total_platform_fee_yen + closed.platform_fee_yen;
        self.total_confirmed_net_yen = self.total_confirmed_net_yen + closed.creator_net_yen;
        self.payable_balance_yen = self.payable_balance_yen + closed.creator_net_yen;

        self.unclosed_gross_yen = 0;
        self.unclosed_fee_yen = 0;
        self.unclosed_net_yen = 0;
        self.closed_through_period = period;
        Ok(closed)
    }

    /// 3. 支払バッチ出力：二重出力を禁止し、未払残高を仮勘定へ正確に振り替える
    pub fn export_payout(&mut self) -> (res: Result<PayoutBatch, DomainError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).active_payout.is_some() ==> res.is_err(),
            res.is_err() ==> *final(self) == *old(self),
            match res {
                Ok(b) => {
                    &&& b.status == PayoutStatus::Exported
                    &&& final(self).payable_balance_yen == 0
                    &&& final(self).in_transit_balance_yen == b.gross_payout_yen
                    &&& b.gross_payout_yen == old(self).payable_balance_yen
                }
                Err(_) => true,
            }
    {
        if self.active_payout.is_some() {
            return Err(DomainError::ActivePayoutExists);
        }
        if self.payable_balance_yen < MIN_PAYOUT_YEN {
            return Err(DomainError::BelowMinimumPayout);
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
        if batch_id < u64::MAX {
            self.next_batch_id = batch_id + 1;
        }
        self.active_payout = Some(batch);
        Ok(batch)
    }

    /// 4. 支払結果取込（振込成功）：仮勘定から支払済＋振込手数料へ確定
    pub fn settle_payout(&mut self, batch_id: u64) -> (res: Result<PayoutBatch, DomainError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).active_payout.is_none() ==> res.is_err(),
            res.is_err() ==> *final(self) == *old(self),
            match res {
                Ok(b) => {
                    &&& b.status == PayoutStatus::Settled
                    &&& final(self).active_payout.is_none()
                    &&& final(self).in_transit_balance_yen == 0
                    &&& final(self).paid_out_total_yen as int
                        == old(self).paid_out_total_yen as int + b.transfer_amount_yen as int
                    &&& final(self).bank_fee_total_yen as int
                        == old(self).bank_fee_total_yen as int + b.bank_fee_yen as int
                }
                Err(_) => true,
            }
    {
        let mut batch = match self.active_payout {
            Some(b) => b,
            None => return Err(DomainError::NoActivePayout),
        };
        if batch.batch_id != batch_id {
            return Err(DomainError::BatchIdMismatch);
        }
        if batch.status != PayoutStatus::Exported {
            return Err(DomainError::PayoutAlreadyFinalized);
        }

        self.in_transit_balance_yen = 0;
        self.paid_out_total_yen = self.paid_out_total_yen + batch.transfer_amount_yen;
        self.bank_fee_total_yen = self.bank_fee_total_yen + batch.bank_fee_yen;
        batch.status = PayoutStatus::Settled;
        self.active_payout = None;
        Ok(batch)
    }

    /// 5. 支払結果取込（組戻）：振込手数料＋実組戻手数料を計上し、残額を未払残高へ安全に返戻
    pub fn return_payout(&mut self, batch_id: u64) -> (res: Result<PayoutBatch, DomainError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).active_payout.is_none() ==> res.is_err(),
            res.is_err() ==> *final(self) == *old(self),
            match res {
                Ok(b) => {
                    &&& b.status == PayoutStatus::Returned
                    &&& final(self).active_payout.is_none()
                    &&& final(self).in_transit_balance_yen == 0
                    // 元の引き当て総額 == 振込手数料 + 実組戻手数料 + 未払残高への返戻額
                    &&& b.gross_payout_yen as int
                        == b.bank_fee_yen as int + b.return_fee_yen as int + b.refunded_yen as int
                    &&& final(self).payable_balance_yen as int
                        == old(self).payable_balance_yen as int + b.refunded_yen as int
                }
                Err(_) => true,
            }
    {
        let mut batch = match self.active_payout {
            Some(b) => b,
            None => return Err(DomainError::NoActivePayout),
        };
        if batch.batch_id != batch_id {
            return Err(DomainError::BatchIdMismatch);
        }
        if batch.status != PayoutStatus::Exported {
            return Err(DomainError::PayoutAlreadyFinalized);
        }

        let actual_return_fee = if batch.transfer_amount_yen >= RETURN_FEE_YEN {
            RETURN_FEE_YEN
        } else {
            batch.transfer_amount_yen
        };
        let refund = batch.transfer_amount_yen - actual_return_fee;

        self.in_transit_balance_yen = 0;
        self.bank_fee_total_yen = self.bank_fee_total_yen + batch.bank_fee_yen;
        self.return_fee_total_yen = self.return_fee_total_yen + actual_return_fee;
        self.payable_balance_yen = self.payable_balance_yen + refund;

        batch.return_fee_yen = actual_return_fee;
        batch.refunded_yen = refund;
        batch.status = PayoutStatus::Returned;
        self.active_payout = None;
        Ok(batch)
    }
}

fn main() {}

} // verus!
