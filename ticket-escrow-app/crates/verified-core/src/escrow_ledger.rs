use vstd::prelude::*;

use crate::pricing::{
    calculate_primary_split, calculate_refund_split, calculate_resale_settlement,
    MAX_SAFE_JS_INT, MAX_TICKET_PRICE, REFUND_FEE_CAP,
};
use crate::ticket_state::{
    authorize_ticket_action, is_escrow_active, resolve_ticket_role, SeatStatus, TicketAction,
    TicketActorRole,
};
#[cfg(verus_only)]
use crate::ticket_state::is_escrow_active_spec;

verus! {

/// 1 イベントあたりの最大座席数。
pub const MAX_SEATS: usize = 10_000;

/// 台帳累計額の上限（1,000 兆円 < JS Number.MAX_SAFE_INTEGER = 9.007e15）。
/// これにより u64 オーバーフローと TS/JS 境界での 53bit 精度落ちを同時に防止する。
pub const MAX_LEDGER_TOTAL: u64 = 1_000_000_000_000_000;

/// 台帳操作エラー。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LedgerError {
    SeatLimitReached,
    InvalidSeatIndex,
    InvalidPrice,
    InvalidActor,
    ExceedsFaceValue,
    UnauthorizedTransition,
    LedgerCapExceeded,
}

/// 1 座席のドメインレコード（`owner_id == 0` は所有者なし）。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeatRecord {
    pub seat_id: u64,
    pub face_price: u64,
    pub status: SeatStatus,
    pub owner_id: u64,
    pub paid_amount: u64,
    pub listed_price: u64,
}

/// リアルタイム監査レポート（フロント・バック・PBT で共通検証）。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LedgerAuditReport {
    pub total_seats: u64,
    pub available_count: u64,
    pub held_count: u64,
    pub issued_count: u64,
    pub listed_count: u64,
    pub checked_in_count: u64,
    pub refunded_count: u64,
    pub total_buyer_paid: u64,
    pub escrow_held: u64,
    pub active_seat_escrow_sum: u64,
    pub organizer_payable: u64,
    pub platform_fee_total: u64,
    pub seller_payout_total: u64,
    pub refunded_total: u64,
    pub seat_conservation_holds: bool,
    pub accounting_conservation_holds: bool,
    pub escrow_matches_seats: bool,
    pub js_safe_integer_holds: bool,
}

/// 仕様関数: 1 座席が現在エスクロー口座に留保している金額。
pub open spec fn seat_escrow_amount_spec(seat: SeatRecord) -> int {
    if is_escrow_active_spec(seat.status) {
        seat.paid_amount as int
    } else {
        0
    }
}

/// 仕様関数: 座席列のエスクロー留保額の総和（再帰定義）。
pub open spec fn sum_active_escrow_spec(seats: Seq<SeatRecord>) -> int
    decreases seats.len(),
{
    if seats.len() == 0 {
        0
    } else {
        sum_active_escrow_spec(seats.drop_last()) + seat_escrow_amount_spec(seats.last())
    }
}

/// 補題: 座席を 1 件追加したときのエスクロー総和の変化。
proof fn lemma_sum_escrow_push(seats: Seq<SeatRecord>, item: SeatRecord)
    ensures
        sum_active_escrow_spec(seats.push(item)) == sum_active_escrow_spec(seats)
            + seat_escrow_amount_spec(item),
{
    let pushed = seats.push(item);
    assert(pushed.drop_last() =~= seats);
    assert(pushed.last() == item);
}

/// 補題: インデックス `idx` の座席を更新したときのエスクロー総和の差分公式。
proof fn lemma_sum_escrow_update(seats: Seq<SeatRecord>, idx: int, new_item: SeatRecord)
    requires
        0 <= idx < seats.len(),
    ensures
        sum_active_escrow_spec(seats.update(idx, new_item)) == sum_active_escrow_spec(seats)
            - seat_escrow_amount_spec(seats[idx]) + seat_escrow_amount_spec(new_item),
    decreases seats.len(),
{
    let updated = seats.update(idx, new_item);
    if idx == seats.len() - 1 {
        assert(updated.drop_last() =~= seats.drop_last());
        assert(updated.last() == new_item);
        assert(seats.last() == seats[idx]);
    } else {
        assert(updated.drop_last() =~= seats.drop_last().update(idx, new_item));
        assert(updated.last() == seats.last());
        lemma_sum_escrow_update(seats.drop_last(), idx, new_item);
    }
}

/// 補題: 全座席の `paid_amount <= MAX_TICKET_PRICE` ならエスクロー総和は非負かつ上界を持つ。
proof fn lemma_sum_escrow_nonneg(seats: Seq<SeatRecord>)
    ensures
        sum_active_escrow_spec(seats) >= 0,
    decreases seats.len(),
{
    if seats.len() > 0 {
        lemma_sum_escrow_nonneg(seats.drop_last());
    }
}

/// 座席在庫＆エスクロー複式台帳（Verus により全操作で不変条件を無界証明）。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EscrowLedger {
    pub seats: Vec<SeatRecord>,
    pub total_buyer_paid: u64,
    pub escrow_held: u64,
    pub organizer_payable: u64,
    pub platform_fee_total: u64,
    pub seller_payout_total: u64,
    pub refunded_total: u64,
}

impl EscrowLedger {
    /// 台帳の核心不変条件（すべての公開操作の前後で必ず成り立つ）。
    pub open spec fn inv(&self) -> bool {
        &&& self.seats@.len() <= MAX_SEATS
        &&& self.total_buyer_paid <= MAX_LEDGER_TOTAL
        &&& MAX_LEDGER_TOTAL <= MAX_SAFE_JS_INT
        // 1. 複式会計保存則（1 円のズレもなし）
        &&& (self.escrow_held as int)
            + (self.organizer_payable as int)
            + (self.platform_fee_total as int)
            + (self.seller_payout_total as int)
            + (self.refunded_total as int)
            == (self.total_buyer_paid as int)
        // 2. エスクロー口座残高 == 有効発券・リセール中座席の原価合計
        &&& (self.escrow_held as int) == sum_active_escrow_spec(self.seats@)
        // 3. 各座席の整合性不変条件
        &&& forall|i: int| 0 <= i < self.seats@.len() ==> {
            let s = #[trigger] self.seats@[i];
            &&& s.face_price > 0
            &&& s.face_price <= MAX_TICKET_PRICE
            &&& s.paid_amount <= s.face_price
            &&& (s.status == SeatStatus::Available ==> (s.owner_id == 0 && s.paid_amount == 0 && s.listed_price == 0))
            &&& (s.status == SeatStatus::Held ==> (s.owner_id != 0 && s.paid_amount == 0 && s.listed_price == 0))
            &&& (s.status == SeatStatus::Issued ==> (s.owner_id != 0 && s.paid_amount == s.face_price && s.listed_price == 0))
            &&& (s.status == SeatStatus::ListedForResale ==> (s.owner_id != 0 && s.paid_amount == s.face_price && s.listed_price > 0 && s.listed_price <= s.face_price))
            &&& (s.status == SeatStatus::CheckedIn ==> (s.owner_id != 0 && s.listed_price == 0))
            &&& (s.status == SeatStatus::Refunded ==> (s.listed_price == 0))
        }
    }

    /// 2 つの台帳状態が完全一致すること（失敗時の不変性仕様用）。
    pub open spec fn same_state(&self, other: &Self) -> bool {
        &&& self.seats@ == other.seats@
        &&& self.total_buyer_paid == other.total_buyer_paid
        &&& self.escrow_held == other.escrow_held
        &&& self.organizer_payable == other.organizer_payable
        &&& self.platform_fee_total == other.platform_fee_total
        &&& self.seller_payout_total == other.seller_payout_total
        &&& self.refunded_total == other.refunded_total
    }

    /// 空の台帳を作成する。
    pub fn new() -> (res: Self)
        ensures
            res.inv(),
            res.seats@.len() == 0,
            res.total_buyer_paid == 0,
    {
        EscrowLedger {
            seats: Vec::new(),
            total_buyer_paid: 0,
            escrow_held: 0,
            organizer_payable: 0,
            platform_fee_total: 0,
            seller_payout_total: 0,
            refunded_total: 0,
        }
    }

    /// 新しい座席（Available）を台帳に登録する。
    pub fn add_seat(&mut self, seat_id: u64, face_price: u64) -> (res: Result<usize, LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            match res {
                Ok(idx) => {
                    idx == old(self).seats@.len()
                        && final(self).seats@.len() == old(self).seats@.len() + 1
                        && final(self).seats@[idx as int].status == SeatStatus::Available
                        && final(self).seats@[idx as int].face_price == face_price
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if self.seats.len() >= MAX_SEATS {
            return Err(LedgerError::SeatLimitReached);
        }
        if face_price == 0 || face_price > MAX_TICKET_PRICE {
            return Err(LedgerError::InvalidPrice);
        }
        let idx = self.seats.len();
        let seat = SeatRecord {
            seat_id,
            face_price,
            status: SeatStatus::Available,
            owner_id: 0,
            paid_amount: 0,
            listed_price: 0,
        };
        proof {
            lemma_sum_escrow_push(self.seats@, seat);
        }
        self.seats.push(seat);
        Ok(idx)
    }

    /// 空席を仮押さえ（Hold）する。
    pub fn hold_seat(&mut self, seat_idx: usize, buyer_id: u64) -> (res: Result<(), LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).seats@.len() == old(self).seats@.len(),
            final(self).total_buyer_paid == old(self).total_buyer_paid,
            match res {
                Ok(()) => {
                    seat_idx < final(self).seats@.len()
                        && final(self).seats@[seat_idx as int].status == SeatStatus::Held
                        && final(self).seats@[seat_idx as int].owner_id == buyer_id
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if seat_idx >= self.seats.len() {
            return Err(LedgerError::InvalidSeatIndex);
        }
        if buyer_id == 0 {
            return Err(LedgerError::InvalidActor);
        }
        let cur = self.seats[seat_idx];
        let role = resolve_ticket_role(cur.owner_id, buyer_id, false, false);
        let next = match authorize_ticket_action(cur.status, role, TicketAction::Hold) {
            Some(s) => s,
            None => return Err(LedgerError::UnauthorizedTransition),
        };
        let updated = SeatRecord {
            seat_id: cur.seat_id,
            face_price: cur.face_price,
            status: next,
            owner_id: buyer_id,
            paid_amount: 0,
            listed_price: 0,
        };
        proof {
            lemma_sum_escrow_update(self.seats@, seat_idx as int, updated);
        }
        self.seats.set(seat_idx, updated);
        Ok(())
    }

    /// 仮押さえを解放する（`is_system == true` で期限切れ解放、`false` で本人キャンセル）。
    pub fn release_hold(
        &mut self,
        seat_idx: usize,
        actor_id: u64,
        is_system: bool,
    ) -> (res: Result<(), LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).seats@.len() == old(self).seats@.len(),
            final(self).total_buyer_paid == old(self).total_buyer_paid,
            match res {
                Ok(()) => {
                    seat_idx < final(self).seats@.len()
                        && final(self).seats@[seat_idx as int].status == SeatStatus::Available
                        && final(self).seats@[seat_idx as int].owner_id == 0
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if seat_idx >= self.seats.len() {
            return Err(LedgerError::InvalidSeatIndex);
        }
        let cur = self.seats[seat_idx];
        let role = resolve_ticket_role(cur.owner_id, actor_id, false, is_system);
        let action = if is_system {
            TicketAction::ExpireHold
        } else {
            TicketAction::ReleaseHold
        };
        let next = match authorize_ticket_action(cur.status, role, action) {
            Some(s) => s,
            None => return Err(LedgerError::UnauthorizedTransition),
        };
        let updated = SeatRecord {
            seat_id: cur.seat_id,
            face_price: cur.face_price,
            status: next,
            owner_id: 0,
            paid_amount: 0,
            listed_price: 0,
        };
        proof {
            lemma_sum_escrow_update(self.seats@, seat_idx as int, updated);
        }
        self.seats.set(seat_idx, updated);
        Ok(())
    }

    /// 仮押さえ中チケットの決済を確定し発券する（原価をエスクロー口座へ計上）。
    pub fn confirm_purchase(
        &mut self,
        seat_idx: usize,
        buyer_id: u64,
    ) -> (res: Result<(), LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).seats@.len() == old(self).seats@.len(),
            match res {
                Ok(()) => {
                    seat_idx < final(self).seats@.len()
                        && final(self).seats@[seat_idx as int].status == SeatStatus::Issued
                        && final(self).seats@[seat_idx as int].owner_id == buyer_id
                        && final(self).escrow_held as int == old(self).escrow_held as int
                            + old(self).seats@[seat_idx as int].face_price as int
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if seat_idx >= self.seats.len() {
            return Err(LedgerError::InvalidSeatIndex);
        }
        if buyer_id == 0 {
            return Err(LedgerError::InvalidActor);
        }
        let cur = self.seats[seat_idx];
        let role = resolve_ticket_role(cur.owner_id, buyer_id, false, false);
        let next = match authorize_ticket_action(cur.status, role, TicketAction::ConfirmPurchase) {
            Some(s) => s,
            None => return Err(LedgerError::UnauthorizedTransition),
        };
        if self.total_buyer_paid > MAX_LEDGER_TOTAL - cur.face_price {
            return Err(LedgerError::LedgerCapExceeded);
        }
        let updated = SeatRecord {
            seat_id: cur.seat_id,
            face_price: cur.face_price,
            status: next,
            owner_id: cur.owner_id,
            paid_amount: cur.face_price,
            listed_price: 0,
        };
        proof {
            lemma_sum_escrow_update(self.seats@, seat_idx as int, updated);
        }
        self.seats.set(seat_idx, updated);
        self.total_buyer_paid = self.total_buyer_paid + cur.face_price;
        self.escrow_held = self.escrow_held + cur.face_price;
        Ok(())
    }

    /// 発券済みチケットを公式リセールへ出品する（定価上限＝ダフ屋禁止を強制）。
    pub fn list_for_resale(
        &mut self,
        seat_idx: usize,
        seller_id: u64,
        ask_price: u64,
    ) -> (res: Result<(), LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).seats@.len() == old(self).seats@.len(),
            final(self).escrow_held == old(self).escrow_held,
            match res {
                Ok(()) => {
                    seat_idx < final(self).seats@.len()
                        && final(self).seats@[seat_idx as int].status == SeatStatus::ListedForResale
                        && final(self).seats@[seat_idx as int].listed_price == ask_price
                        && ask_price <= old(self).seats@[seat_idx as int].face_price
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if seat_idx >= self.seats.len() {
            return Err(LedgerError::InvalidSeatIndex);
        }
        let cur = self.seats[seat_idx];
        let role = resolve_ticket_role(cur.owner_id, seller_id, false, false);
        let next = match authorize_ticket_action(cur.status, role, TicketAction::ListForResale) {
            Some(s) => s,
            None => return Err(LedgerError::UnauthorizedTransition),
        };
        match calculate_resale_settlement(cur.face_price, ask_price) {
            Ok(_) => {}
            Err(crate::pricing::PricingError::ExceedsFaceValue) => {
                return Err(LedgerError::ExceedsFaceValue);
            }
            Err(crate::pricing::PricingError::InvalidPrice) => {
                return Err(LedgerError::InvalidPrice);
            }
        }
        let updated = SeatRecord {
            seat_id: cur.seat_id,
            face_price: cur.face_price,
            status: next,
            owner_id: cur.owner_id,
            paid_amount: cur.paid_amount,
            listed_price: ask_price,
        };
        proof {
            lemma_sum_escrow_update(self.seats@, seat_idx as int, updated);
        }
        self.seats.set(seat_idx, updated);
        Ok(())
    }

    /// 公式リセール出品を取り消す（保有者本人のみ）。
    pub fn cancel_resale(
        &mut self,
        seat_idx: usize,
        seller_id: u64,
    ) -> (res: Result<(), LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).seats@.len() == old(self).seats@.len(),
            final(self).escrow_held == old(self).escrow_held,
            match res {
                Ok(()) => {
                    seat_idx < final(self).seats@.len()
                        && final(self).seats@[seat_idx as int].status == SeatStatus::Issued
                        && final(self).seats@[seat_idx as int].listed_price == 0
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if seat_idx >= self.seats.len() {
            return Err(LedgerError::InvalidSeatIndex);
        }
        let cur = self.seats[seat_idx];
        let role = resolve_ticket_role(cur.owner_id, seller_id, false, false);
        let next = match authorize_ticket_action(cur.status, role, TicketAction::CancelResale) {
            Some(s) => s,
            None => return Err(LedgerError::UnauthorizedTransition),
        };
        let updated = SeatRecord {
            seat_id: cur.seat_id,
            face_price: cur.face_price,
            status: next,
            owner_id: cur.owner_id,
            paid_amount: cur.paid_amount,
            listed_price: 0,
        };
        proof {
            lemma_sum_escrow_update(self.seats@, seat_idx as int, updated);
        }
        self.seats.set(seat_idx, updated);
        Ok(())
    }

    /// 公式リセールを購入・名義移転する（自己購入禁止・定価上限・手数料配分保存）。
    pub fn buy_resale(
        &mut self,
        seat_idx: usize,
        buyer_id: u64,
    ) -> (res: Result<(), LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).seats@.len() == old(self).seats@.len(),
            final(self).escrow_held == old(self).escrow_held,
            match res {
                Ok(()) => {
                    seat_idx < final(self).seats@.len()
                        && final(self).seats@[seat_idx as int].status == SeatStatus::Issued
                        && final(self).seats@[seat_idx as int].owner_id == buyer_id
                        && buyer_id != old(self).seats@[seat_idx as int].owner_id
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if seat_idx >= self.seats.len() {
            return Err(LedgerError::InvalidSeatIndex);
        }
        if buyer_id == 0 {
            return Err(LedgerError::InvalidActor);
        }
        let cur = self.seats[seat_idx];
        let role = resolve_ticket_role(cur.owner_id, buyer_id, false, false);
        let next = match authorize_ticket_action(cur.status, role, TicketAction::BuyResale) {
            Some(s) => s,
            None => return Err(LedgerError::UnauthorizedTransition),
        };
        let settlement = match calculate_resale_settlement(cur.face_price, cur.listed_price) {
            Ok(s) => s,
            Err(_) => return Err(LedgerError::InvalidPrice),
        };
        if self.total_buyer_paid > MAX_LEDGER_TOTAL - settlement.resale_price {
            return Err(LedgerError::LedgerCapExceeded);
        }
        let updated = SeatRecord {
            seat_id: cur.seat_id,
            face_price: cur.face_price,
            status: next,
            owner_id: buyer_id,
            paid_amount: cur.paid_amount,
            listed_price: 0,
        };
        proof {
            lemma_sum_escrow_update(self.seats@, seat_idx as int, updated);
        }
        self.seats.set(seat_idx, updated);
        self.total_buyer_paid = self.total_buyer_paid + settlement.resale_price;
        self.platform_fee_total = self.platform_fee_total + settlement.platform_fee;
        self.seller_payout_total = self.seller_payout_total + settlement.seller_payout;
        Ok(())
    }

    /// 主催者がチケットを入場済（CheckIn）にし、エスクロー留保額を主催者配分＋手数料へ確定計上する。
    pub fn check_in(&mut self, seat_idx: usize) -> (res: Result<(), LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).seats@.len() == old(self).seats@.len(),
            final(self).total_buyer_paid == old(self).total_buyer_paid,
            match res {
                Ok(()) => {
                    seat_idx < final(self).seats@.len()
                        && final(self).seats@[seat_idx as int].status == SeatStatus::CheckedIn
                        && final(self).escrow_held as int == old(self).escrow_held as int
                            - old(self).seats@[seat_idx as int].paid_amount as int
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if seat_idx >= self.seats.len() {
            return Err(LedgerError::InvalidSeatIndex);
        }
        let cur = self.seats[seat_idx];
        let next = match authorize_ticket_action(
            cur.status,
            TicketActorRole::Organizer,
            TicketAction::CheckIn,
        ) {
            Some(s) => s,
            None => return Err(LedgerError::UnauthorizedTransition),
        };
        let split = calculate_primary_split(cur.paid_amount);
        let updated = SeatRecord {
            seat_id: cur.seat_id,
            face_price: cur.face_price,
            status: next,
            owner_id: cur.owner_id,
            paid_amount: cur.paid_amount,
            listed_price: 0,
        };
        proof {
            lemma_sum_escrow_update(self.seats@, seat_idx as int, updated);
            lemma_sum_escrow_nonneg(self.seats@.update(seat_idx as int, updated));
        }
        self.seats.set(seat_idx, updated);
        self.escrow_held = self.escrow_held - cur.paid_amount;
        self.organizer_payable = self.organizer_payable + split.organizer_net;
        self.platform_fee_total = self.platform_fee_total + split.platform_fee;
        Ok(())
    }

    /// 主催者が発券済みチケットを返金・無効化する（エスクロー留保額から返金＋上限クランプ手数料）。
    pub fn refund(&mut self, seat_idx: usize) -> (res: Result<(), LedgerError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).seats@.len() == old(self).seats@.len(),
            final(self).total_buyer_paid == old(self).total_buyer_paid,
            match res {
                Ok(()) => {
                    seat_idx < final(self).seats@.len()
                        && final(self).seats@[seat_idx as int].status == SeatStatus::Refunded
                        && final(self).escrow_held as int == old(self).escrow_held as int
                            - old(self).seats@[seat_idx as int].paid_amount as int
                }
                Err(_) => final(self).same_state(old(self)),
            },
    {
        if seat_idx >= self.seats.len() {
            return Err(LedgerError::InvalidSeatIndex);
        }
        let cur = self.seats[seat_idx];
        let next = match authorize_ticket_action(
            cur.status,
            TicketActorRole::Organizer,
            TicketAction::Refund,
        ) {
            Some(s) => s,
            None => return Err(LedgerError::UnauthorizedTransition),
        };
        let split = calculate_refund_split(cur.paid_amount, REFUND_FEE_CAP);
        let updated = SeatRecord {
            seat_id: cur.seat_id,
            face_price: cur.face_price,
            status: next,
            owner_id: cur.owner_id,
            paid_amount: cur.paid_amount,
            listed_price: 0,
        };
        proof {
            lemma_sum_escrow_update(self.seats@, seat_idx as int, updated);
            lemma_sum_escrow_nonneg(self.seats@.update(seat_idx as int, updated));
        }
        self.seats.set(seat_idx, updated);
        self.escrow_held = self.escrow_held - cur.paid_amount;
        self.refunded_total = self.refunded_total + split.buyer_refund;
        self.platform_fee_total = self.platform_fee_total + split.retained_fee;
        Ok(())
    }

    /// リアルタイム監査レポートを生成する（`inv()` が成立すれば全チェックが true であることを証明）。
    pub fn audit(&self) -> (res: LedgerAuditReport)
        requires
            self.inv(),
        ensures
            res.seat_conservation_holds,
            res.accounting_conservation_holds,
            res.escrow_matches_seats,
            res.js_safe_integer_holds,
    {
        let mut available_count: u64 = 0;
        let mut held_count: u64 = 0;
        let mut issued_count: u64 = 0;
        let mut listed_count: u64 = 0;
        let mut checked_in_count: u64 = 0;
        let mut refunded_count: u64 = 0;
        let mut active_seat_escrow_sum: u64 = 0;

        let mut i: usize = 0;
        while i < self.seats.len()
            invariant
                self.inv(),
                0 <= i <= self.seats@.len(),
                available_count + held_count + issued_count + listed_count + checked_in_count
                    + refunded_count == i as u64,
                active_seat_escrow_sum as int == sum_active_escrow_spec(
                    self.seats@.subrange(0, i as int),
                ),
                active_seat_escrow_sum <= (i as u64) * MAX_TICKET_PRICE,
            decreases self.seats@.len() - i,
        {
            let s = self.seats[i];
            match s.status {
                SeatStatus::Available => available_count = available_count + 1,
                SeatStatus::Held => held_count = held_count + 1,
                SeatStatus::Issued => issued_count = issued_count + 1,
                SeatStatus::ListedForResale => listed_count = listed_count + 1,
                SeatStatus::CheckedIn => checked_in_count = checked_in_count + 1,
                SeatStatus::Refunded => refunded_count = refunded_count + 1,
            }
            if is_escrow_active(s.status) {
                active_seat_escrow_sum = active_seat_escrow_sum + s.paid_amount;
            }
            proof {
                let sub_next = self.seats@.subrange(0, (i + 1) as int);
                let sub_cur = self.seats@.subrange(0, i as int);
                assert(sub_next.drop_last() =~= sub_cur);
                assert(sub_next.last() == s);
            }
            i = i + 1;
        }
        proof {
            assert(self.seats@.subrange(0, self.seats@.len() as int) =~= self.seats@);
        }

        let total_seats = self.seats.len() as u64;
        let seat_sum = available_count + held_count + issued_count + listed_count
            + checked_in_count + refunded_count;
        let acct_sum = self.escrow_held + self.organizer_payable + self.platform_fee_total
            + self.seller_payout_total + self.refunded_total;

        LedgerAuditReport {
            total_seats,
            available_count,
            held_count,
            issued_count,
            listed_count,
            checked_in_count,
            refunded_count,
            total_buyer_paid: self.total_buyer_paid,
            escrow_held: self.escrow_held,
            active_seat_escrow_sum,
            organizer_payable: self.organizer_payable,
            platform_fee_total: self.platform_fee_total,
            seller_payout_total: self.seller_payout_total,
            refunded_total: self.refunded_total,
            seat_conservation_holds: seat_sum == total_seats,
            accounting_conservation_holds: acct_sum == self.total_buyer_paid,
            escrow_matches_seats: self.escrow_held == active_seat_escrow_sum,
            js_safe_integer_holds: self.total_buyer_paid <= MAX_SAFE_JS_INT,
        }
    }
}

} // verus!

#[cfg(not(verus_only))]
impl Default for EscrowLedger {
    fn default() -> Self {
        Self::new()
    }
}
