//! `verified-core`: イベント座席予約・公式リセール・エスクロー複式台帳の Verus 検証済みコア。
//!
//! 同一の Rust ソースコードが変換・手書き移植（Extraction）を一切介さず、以下 3 箇所で使われます:
//! 1. Verus (Z3 SMT ソルバ) による無界数学証明 (`cargo-verus verify -p verified-core`)
//! 2. `wasm-bridge` → `@ticket-escrow/core-wasm` として Node / Hono バックエンドで実行
//! 3. 同一の `@ticket-escrow/core-wasm` としてブラウザ React UI で実行（定価上限・手数料即時プレビュー）

pub mod escrow_ledger;
pub mod pricing;
pub mod ticket_state;

pub use escrow_ledger::{
    EscrowLedger, LedgerAuditReport, LedgerError, SeatRecord, MAX_LEDGER_TOTAL, MAX_SEATS,
};
pub use pricing::{
    calculate_primary_split, calculate_refund_split, calculate_resale_settlement, PricingError,
    PrimarySplit, RefundSplit, ResaleSettlement, BPS_DENOM, MAX_SAFE_JS_INT, MAX_TICKET_PRICE,
    PRIMARY_FEE_BPS, REFUND_FEE_CAP, RESALE_FEE_BPS,
};
pub use ticket_state::{
    authorize_ticket_action, is_escrow_active, is_terminal_seat, resolve_ticket_role, SeatStatus,
    TicketAction, TicketActorRole,
};

/// 境界バリデーション付き一次販売内訳プレビュー（TS / WASM 境界用）。
pub fn preview_primary_split_checked(face_price: u64) -> Result<PrimarySplit, PricingError> {
    if face_price == 0 || face_price > MAX_TICKET_PRICE {
        return Err(PricingError::InvalidPrice);
    }
    Ok(calculate_primary_split(face_price))
}

/// 境界バリデーション付きリセール精算プレビュー（TS / WASM 境界用）。
pub fn preview_resale_checked(
    face_price: u64,
    ask_price: u64,
) -> Result<ResaleSettlement, PricingError> {
    if face_price == 0 || face_price > MAX_TICKET_PRICE {
        return Err(PricingError::InvalidPrice);
    }
    calculate_resale_settlement(face_price, ask_price)
}

/// 境界バリデーション付き返金内訳プレビュー（TS / WASM 境界用）。
pub fn preview_refund_checked(paid_amount: u64) -> Result<RefundSplit, PricingError> {
    if paid_amount > MAX_TICKET_PRICE {
        return Err(PricingError::InvalidPrice);
    }
    Ok(calculate_refund_split(paid_amount, REFUND_FEE_CAP))
}

#[cfg(all(test, not(verus_only)))]
mod tests {
    use super::*;

    /// Golden Example 1: 一次購入 → 公式リセール → 入場確定の代表シナリオ（仕様バグ検知用）
    #[test]
    fn golden_primary_resale_and_checkin() {
        let mut ledger = EscrowLedger::new();
        let s0 = match ledger.add_seat(101, 10_000) {
            Ok(i) => i,
            Err(_) => {
                assert_eq!(1, 0);
                return;
            }
        };

        // ユーザー 10 が仮押さえ → 決済確定（10,000 円がエスクロー留保）
        assert_eq!(ledger.hold_seat(s0, 10), Ok(()));
        assert_eq!(ledger.confirm_purchase(s0, 10), Ok(()));
        assert_eq!(ledger.escrow_held, 10_000);
        assert_eq!(ledger.total_buyer_paid, 10_000);

        // ダフ屋価格（10,001 円）での出品は拒否される
        assert_eq!(
            ledger.list_for_resale(s0, 10, 10_001),
            Err(LedgerError::ExceedsFaceValue)
        );
        // 定価以下（9,000 円）での出品は許可
        assert_eq!(ledger.list_for_resale(s0, 10, 9_000), Ok(()));
        // 出品者の自己購入は拒否
        assert_eq!(
            ledger.buy_resale(s0, 10),
            Err(LedgerError::UnauthorizedTransition)
        );
        // 出品中のまま入場は拒否
        assert_eq!(
            ledger.check_in(s0),
            Err(LedgerError::UnauthorizedTransition)
        );

        // ユーザー 20 がリセール購入（5% = 450 円手数料、8,550 円売主払出）
        assert_eq!(ledger.buy_resale(s0, 20), Ok(()));
        assert_eq!(ledger.escrow_held, 10_000);
        assert_eq!(ledger.platform_fee_total, 450);
        assert_eq!(ledger.seller_payout_total, 8_550);
        assert_eq!(ledger.total_buyer_paid, 19_000);

        // 主催者がチェックイン（エスクロー 10,000 円 → 主催者 9,000 円 + 手数料 1,000 円）
        assert_eq!(ledger.check_in(s0), Ok(()));
        assert_eq!(ledger.escrow_held, 0);
        assert_eq!(ledger.organizer_payable, 9_000);
        assert_eq!(ledger.platform_fee_total, 1_450);

        // 終端状態（CheckedIn）からの再入場・返金は禁止
        assert_eq!(
            ledger.check_in(s0),
            Err(LedgerError::UnauthorizedTransition)
        );
        assert_eq!(ledger.refund(s0), Err(LedgerError::UnauthorizedTransition));

        let audit = ledger.audit();
        assert!(audit.seat_conservation_holds);
        assert!(audit.accounting_conservation_holds);
        assert!(audit.escrow_matches_seats);
        assert!(audit.js_safe_integer_holds);
    }

    /// Golden Example 2: 仮押さえ期限切れ解放 & 返金事務手数料の上限クランプ
    #[test]
    fn golden_expire_hold_and_small_price_refund_clamp() {
        let mut ledger = EscrowLedger::new();
        let s0 = match ledger.add_seat(201, 300) {
            Ok(i) => i,
            Err(_) => {
                assert_eq!(1, 0);
                return;
            }
        };

        assert_eq!(ledger.hold_seat(s0, 11), Ok(()));
        // 他人（ユーザー 12）は仮押さえを解放できない
        assert_eq!(
            ledger.release_hold(s0, 12, false),
            Err(LedgerError::UnauthorizedTransition)
        );
        // システムによる期限切れ解放は成功し、別ユーザーが再仮押さえ・購入可能
        assert_eq!(ledger.release_hold(s0, 0, true), Ok(()));
        assert_eq!(ledger.hold_seat(s0, 12), Ok(()));
        assert_eq!(ledger.confirm_purchase(s0, 12), Ok(()));

        // 300 円のチケット返金は事務手数料上限 500 円を 300 円にクランプ（マイナスにならない）
        assert_eq!(ledger.refund(s0), Ok(()));
        assert_eq!(ledger.refunded_total, 0);
        assert_eq!(ledger.platform_fee_total, 300);
        assert_eq!(ledger.escrow_held, 0);
        // 二重返金禁止
        assert_eq!(ledger.refund(s0), Err(LedgerError::UnauthorizedTransition));

        let audit = ledger.audit();
        assert!(audit.seat_conservation_holds);
        assert!(audit.accounting_conservation_holds);
        assert!(audit.escrow_matches_seats);
    }
}
