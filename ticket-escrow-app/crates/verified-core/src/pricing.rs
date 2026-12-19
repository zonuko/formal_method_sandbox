use vstd::prelude::*;

verus! {

/// 1 チケットあたりの最大定価（1,000 万円）。
/// `MAX_TICKET_PRICE * BPS_DENOM` が u64 で絶対にオーバーフローせず、
/// かつ JS `Number.MAX_SAFE_INTEGER` (2^53 - 1) 内に余裕で収まる上限。
pub const MAX_TICKET_PRICE: u64 = 10_000_000;

/// JS Number.MAX_SAFE_INTEGER（TS ⇔ WASM 境界の安全上限）。
pub const MAX_SAFE_JS_INT: u64 = 9_007_199_254_740_991;

/// ベーシスポイント分母（10,000 = 100.00%）。
pub const BPS_DENOM: u64 = 10_000;

/// 一次販売プラットフォーム手数料率（10% = 1,000 bps）。
pub const PRIMARY_FEE_BPS: u64 = 1_000;

/// 公式リセール手数料率（5% = 500 bps）。
pub const RESALE_FEE_BPS: u64 = 500;

/// 返金事務手数料の上限（500 円。支払額を超える場合は支払額でクランプ）。
pub const REFUND_FEE_CAP: u64 = 500;

/// 価格・手数料計算エラー。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PricingError {
    InvalidPrice,
    ExceedsFaceValue,
}

/// 一次販売（チェックイン確定時）の精算内訳。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrimarySplit {
    pub face_price: u64,
    pub platform_fee: u64,
    pub organizer_net: u64,
}

/// 公式リセール成立時の精算内訳。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResaleSettlement {
    pub face_price: u64,
    pub resale_price: u64,
    pub platform_fee: u64,
    pub seller_payout: u64,
}

/// 返金時の精算内訳。
#[cfg_attr(not(verus_only), derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RefundSplit {
    pub paid_amount: u64,
    pub buyer_refund: u64,
    pub retained_fee: u64,
}

/// 一次販売の手数料・主催者配分を計算する（端数切り捨て、1 円の誤差もなし）。
pub fn calculate_primary_split(face_price: u64) -> (res: PrimarySplit)
    requires
        face_price <= MAX_TICKET_PRICE,
    ensures
        res.face_price == face_price,
        res.platform_fee as int + res.organizer_net as int == face_price as int,
        res.platform_fee as int == ((face_price as int) * (PRIMARY_FEE_BPS as int)) / (BPS_DENOM as int),
        res.organizer_net <= face_price,
{
    let platform_fee = (face_price * PRIMARY_FEE_BPS) / BPS_DENOM;
    let organizer_net = face_price - platform_fee;
    PrimarySplit {
        face_price,
        platform_fee,
        organizer_net,
    }
}

/// 公式リセールの価格検証（定価上限＝ダフ屋禁止）と手数料配分計算。
pub fn calculate_resale_settlement(
    face_price: u64,
    ask_price: u64,
) -> (res: Result<ResaleSettlement, PricingError>)
    requires
        face_price <= MAX_TICKET_PRICE,
    ensures
        face_price == 0 ==> res == Err::<ResaleSettlement, PricingError>(PricingError::InvalidPrice),
        (face_price > 0 && ask_price == 0) ==> res == Err::<ResaleSettlement, PricingError>(
            PricingError::InvalidPrice,
        ),
        (face_price > 0 && ask_price > face_price) ==> res == Err::<ResaleSettlement, PricingError>(
            PricingError::ExceedsFaceValue,
        ),
        match res {
            Ok(s) => {
                s.face_price == face_price
                    && s.resale_price == ask_price
                    && s.resale_price > 0
                    && s.resale_price <= face_price
                    && s.platform_fee as int + s.seller_payout as int == s.resale_price as int
            }
            Err(_) => true,
        },
{
    if face_price == 0 || ask_price == 0 {
        return Err(PricingError::InvalidPrice);
    }
    if ask_price > face_price {
        return Err(PricingError::ExceedsFaceValue);
    }
    let platform_fee = (ask_price * RESALE_FEE_BPS) / BPS_DENOM;
    let seller_payout = ask_price - platform_fee;
    Ok(ResaleSettlement {
        face_price,
        resale_price: ask_price,
        platform_fee,
        seller_payout,
    })
}

/// 返金時の返金額・事務手数料（上限クランプ付き）を計算する。
pub fn calculate_refund_split(paid_amount: u64, fee_cap: u64) -> (res: RefundSplit)
    requires
        paid_amount <= MAX_TICKET_PRICE,
    ensures
        res.paid_amount == paid_amount,
        res.buyer_refund as int + res.retained_fee as int == paid_amount as int,
        res.retained_fee <= fee_cap,
        res.retained_fee <= paid_amount,
{
    let retained_fee = if paid_amount < fee_cap { paid_amount } else { fee_cap };
    let buyer_refund = paid_amount - retained_fee;
    RefundSplit {
        paid_amount,
        buyer_refund,
        retained_fee,
    }
}

} // verus!
