//! `wasm-bridge`: Verus 検証済み `verified-core` を TypeScript (ブラウザ / Node / Workers) へ
//! そのまま公開するための薄い FFI 境界。
//! 計算・状態遷移・権限ロジックをここに書くことは `xtask guard` により禁止されています。

use serde::Serialize;
use verified_core::{
    preview_primary_split_checked, preview_refund_checked, preview_resale_checked, EscrowLedger,
    LedgerError, PricingError,
};
use wasm_bindgen::prelude::*;

#[derive(Serialize)]
struct BridgeResult<T: Serialize> {
    ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<T>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

fn to_json<T: Serialize>(value: &T) -> String {
    match serde_json::to_string(value) {
        Ok(s) => s,
        Err(_) => String::from("{\"ok\":false,\"error\":\"SerializationError\"}"),
    }
}

fn wrap_ledger_res<T: Serialize>(res: Result<T, LedgerError>) -> String {
    match res {
        Ok(v) => to_json(&BridgeResult {
            ok: true,
            value: Some(v),
            error: None,
        }),
        Err(e) => to_json(&BridgeResult::<()> {
            ok: false,
            value: None,
            error: Some(format!("{e:?}")),
        }),
    }
}

fn wrap_pricing_res<T: Serialize>(res: Result<T, PricingError>) -> String {
    match res {
        Ok(v) => to_json(&BridgeResult {
            ok: true,
            value: Some(v),
            error: None,
        }),
        Err(e) => to_json(&BridgeResult::<()> {
            ok: false,
            value: None,
            error: Some(format!("{e:?}")),
        }),
    }
}

/// 一次販売の主催者配分・手数料プレビュー（u64 = JS BigInt 境界）。
#[wasm_bindgen]
pub fn preview_primary_split_json(face_price: u64) -> String {
    wrap_pricing_res(preview_primary_split_checked(face_price))
}

/// 公式リセールの定価上限チェック＆手数料配分プレビュー（u64 = JS BigInt 境界）。
#[wasm_bindgen]
pub fn preview_resale_json(face_price: u64, ask_price: u64) -> String {
    wrap_pricing_res(preview_resale_checked(face_price, ask_price))
}

/// 返金時の返金額・事務手数料クランププレビュー（u64 = JS BigInt 境界）。
#[wasm_bindgen]
pub fn preview_refund_json(paid_amount: u64) -> String {
    wrap_pricing_res(preview_refund_checked(paid_amount))
}

/// TS (Node/Workers/Browser) から直接操作する検証済み台帳ハンドル。
#[wasm_bindgen]
pub struct WasmEscrowLedger {
    inner: EscrowLedger,
}

#[wasm_bindgen]
impl WasmEscrowLedger {
    #[wasm_bindgen(constructor)]
    pub fn new() -> WasmEscrowLedger {
        WasmEscrowLedger {
            inner: EscrowLedger::new(),
        }
    }

    pub fn add_seat(&mut self, seat_id: u64, face_price: u64) -> String {
        wrap_ledger_res(self.inner.add_seat(seat_id, face_price))
    }

    pub fn hold_seat(&mut self, seat_idx: usize, buyer_id: u64) -> String {
        wrap_ledger_res(self.inner.hold_seat(seat_idx, buyer_id))
    }

    pub fn release_hold(&mut self, seat_idx: usize, actor_id: u64, is_system: bool) -> String {
        wrap_ledger_res(self.inner.release_hold(seat_idx, actor_id, is_system))
    }

    pub fn confirm_purchase(&mut self, seat_idx: usize, buyer_id: u64) -> String {
        wrap_ledger_res(self.inner.confirm_purchase(seat_idx, buyer_id))
    }

    pub fn list_for_resale(&mut self, seat_idx: usize, seller_id: u64, ask_price: u64) -> String {
        wrap_ledger_res(self.inner.list_for_resale(seat_idx, seller_id, ask_price))
    }

    pub fn cancel_resale(&mut self, seat_idx: usize, seller_id: u64) -> String {
        wrap_ledger_res(self.inner.cancel_resale(seat_idx, seller_id))
    }

    pub fn buy_resale(&mut self, seat_idx: usize, buyer_id: u64) -> String {
        wrap_ledger_res(self.inner.buy_resale(seat_idx, buyer_id))
    }

    pub fn check_in(&mut self, seat_idx: usize) -> String {
        wrap_ledger_res(self.inner.check_in(seat_idx))
    }

    pub fn refund(&mut self, seat_idx: usize) -> String {
        wrap_ledger_res(self.inner.refund(seat_idx))
    }

    pub fn snapshot_json(&self) -> String {
        to_json(&self.inner)
    }

    pub fn audit_json(&self) -> String {
        to_json(&self.inner.audit())
    }
}

impl Default for WasmEscrowLedger {
    fn default() -> Self {
        Self::new()
    }
}
