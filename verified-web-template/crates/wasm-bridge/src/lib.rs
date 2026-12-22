//! Thin WASM FFI bridge over `verified-core`.
//! Domain logic is forbidden here and enforced by `xtask guard`.

use serde::Serialize;
use verified_core::{
    authorize_workflow, preview_reserve_safe, ActorRole, ItemStatus, QuotaError, QuotaLedger,
    WorkflowAction,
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

fn wrap_quota<T: Serialize>(res: Result<T, QuotaError>) -> String {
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

#[wasm_bindgen]
pub fn preview_reserve_json(remaining: u64, amount: u64) -> String {
    wrap_quota(preview_reserve_safe(remaining, amount))
}

#[wasm_bindgen]
pub fn authorize_workflow_json(status_json: &str, role_json: &str, action_json: &str) -> String {
    let status: ItemStatus = match serde_json::from_str(status_json) {
        Ok(v) => v,
        Err(_) => {
            return to_json(&BridgeResult::<()> {
                ok: false,
                value: None,
                error: Some(String::from("InvalidStatus")),
            });
        }
    };
    let role: ActorRole = match serde_json::from_str(role_json) {
        Ok(v) => v,
        Err(_) => {
            return to_json(&BridgeResult::<()> {
                ok: false,
                value: None,
                error: Some(String::from("InvalidRole")),
            });
        }
    };
    let action: WorkflowAction = match serde_json::from_str(action_json) {
        Ok(v) => v,
        Err(_) => {
            return to_json(&BridgeResult::<()> {
                ok: false,
                value: None,
                error: Some(String::from("InvalidAction")),
            });
        }
    };

    match authorize_workflow(status, role, action) {
        Some(next) => to_json(&BridgeResult {
            ok: true,
            value: Some(next),
            error: None,
        }),
        None => to_json(&BridgeResult::<()> {
            ok: false,
            value: None,
            error: Some(String::from("UnauthorizedTransition")),
        }),
    }
}

#[wasm_bindgen]
pub struct WasmQuotaLedger {
    inner: QuotaLedger,
}

#[wasm_bindgen]
impl WasmQuotaLedger {
    #[wasm_bindgen(constructor)]
    pub fn new(limit: u64) -> Result<WasmQuotaLedger, JsValue> {
        match QuotaLedger::try_new(limit) {
            Ok(inner) => Ok(WasmQuotaLedger { inner }),
            Err(e) => Err(JsValue::from_str(&format!("{e:?}"))),
        }
    }

    pub fn reserve(&mut self, amount: u64) -> String {
        wrap_quota(self.inner.reserve(amount))
    }

    pub fn release(&mut self, amount: u64) -> String {
        wrap_quota(self.inner.release(amount))
    }

    pub fn audit_json(&self) -> String {
        to_json(&self.inner.audit())
    }
}
