//! `verified-core`: Minimal generic Verus-verified domain kernel.
//! Replace `workflow` and `quota_ledger` with your application's critical invariants.

pub mod quota_ledger;
pub mod workflow;

pub use quota_ledger::{
    preview_reserve_checked, QuotaAudit, QuotaError, QuotaLedger, MAX_QUOTA_LIMIT, MAX_SAFE_JS_INT,
};
pub use workflow::{
    authorize_workflow, is_terminal_status, ActorRole, ItemStatus, WorkflowAction,
};

/// Boundary-checked preview helper for TS / WASM callers.
pub fn preview_reserve_safe(remaining: u64, amount: u64) -> Result<u64, QuotaError> {
    if remaining > MAX_QUOTA_LIMIT {
        return Err(QuotaError::LimitExceeded);
    }
    preview_reserve_checked(remaining, amount)
}

#[cfg(all(test, not(verus_only)))]
mod tests {
    use super::*;

    #[test]
    fn golden_workflow_and_quota_invariants() {
        assert_eq!(
            authorize_workflow(ItemStatus::Draft, ActorRole::Owner, WorkflowAction::Publish),
            Some(ItemStatus::Active)
        );
        assert_eq!(
            authorize_workflow(ItemStatus::Draft, ActorRole::Outsider, WorkflowAction::Publish),
            None
        );
        assert_eq!(
            authorize_workflow(ItemStatus::Active, ActorRole::Admin, WorkflowAction::Archive),
            Some(ItemStatus::Archived)
        );
        assert_eq!(
            authorize_workflow(ItemStatus::Archived, ActorRole::Admin, WorkflowAction::Publish),
            None
        );

        let mut ledger = match QuotaLedger::try_new(1_000) {
            Ok(l) => l,
            Err(_) => {
                assert_eq!(1, 0);
                return;
            }
        };
        assert_eq!(ledger.reserve(350), Ok(()));
        assert_eq!(ledger.reserve(700), Err(QuotaError::InsufficientRemaining));
        assert_eq!(ledger.release(150), Ok(()));
        assert_eq!(ledger.used, 200);
        assert_eq!(ledger.remaining, 800);

        let audit = ledger.audit();
        assert!(audit.conservation_holds);
        assert!(audit.js_safe_integer_holds);
    }
}
