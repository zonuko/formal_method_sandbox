import type { ActorRole, BridgeOutcome, ItemStatus, QuotaAudit, WorkflowAction } from "@app/shared";

/** Secondary Port: Verified Core (WASM) execution contract. */
export interface VerifiedCorePort {
  authorizeWorkflow(
    status: ItemStatus,
    role: ActorRole,
    action: WorkflowAction,
  ): BridgeOutcome<ItemStatus>;
  createQuotaLedger(limit: number): {
    reserve(amount: number): BridgeOutcome<null>;
    release(amount: number): BridgeOutcome<null>;
    audit(): QuotaAudit;
    free(): void;
  };
}
