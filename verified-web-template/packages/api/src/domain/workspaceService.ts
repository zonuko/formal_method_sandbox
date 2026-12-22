import type {
  ActorRole,
  BridgeOutcome,
  QuotaAudit,
  WorkflowAction,
  WorkspaceSnapshot,
} from "@app/shared";
import type { AuditObserverPort } from "../ports/auditObserverPort.js";
import type { VerifiedCorePort } from "../ports/corePort.js";
import type { PersistedWorkspaceState, StateRepositoryPort } from "../ports/stateRepositoryPort.js";

const DEFAULT_QUOTA_LIMIT = 1_000;

/**
 * Hexagonal Domain Service (Inner Core).
 * Depends ONLY on Ports and `@app/shared` — zero HTTP, DB, Node, or Cloudflare imports.
 * All mutations run inside `repo.runAtomic(...)` so PostgreSQL transactions and
 * Cloudflare Durable Objects can both guarantee exclusive execution.
 */
export class WorkspaceService {
  private readonly core: VerifiedCorePort;
  private readonly repo: StateRepositoryPort;
  private readonly observer: AuditObserverPort | undefined;

  constructor(core: VerifiedCorePort, repo: StateRepositoryPort, observer?: AuditObserverPort) {
    this.core = core;
    this.repo = repo;
    this.observer = observer;
  }

  private checkRuntimeInvariants(operation: string, audit: QuotaAudit): void {
    if (!audit.conservation_holds || !audit.js_safe_integer_holds) {
      this.observer?.onInvariantViolation({
        operation,
        audit,
        timestampIso: new Date().toISOString(),
      });
    }
  }

  private replayAudit(operation: string, state: PersistedWorkspaceState): WorkspaceSnapshot {
    const handle = this.core.createQuotaLedger(state.limit);
    try {
      if (state.used > 0) {
        handle.reserve(state.used);
      }
      const audit = handle.audit();
      this.checkRuntimeInvariants(operation, audit);
      return {
        status: state.status,
        audit,
        appliedIdempotencyKeys: [...state.appliedIdempotencyKeys],
      };
    } finally {
      handle.free();
    }
  }

  async getSnapshot(): Promise<WorkspaceSnapshot> {
    const state = await this.repo.load();
    return this.replayAudit("getSnapshot", state);
  }

  async reset(limit = DEFAULT_QUOTA_LIMIT): Promise<WorkspaceSnapshot> {
    const state = await this.repo.reset(limit);
    return this.replayAudit("reset", state);
  }

  async transition(
    role: ActorRole,
    action: WorkflowAction,
  ): Promise<BridgeOutcome<WorkspaceSnapshot>> {
    return this.repo.runAtomic<BridgeOutcome<WorkspaceSnapshot>>((state) => {
      const res = this.core.authorizeWorkflow(state.status, role, action);
      if (!res.ok) {
        return { result: res };
      }
      const next: PersistedWorkspaceState = {
        ...state,
        status: res.value,
        appliedIdempotencyKeys: [...state.appliedIdempotencyKeys],
      };
      return {
        nextState: next,
        result: { ok: true, value: this.replayAudit("transition", next) },
      };
    });
  }

  async reserveQuota(
    amount: number,
    idempotencyKey: string,
  ): Promise<BridgeOutcome<WorkspaceSnapshot>> {
    return this.repo.runAtomic<BridgeOutcome<WorkspaceSnapshot>>((state) => {
      if (state.appliedIdempotencyKeys.includes(idempotencyKey)) {
        return { result: { ok: true, value: this.replayAudit("reserveQuota:idempotent", state) } };
      }
      if (state.status !== "Active") {
        return { result: { ok: false, error: "WorkspaceNotActive" } };
      }
      const handle = this.core.createQuotaLedger(state.limit);
      try {
        if (state.used > 0) {
          const initRes = handle.reserve(state.used);
          if (!initRes.ok) return { result: initRes };
        }
        const res = handle.reserve(amount);
        if (!res.ok) return { result: res };
        const audit = handle.audit();
        this.checkRuntimeInvariants("reserveQuota", audit);
        const next: PersistedWorkspaceState = {
          status: state.status,
          limit: audit.limit,
          used: audit.used,
          appliedIdempotencyKeys: [...state.appliedIdempotencyKeys, idempotencyKey],
        };
        return {
          nextState: next,
          result: {
            ok: true,
            value: {
              status: next.status,
              audit,
              appliedIdempotencyKeys: [...next.appliedIdempotencyKeys],
            },
          },
        };
      } finally {
        handle.free();
      }
    });
  }

  async releaseQuota(
    amount: number,
    idempotencyKey: string,
  ): Promise<BridgeOutcome<WorkspaceSnapshot>> {
    return this.repo.runAtomic<BridgeOutcome<WorkspaceSnapshot>>((state) => {
      if (state.appliedIdempotencyKeys.includes(idempotencyKey)) {
        return { result: { ok: true, value: this.replayAudit("releaseQuota:idempotent", state) } };
      }
      if (state.status !== "Active") {
        return { result: { ok: false, error: "WorkspaceNotActive" } };
      }
      const handle = this.core.createQuotaLedger(state.limit);
      try {
        if (state.used > 0) {
          const initRes = handle.reserve(state.used);
          if (!initRes.ok) return { result: initRes };
        }
        const res = handle.release(amount);
        if (!res.ok) return { result: res };
        const audit = handle.audit();
        this.checkRuntimeInvariants("releaseQuota", audit);
        const next: PersistedWorkspaceState = {
          status: state.status,
          limit: audit.limit,
          used: audit.used,
          appliedIdempotencyKeys: [...state.appliedIdempotencyKeys, idempotencyKey],
        };
        return {
          nextState: next,
          result: {
            ok: true,
            value: {
              status: next.status,
              audit,
              appliedIdempotencyKeys: [...next.appliedIdempotencyKeys],
            },
          },
        };
      } finally {
        handle.free();
      }
    });
  }
}
