import type { ActorRole, BridgeOutcome, WorkflowAction, WorkspaceSnapshot } from "@app/shared";
import type { VerifiedCorePort } from "../ports/corePort.js";
import type { PersistedWorkspaceState, StateRepositoryPort } from "../ports/stateRepositoryPort.js";

const DEFAULT_QUOTA_LIMIT = 1_000;

/**
 * Hexagonal Domain Service (Inner Core).
 * Depends ONLY on Ports and `@app/shared` — zero HTTP, DB, Node, or Cloudflare imports.
 */
export class WorkspaceService {
  private readonly core: VerifiedCorePort;
  private readonly repo: StateRepositoryPort;

  constructor(core: VerifiedCorePort, repo: StateRepositoryPort) {
    this.core = core;
    this.repo = repo;
  }

  private replayAudit(state: PersistedWorkspaceState): WorkspaceSnapshot {
    const handle = this.core.createQuotaLedger(state.limit);
    try {
      if (state.used > 0) {
        handle.reserve(state.used);
      }
      return {
        status: state.status,
        audit: handle.audit(),
        appliedIdempotencyKeys: [...state.appliedIdempotencyKeys],
      };
    } finally {
      handle.free();
    }
  }

  getSnapshot(): WorkspaceSnapshot {
    return this.replayAudit(this.repo.load());
  }

  reset(limit = DEFAULT_QUOTA_LIMIT): WorkspaceSnapshot {
    return this.replayAudit(this.repo.reset(limit));
  }

  transition(role: ActorRole, action: WorkflowAction): BridgeOutcome<WorkspaceSnapshot> {
    const state = this.repo.load();
    const res = this.core.authorizeWorkflow(state.status, role, action);
    if (!res.ok) {
      return res;
    }
    const next: PersistedWorkspaceState = {
      ...state,
      status: res.value,
      appliedIdempotencyKeys: [...state.appliedIdempotencyKeys],
    };
    this.repo.save(next);
    return { ok: true, value: this.replayAudit(next) };
  }

  reserveQuota(amount: number, idempotencyKey: string): BridgeOutcome<WorkspaceSnapshot> {
    const state = this.repo.load();
    if (state.appliedIdempotencyKeys.includes(idempotencyKey)) {
      return { ok: true, value: this.replayAudit(state) };
    }
    if (state.status !== "Active") {
      return { ok: false, error: "WorkspaceNotActive" };
    }
    const handle = this.core.createQuotaLedger(state.limit);
    try {
      if (state.used > 0) {
        const initRes = handle.reserve(state.used);
        if (!initRes.ok) return initRes;
      }
      const res = handle.reserve(amount);
      if (!res.ok) return res;
      const audit = handle.audit();
      const next: PersistedWorkspaceState = {
        status: state.status,
        limit: audit.limit,
        used: audit.used,
        appliedIdempotencyKeys: [...state.appliedIdempotencyKeys, idempotencyKey],
      };
      this.repo.save(next);
      return {
        ok: true,
        value: {
          status: next.status,
          audit,
          appliedIdempotencyKeys: [...next.appliedIdempotencyKeys],
        },
      };
    } finally {
      handle.free();
    }
  }

  releaseQuota(amount: number, idempotencyKey: string): BridgeOutcome<WorkspaceSnapshot> {
    const state = this.repo.load();
    if (state.appliedIdempotencyKeys.includes(idempotencyKey)) {
      return { ok: true, value: this.replayAudit(state) };
    }
    if (state.status !== "Active") {
      return { ok: false, error: "WorkspaceNotActive" };
    }
    const handle = this.core.createQuotaLedger(state.limit);
    try {
      if (state.used > 0) {
        const initRes = handle.reserve(state.used);
        if (!initRes.ok) return initRes;
      }
      const res = handle.release(amount);
      if (!res.ok) return res;
      const audit = handle.audit();
      const next: PersistedWorkspaceState = {
        status: state.status,
        limit: audit.limit,
        used: audit.used,
        appliedIdempotencyKeys: [...state.appliedIdempotencyKeys, idempotencyKey],
      };
      this.repo.save(next);
      return {
        ok: true,
        value: {
          status: next.status,
          audit,
          appliedIdempotencyKeys: [...next.appliedIdempotencyKeys],
        },
      };
    } finally {
      handle.free();
    }
  }
}
