import type { ItemStatus } from "@app/shared";

export interface PersistedWorkspaceState {
  status: ItemStatus;
  limit: number;
  used: number;
  appliedIdempotencyKeys: string[];
}

/** Secondary Port: State & idempotency persistence (InMemory / D1 / PostgreSQL / DO). */
export interface StateRepositoryPort {
  load(): PersistedWorkspaceState;
  save(state: PersistedWorkspaceState): void;
  reset(initialLimit: number): PersistedWorkspaceState;
}
