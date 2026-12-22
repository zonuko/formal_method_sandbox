import type {
  PersistedWorkspaceState,
  StateRepositoryPort,
} from "../../ports/stateRepositoryPort.js";

/** Secondary Adapter: In-memory persistence for local dev, unit/PBT tests, and demo mode. */
export class InMemoryStateRepository implements StateRepositoryPort {
  private state: PersistedWorkspaceState;

  constructor(initialLimit = 1_000) {
    this.state = {
      status: "Draft",
      limit: initialLimit,
      used: 0,
      appliedIdempotencyKeys: [],
    };
  }

  load(): PersistedWorkspaceState {
    return {
      ...this.state,
      appliedIdempotencyKeys: [...this.state.appliedIdempotencyKeys],
    };
  }

  save(next: PersistedWorkspaceState): void {
    this.state = {
      ...next,
      appliedIdempotencyKeys: [...next.appliedIdempotencyKeys],
    };
  }

  reset(initialLimit: number): PersistedWorkspaceState {
    this.state = {
      status: "Draft",
      limit: initialLimit,
      used: 0,
      appliedIdempotencyKeys: [],
    };
    return this.load();
  }
}
