import type {
  AtomicUpdateOutcome,
  PersistedWorkspaceState,
  StateRepositoryPort,
} from "../../ports/stateRepositoryPort.js";

/**
 * Secondary Adapter: In-memory async repository with promise-chain serialization.
 * Mirrors PostgreSQL row locks / Cloudflare Durable Object single-thread semantics
 * so concurrent requests cannot interleave read-modify-write transitions.
 */
export class InMemoryStateRepository implements StateRepositoryPort {
  private state: PersistedWorkspaceState;
  private lockChain: Promise<unknown> = Promise.resolve();

  constructor(initialLimit = 1_000) {
    this.state = {
      status: "Draft",
      limit: initialLimit,
      used: 0,
      appliedIdempotencyKeys: [],
    };
  }

  private cloneState(): PersistedWorkspaceState {
    return {
      ...this.state,
      appliedIdempotencyKeys: [...this.state.appliedIdempotencyKeys],
    };
  }

  async load(): Promise<PersistedWorkspaceState> {
    await this.lockChain;
    return this.cloneState();
  }

  async runAtomic<T>(
    updater: (
      current: PersistedWorkspaceState,
    ) => AtomicUpdateOutcome<T> | Promise<AtomicUpdateOutcome<T>>,
  ): Promise<T> {
    const run = this.lockChain.then(async () => {
      const outcome = await updater(this.cloneState());
      if (outcome.nextState !== undefined) {
        this.state = {
          ...outcome.nextState,
          appliedIdempotencyKeys: [...outcome.nextState.appliedIdempotencyKeys],
        };
      }
      return outcome.result;
    });
    this.lockChain = run.then(
      () => undefined,
      () => undefined,
    );
    return run;
  }

  async reset(initialLimit: number): Promise<PersistedWorkspaceState> {
    return this.runAtomic(() => {
      const next: PersistedWorkspaceState = {
        status: "Draft",
        limit: initialLimit,
        used: 0,
        appliedIdempotencyKeys: [],
      };
      return { nextState: next, result: next };
    });
  }
}
