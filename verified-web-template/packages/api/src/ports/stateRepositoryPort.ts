import type { ItemStatus } from "@app/shared";

export interface PersistedWorkspaceState {
  status: ItemStatus;
  limit: number;
  used: number;
  appliedIdempotencyKeys: string[];
}

export interface AtomicUpdateOutcome<T> {
  nextState?: PersistedWorkspaceState;
  result: T;
}

/**
 * Secondary Port: Async & Atomic State + Idempotency Persistence.
 *
 * - Container / PostgreSQL adapter: implement `runAtomic` with `BEGIN ... SELECT FOR UPDATE ... COMMIT`.
 * - Cloudflare Durable Objects adapter: implement `runAtomic` inside `storage.transaction` / single-threaded DO.
 * - InMemory adapter: serialize via promise queue to prevent async interleaving bugs.
 */
export interface StateRepositoryPort {
  load(): Promise<PersistedWorkspaceState>;
  runAtomic<T>(
    updater: (
      current: PersistedWorkspaceState,
    ) => AtomicUpdateOutcome<T> | Promise<AtomicUpdateOutcome<T>>,
  ): Promise<T>;
  reset(initialLimit: number): Promise<PersistedWorkspaceState>;
}
