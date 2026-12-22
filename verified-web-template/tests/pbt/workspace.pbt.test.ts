import fc from "fast-check";
import { describe, expect, it } from "vitest";
import { InMemoryStateRepository } from "../../packages/api/src/adapters/secondary/inMemoryStateRepository.js";
import { loadNodeVerifiedCore } from "../../packages/api/src/adapters/secondary/nodeWasmCoreAdapter.js";
import { WorkspaceService } from "../../packages/api/src/domain/workspaceService.js";

type Op =
  | { kind: "transition"; role: "Owner" | "Admin" | "Outsider"; action: "Publish" | "Archive" }
  | { kind: "reserve"; amount: number; key: string }
  | { kind: "release"; amount: number; key: string };

const opArb: fc.Arbitrary<Op> = fc.oneof(
  fc.record({
    kind: fc.constant("transition" as const),
    role: fc.constantFrom("Owner" as const, "Admin" as const, "Outsider" as const),
    action: fc.constantFrom("Publish" as const, "Archive" as const),
  }),
  fc.record({
    kind: fc.constant("reserve" as const),
    amount: fc.integer({ min: 1, max: 1_200 }),
    key: fc.constantFrom("k1", "k2", "k3", "k4", "k5"),
  }),
  fc.record({
    kind: fc.constant("release" as const),
    amount: fc.integer({ min: 1, max: 1_200 }),
    key: fc.constantFrom("k1", "k2", "k3", "k4", "k5"),
  }),
);

describe("L4b Stateful PBT: WorkspaceService + Idempotency + Verified WASM Core", () => {
  it("always preserves quota conservation, terminal archival, and idempotency", async () => {
    const core = await loadNodeVerifiedCore();

    fc.assert(
      fc.property(fc.array(opArb, { minLength: 1, maxLength: 40 }), (ops) => {
        const service = new WorkspaceService(core, new InMemoryStateRepository(1_000));
        let archived = false;

        for (const op of ops) {
          const before = service.getSnapshot();
          if (op.kind === "transition") {
            service.transition(op.role, op.action);
          } else if (op.kind === "reserve") {
            const wasApplied = before.appliedIdempotencyKeys.includes(op.key);
            service.reserveQuota(op.amount, op.key);
            if (wasApplied) {
              expect(service.getSnapshot().audit.used).toBe(before.audit.used);
            }
          } else {
            const wasApplied = before.appliedIdempotencyKeys.includes(op.key);
            service.releaseQuota(op.amount, op.key);
            if (wasApplied) {
              expect(service.getSnapshot().audit.used).toBe(before.audit.used);
            }
          }

          const after = service.getSnapshot();
          expect(after.audit.conservation_holds).toBe(true);
          expect(after.audit.js_safe_integer_holds).toBe(true);
          expect(after.audit.used + after.audit.remaining).toBe(after.audit.limit);

          if (archived) {
            expect(after.status).toBe("Archived");
            expect(after.audit.used).toBe(before.audit.used);
          }
          if (after.status === "Archived") {
            archived = true;
          }
        }
      }),
      { numRuns: 80 },
    );
  });
});
