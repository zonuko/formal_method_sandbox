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

describe("L4b Stateful PBT: Async Atomic WorkspaceService + Idempotency + Verified WASM Core", () => {
  it("always preserves quota conservation, terminal archival, and idempotency", async () => {
    const core = await loadNodeVerifiedCore();

    await fc.assert(
      fc.asyncProperty(fc.array(opArb, { minLength: 1, maxLength: 40 }), async (ops) => {
        const service = new WorkspaceService(core, new InMemoryStateRepository(1_000));
        let archived = false;

        for (const op of ops) {
          const before = await service.getSnapshot();
          if (op.kind === "transition") {
            await service.transition(op.role, op.action);
          } else if (op.kind === "reserve") {
            const wasApplied = before.appliedIdempotencyKeys.includes(op.key);
            await service.reserveQuota(op.amount, op.key);
            if (wasApplied) {
              expect((await service.getSnapshot()).audit.used).toBe(before.audit.used);
            }
          } else {
            const wasApplied = before.appliedIdempotencyKeys.includes(op.key);
            await service.releaseQuota(op.amount, op.key);
            if (wasApplied) {
              expect((await service.getSnapshot()).audit.used).toBe(before.audit.used);
            }
          }

          const after = await service.getSnapshot();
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

  it("serializes concurrent reserve requests via runAtomic without oversubscription", async () => {
    const core = await loadNodeVerifiedCore();
    const service = new WorkspaceService(core, new InMemoryStateRepository(500));
    await service.transition("Owner", "Publish");

    const results = await Promise.all([
      service.reserveQuota(300, "c-1"),
      service.reserveQuota(300, "c-2"),
      service.reserveQuota(300, "c-3"),
    ]);
    const okCount = results.filter((r) => r.ok).length;
    expect(okCount).toBe(1);

    const finalSnap = await service.getSnapshot();
    expect(finalSnap.audit.used).toBe(300);
    expect(finalSnap.audit.remaining).toBe(200);
    expect(finalSnap.audit.conservation_holds).toBe(true);
  });
});
