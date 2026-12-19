import fc from "fast-check";
import { describe, expect, it } from "vitest";
import { InMemoryEventRepository } from "../../packages/api/src/adapters/eventRepository.js";
import { loadNodeVerifiedCore } from "../../packages/api/src/wasmLoader.js";

type Op =
  | { kind: "hold"; seatIdx: number; actorId: number }
  | { kind: "release"; seatIdx: number; actorId: number; isSystem: boolean }
  | { kind: "confirm"; seatIdx: number; actorId: number; key: string }
  | { kind: "list"; seatIdx: number; actorId: number; askPrice: number }
  | { kind: "cancel"; seatIdx: number; actorId: number }
  | { kind: "buyResale"; seatIdx: number; actorId: number; key: string }
  | { kind: "checkIn"; seatIdx: number }
  | { kind: "refund"; seatIdx: number };

const seatArb = fc.integer({ min: 0, max: 5 });
const actorArb = fc.constantFrom(101, 202, 303);
const keyArb = fc.constantFrom("k1", "k2", "k3", "k4", "k5", "k6");

const opArb: fc.Arbitrary<Op> = fc.oneof(
  fc.record({ kind: fc.constant("hold" as const), seatIdx: seatArb, actorId: actorArb }),
  fc.record({
    kind: fc.constant("release" as const),
    seatIdx: seatArb,
    actorId: actorArb,
    isSystem: fc.boolean(),
  }),
  fc.record({
    kind: fc.constant("confirm" as const),
    seatIdx: seatArb,
    actorId: actorArb,
    key: keyArb,
  }),
  fc.record({
    kind: fc.constant("list" as const),
    seatIdx: seatArb,
    actorId: actorArb,
    askPrice: fc.integer({ min: 1, max: 15_000 }),
  }),
  fc.record({ kind: fc.constant("cancel" as const), seatIdx: seatArb, actorId: actorArb }),
  fc.record({
    kind: fc.constant("buyResale" as const),
    seatIdx: seatArb,
    actorId: actorArb,
    key: keyArb,
  }),
  fc.record({ kind: fc.constant("checkIn" as const), seatIdx: seatArb }),
  fc.record({ kind: fc.constant("refund" as const), seatIdx: seatArb }),
);

describe("L4b Stateful PBT: Repository + Idempotency + Verified WASM Core", () => {
  it("preserves all conservation, terminal-state, and idempotency invariants under arbitrary operation sequences", async () => {
    const core = await loadNodeVerifiedCore();

    fc.assert(
      fc.property(fc.array(opArb, { minLength: 1, maxLength: 45 }), (ops) => {
        const repo = new InMemoryEventRepository(core);
        const terminalSeats = new Set<number>();

        for (const op of ops) {
          const before = repo.getState();

          if (op.kind === "hold") {
            repo.holdSeat(op.seatIdx, op.actorId);
          } else if (op.kind === "release") {
            repo.releaseHold(op.seatIdx, op.actorId, op.isSystem);
          } else if (op.kind === "confirm") {
            const wasApplied = before.appliedIdempotencyKeys.includes(op.key);
            repo.confirmPurchase(op.seatIdx, op.actorId, op.key);
            if (wasApplied) {
              expect(repo.getState().audit.total_buyer_paid).toBe(before.audit.total_buyer_paid);
            }
          } else if (op.kind === "list") {
            repo.listForResale(op.seatIdx, op.actorId, op.askPrice);
          } else if (op.kind === "cancel") {
            repo.cancelResale(op.seatIdx, op.actorId);
          } else if (op.kind === "buyResale") {
            const wasApplied = before.appliedIdempotencyKeys.includes(op.key);
            repo.buyResale(op.seatIdx, op.actorId, op.key);
            if (wasApplied) {
              expect(repo.getState().audit.total_buyer_paid).toBe(before.audit.total_buyer_paid);
            }
          } else if (op.kind === "checkIn") {
            repo.checkIn(op.seatIdx);
          } else {
            repo.refund(op.seatIdx);
          }

          const after = repo.getState();
          expect(after.audit.seat_conservation_holds).toBe(true);
          expect(after.audit.accounting_conservation_holds).toBe(true);
          expect(after.audit.escrow_matches_seats).toBe(true);
          expect(after.audit.js_safe_integer_holds).toBe(true);

          // Once a seat reaches CheckedIn or Refunded, it can never change status again.
          for (const seatIdx of terminalSeats) {
            expect(after.ledger.seats[seatIdx]?.status).toBe(before.ledger.seats[seatIdx]?.status);
          }
          for (let idx = 0; idx < after.ledger.seats.length; idx += 1) {
            const st = after.ledger.seats[idx]?.status;
            if (st === "CheckedIn" || st === "Refunded") {
              terminalSeats.add(idx);
            }
          }
        }
      }),
      { numRuns: 80 },
    );
  });
});
