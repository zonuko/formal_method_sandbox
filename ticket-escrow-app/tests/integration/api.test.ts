import { describe, expect, it } from "vitest";
import { EventStateResponseSchema } from "@ticket-escrow/shared";
import { InMemoryEventRepository } from "../../packages/api/src/adapters/eventRepository.js";
import { createApiApp } from "../../packages/api/src/app.js";
import { loadNodeVerifiedCore } from "../../packages/api/src/wasmLoader.js";

async function postJson(
  app: ReturnType<typeof createApiApp>,
  path: string,
  body: Record<string, unknown>,
): Promise<Response> {
  return app.request(path, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body),
  });
}

describe("L4a Integration: Hono API + Idempotency + Verified WASM Core", () => {
  it("enforces full ticket lifecycle, idempotency retries, and authorization rejections", async () => {
    const core = await loadNodeVerifiedCore();
    const repo = new InMemoryEventRepository(core);
    const app = createApiApp(repo);

    // 1. Alice holds seat 0 (S-1, 12,000 JPY)
    const holdRes = await postJson(app, "/api/seats/0/hold", { actorId: 101 });
    expect(holdRes.status).toBe(200);

    // 2. Bob cannot steal Alice's hold
    const stealRes = await postJson(app, "/api/seats/0/hold", { actorId: 202 });
    expect(stealRes.status).toBe(409);

    // 3. Alice confirms purchase with idempotency key; duplicate retry does not double-charge
    const confirm1 = await postJson(app, "/api/seats/0/confirm", {
      actorId: 101,
      idempotencyKey: "idem-confirm-s0",
    });
    expect(confirm1.status).toBe(200);
    const state1 = EventStateResponseSchema.parse(await confirm1.json());
    expect(state1.audit.total_buyer_paid).toBe(12_000);
    expect(state1.audit.escrow_held).toBe(12_000);

    const confirmRetry = await postJson(app, "/api/seats/0/confirm", {
      actorId: 101,
      idempotencyKey: "idem-confirm-s0",
    });
    expect(confirmRetry.status).toBe(200);
    const stateRetry = EventStateResponseSchema.parse(await confirmRetry.json());
    expect(stateRetry.audit.total_buyer_paid).toBe(12_000);
    expect(stateRetry.audit.escrow_held).toBe(12_000);

    // 4. Scalper price (> 12,000) rejected
    const scalperRes = await postJson(app, "/api/seats/0/resale/list", {
      actorId: 101,
      askPrice: 12_001,
    });
    expect(scalperRes.status).toBe(409);

    // 5. Valid resale listing (10,000) -> self-buy rejected -> Bob buys -> Organizer check-in
    const listRes = await postJson(app, "/api/seats/0/resale/list", {
      actorId: 101,
      askPrice: 10_000,
    });
    expect(listRes.status).toBe(200);

    const selfBuy = await postJson(app, "/api/seats/0/resale/buy", {
      actorId: 101,
      idempotencyKey: "idem-self",
    });
    expect(selfBuy.status).toBe(409);

    const bobBuy = await postJson(app, "/api/seats/0/resale/buy", {
      actorId: 202,
      idempotencyKey: "idem-resale-bob",
    });
    expect(bobBuy.status).toBe(200);

    // Non-organizer check-in rejected with 403
    const fakeCheckIn = await postJson(app, "/api/seats/0/checkin", { isOrganizer: false });
    expect(fakeCheckIn.status).toBe(403);

    const realCheckIn = await postJson(app, "/api/seats/0/checkin", { isOrganizer: true });
    expect(realCheckIn.status).toBe(200);
    const finalState = EventStateResponseSchema.parse(await realCheckIn.json());

    expect(finalState.audit.escrow_held).toBe(0);
    expect(finalState.audit.organizer_payable).toBe(10_800);
    expect(finalState.audit.platform_fee_total).toBe(1_700);
    expect(finalState.audit.seller_payout_total).toBe(9_500);
    expect(finalState.audit.total_buyer_paid).toBe(22_000);
    expect(finalState.audit.seat_conservation_holds).toBe(true);
    expect(finalState.audit.accounting_conservation_holds).toBe(true);
    expect(finalState.audit.escrow_matches_seats).toBe(true);
    expect(finalState.audit.js_safe_integer_holds).toBe(true);
  });
});
