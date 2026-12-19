import { Hono } from "hono";
import { cors } from "hono/cors";
import {
  BuyResaleBodySchema,
  CancelResaleBodySchema,
  ConfirmBodySchema,
  HoldBodySchema,
  ListResaleBodySchema,
  OrganizerBodySchema,
  ReleaseBodySchema,
} from "@ticket-escrow/shared";
import type { EventRepository } from "./adapters/eventRepository.js";

function parseSeatIdx(raw: string): number | null {
  if (!/^\d+$/.test(raw)) {
    return null;
  }
  const n = Number(raw);
  return Number.isSafeInteger(n) && n >= 0 ? n : null;
}

export function createApiApp(repo: EventRepository): Hono {
  const app = new Hono();

  app.use(
    "/api/*",
    cors({
      origin: "*",
      allowMethods: ["GET", "POST", "OPTIONS"],
      allowHeaders: ["Content-Type"],
    }),
  );

  app.get("/api/health", (c) => c.json({ ok: true, service: "ticket-escrow-api" }));

  app.get("/api/event", (c) => c.json(repo.getState()));

  app.post("/api/event/reset", (c) => c.json(repo.reset()));

  app.post("/api/seats/:idx/hold", async (c) => {
    const seatIdx = parseSeatIdx(c.req.param("idx"));
    if (seatIdx === null) {
      return c.json({ ok: false, error: "InvalidSeatIndex" }, 400);
    }
    const parsed = HoldBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = repo.holdSeat(seatIdx, parsed.data.actorId);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/seats/:idx/release", async (c) => {
    const seatIdx = parseSeatIdx(c.req.param("idx"));
    if (seatIdx === null) {
      return c.json({ ok: false, error: "InvalidSeatIndex" }, 400);
    }
    const parsed = ReleaseBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = repo.releaseHold(seatIdx, parsed.data.actorId, parsed.data.isSystem);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/seats/:idx/confirm", async (c) => {
    const seatIdx = parseSeatIdx(c.req.param("idx"));
    if (seatIdx === null) {
      return c.json({ ok: false, error: "InvalidSeatIndex" }, 400);
    }
    const parsed = ConfirmBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = repo.confirmPurchase(seatIdx, parsed.data.actorId, parsed.data.idempotencyKey);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/seats/:idx/resale/list", async (c) => {
    const seatIdx = parseSeatIdx(c.req.param("idx"));
    if (seatIdx === null) {
      return c.json({ ok: false, error: "InvalidSeatIndex" }, 400);
    }
    const parsed = ListResaleBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = repo.listForResale(seatIdx, parsed.data.actorId, parsed.data.askPrice);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/seats/:idx/resale/cancel", async (c) => {
    const seatIdx = parseSeatIdx(c.req.param("idx"));
    if (seatIdx === null) {
      return c.json({ ok: false, error: "InvalidSeatIndex" }, 400);
    }
    const parsed = CancelResaleBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = repo.cancelResale(seatIdx, parsed.data.actorId);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/seats/:idx/resale/buy", async (c) => {
    const seatIdx = parseSeatIdx(c.req.param("idx"));
    if (seatIdx === null) {
      return c.json({ ok: false, error: "InvalidSeatIndex" }, 400);
    }
    const parsed = BuyResaleBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = repo.buyResale(seatIdx, parsed.data.actorId, parsed.data.idempotencyKey);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/seats/:idx/checkin", async (c) => {
    const seatIdx = parseSeatIdx(c.req.param("idx"));
    if (seatIdx === null) {
      return c.json({ ok: false, error: "InvalidSeatIndex" }, 400);
    }
    const parsed = OrganizerBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success || !parsed.data.isOrganizer) {
      return c.json({ ok: false, error: "UnauthorizedTransition" }, 403);
    }
    const res = repo.checkIn(seatIdx);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/seats/:idx/refund", async (c) => {
    const seatIdx = parseSeatIdx(c.req.param("idx"));
    if (seatIdx === null) {
      return c.json({ ok: false, error: "InvalidSeatIndex" }, 400);
    }
    const parsed = OrganizerBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success || !parsed.data.isOrganizer) {
      return c.json({ ok: false, error: "UnauthorizedTransition" }, 403);
    }
    const res = repo.refund(seatIdx);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  return app;
}
