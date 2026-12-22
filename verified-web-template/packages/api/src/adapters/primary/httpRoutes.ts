import { Hono } from "hono";
import { cors } from "hono/cors";
import { QuotaOpBodySchema, TransitionBodySchema } from "@app/shared";
import type { WorkspaceService } from "../../domain/workspaceService.js";

/** Primary (Driving) Adapter: Pure Web-Standard Hono HTTP Routes (Node & Cloudflare shared). */
export function createHttpApp(service: WorkspaceService): Hono {
  const app = new Hono();

  app.use(
    "/api/*",
    cors({
      origin: "*",
      allowMethods: ["GET", "POST", "OPTIONS"],
      allowHeaders: ["Content-Type"],
    }),
  );

  app.get("/api/health", (c) => c.json({ ok: true, service: "verified-web-template-api" }));

  app.get("/api/workspace", (c) => c.json(service.getSnapshot()));

  app.post("/api/workspace/reset", (c) => c.json(service.reset()));

  app.post("/api/workspace/transition", async (c) => {
    const parsed = TransitionBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = service.transition(parsed.data.role, parsed.data.action);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/workspace/quota/reserve", async (c) => {
    const parsed = QuotaOpBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = service.reserveQuota(parsed.data.amount, parsed.data.idempotencyKey);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  app.post("/api/workspace/quota/release", async (c) => {
    const parsed = QuotaOpBodySchema.safeParse(await c.req.json().catch(() => null));
    if (!parsed.success) {
      return c.json({ ok: false, error: "InvalidRequestBody" }, 400);
    }
    const res = service.releaseQuota(parsed.data.amount, parsed.data.idempotencyKey);
    return res.ok ? c.json(res.value, 200) : c.json(res, 409);
  });

  return app;
}
