import { describe, expect, it } from "vitest";
import { WorkspaceSnapshotSchema } from "@app/shared";
import { createHttpApp } from "../../packages/api/src/adapters/primary/httpRoutes.js";
import { InMemoryStateRepository } from "../../packages/api/src/adapters/secondary/inMemoryStateRepository.js";
import { loadNodeVerifiedCore } from "../../packages/api/src/adapters/secondary/nodeWasmCoreAdapter.js";
import { WorkspaceService } from "../../packages/api/src/domain/workspaceService.js";

async function postJson(
  app: ReturnType<typeof createHttpApp>,
  path: string,
  body: Record<string, unknown>,
): Promise<Response> {
  return app.request(path, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body),
  });
}

describe("L4a Integration: Hexagonal HTTP Adapter + Domain Service + Verified WASM Core", () => {
  it("enforces workflow transitions, idempotent quota updates, and terminal archival", async () => {
    const core = await loadNodeVerifiedCore();
    const repo = new InMemoryStateRepository(1_000);
    const service = new WorkspaceService(core, repo);
    const app = createHttpApp(service);

    // Reserve before Active is rejected
    const earlyReserve = await postJson(app, "/api/workspace/quota/reserve", {
      amount: 100,
      idempotencyKey: "k-early",
    });
    expect(earlyReserve.status).toBe(409);

    // Outsider cannot publish
    const outsiderPub = await postJson(app, "/api/workspace/transition", {
      role: "Outsider",
      action: "Publish",
    });
    expect(outsiderPub.status).toBe(409);

    // Owner publishes
    const ownerPub = await postJson(app, "/api/workspace/transition", {
      role: "Owner",
      action: "Publish",
    });
    expect(ownerPub.status).toBe(200);

    // Reserve with idempotency key; duplicate retry does not double-charge
    const r1 = await postJson(app, "/api/workspace/quota/reserve", {
      amount: 250,
      idempotencyKey: "k-res-1",
    });
    expect(r1.status).toBe(200);
    const snap1 = WorkspaceSnapshotSchema.parse(await r1.json());
    expect(snap1.audit.used).toBe(250);
    expect(snap1.audit.remaining).toBe(750);

    const rRetry = await postJson(app, "/api/workspace/quota/reserve", {
      amount: 250,
      idempotencyKey: "k-res-1",
    });
    expect(rRetry.status).toBe(200);
    const snapRetry = WorkspaceSnapshotSchema.parse(await rRetry.json());
    expect(snapRetry.audit.used).toBe(250);

    // Archive is terminal
    const arch = await postJson(app, "/api/workspace/transition", {
      role: "Admin",
      action: "Archive",
    });
    expect(arch.status).toBe(200);

    const postArch = await postJson(app, "/api/workspace/quota/reserve", {
      amount: 10,
      idempotencyKey: "k-after",
    });
    expect(postArch.status).toBe(409);
  });
});
