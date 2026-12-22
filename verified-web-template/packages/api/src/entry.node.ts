import { serve } from "@hono/node-server";
import { serveStatic } from "@hono/node-server/serve-static";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { createHttpApp } from "./adapters/primary/httpRoutes.js";
import { ConsoleAuditObserver } from "./adapters/secondary/consoleAuditObserver.js";
import { InMemoryStateRepository } from "./adapters/secondary/inMemoryStateRepository.js";
import { loadNodeVerifiedCore } from "./adapters/secondary/nodeWasmCoreAdapter.js";
import { WorkspaceService } from "./domain/workspaceService.js";

/** Composition Root for local development and Docker / Container deployments. */
async function main(): Promise<void> {
  const core = await loadNodeVerifiedCore();
  const repo = new InMemoryStateRepository();
  const observer = new ConsoleAuditObserver();
  const service = new WorkspaceService(core, repo, observer);
  const app = createHttpApp(service);

  const here = path.dirname(fileURLToPath(import.meta.url));
  const uiDist = path.resolve(here, "../../..", "packages/ui/dist");
  if (process.env.SERVE_STATIC === "1" && fs.existsSync(uiDist)) {
    app.use("/*", serveStatic({ root: "./packages/ui/dist" }));
  }

  const port = Number(process.env.PORT ?? "4330");
  serve({ fetch: app.fetch, port }, (info) => {
    console.log(`verified-web-template API listening on http://127.0.0.1:${info.port}`);
  });
}

void main();
