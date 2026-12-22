import { createHttpApp } from "./adapters/primary/httpRoutes.js";
import { loadCloudflareVerifiedCore } from "./adapters/secondary/cloudflareWasmCoreAdapter.js";
import { ConsoleAuditObserver } from "./adapters/secondary/consoleAuditObserver.js";
import { InMemoryStateRepository } from "./adapters/secondary/inMemoryStateRepository.js";
import { WorkspaceService } from "./domain/workspaceService.js";

interface EdgeEnv {
  ASSETS?: { fetch(req: Request): Promise<Response> };
}

let edgeApp: ReturnType<typeof createHttpApp> | null = null;

function getEdgeApp(): ReturnType<typeof createHttpApp> {
  if (edgeApp !== null) {
    return edgeApp;
  }
  const core = loadCloudflareVerifiedCore();
  const repo = new InMemoryStateRepository();
  const observer = new ConsoleAuditObserver();
  const service = new WorkspaceService(core, repo, observer);
  edgeApp = createHttpApp(service);
  return edgeApp;
}

/** Composition Root for Cloudflare Workers (Edge Computing). */
export default {
  async fetch(request: Request, env: EdgeEnv): Promise<Response> {
    const url = new URL(request.url);
    if (url.pathname.startsWith("/api/")) {
      return getEdgeApp().fetch(request);
    }
    if (env.ASSETS) {
      return env.ASSETS.fetch(request);
    }
    return new Response("Not Found", { status: 404 });
  },
};
