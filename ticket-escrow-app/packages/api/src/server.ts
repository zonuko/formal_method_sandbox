import { serve } from "@hono/node-server";
import { InMemoryEventRepository } from "./adapters/eventRepository.js";
import { createApiApp } from "./app.js";
import { loadNodeVerifiedCore } from "./wasmLoader.js";

async function main(): Promise<void> {
  const core = await loadNodeVerifiedCore();
  const repo = new InMemoryEventRepository(core);
  const app = createApiApp(repo);
  const port = Number(process.env.PORT ?? "4320");
  serve({ fetch: app.fetch, port }, (info) => {
    console.log(`ticket-escrow-api listening on http://127.0.0.1:${info.port}`);
  });
}

void main();
