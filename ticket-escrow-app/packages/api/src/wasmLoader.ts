import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { VerifiedCoreClient, type CoreWasmModule } from "@ticket-escrow/shared";

let cachedClient: VerifiedCoreClient | null = null;

interface WebWasmExports extends CoreWasmModule {
  initSync(module: { module: Uint8Array } | Uint8Array): unknown;
}

export async function loadNodeVerifiedCore(): Promise<VerifiedCoreClient> {
  if (cachedClient !== null) {
    return cachedClient;
  }
  const here = path.dirname(fileURLToPath(import.meta.url));
  const pkgDir = path.resolve(here, "../..", "core-wasm/pkg");
  const jsUrl = pathToFileURL(path.join(pkgDir, "core_wasm.js")).href;
  const wasmBytes = fs.readFileSync(path.join(pkgDir, "core_wasm_bg.wasm"));
  const wasmMod = (await import(jsUrl)) as WebWasmExports;
  wasmMod.initSync({ module: wasmBytes });
  cachedClient = new VerifiedCoreClient(wasmMod);
  return cachedClient;
}
