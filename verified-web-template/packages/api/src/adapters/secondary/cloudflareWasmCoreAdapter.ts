import { VerifiedCoreClient, type CoreWasmModule } from "@app/shared";
import * as rawWasm from "../../../../core-wasm/pkg/core_wasm.js";
import wasmModule from "../../../../core-wasm/pkg/core_wasm_bg.wasm";

let cachedClient: VerifiedCoreClient | null = null;

interface CloudflareWasmExports extends CoreWasmModule {
  initSync(module: { module: unknown } | unknown): unknown;
}

/** Secondary Adapter: Instantiates CompiledWasm synchronously on Cloudflare Workers edge. */
export function loadCloudflareVerifiedCore(): VerifiedCoreClient {
  if (cachedClient !== null) {
    return cachedClient;
  }
  const wasmMod = rawWasm as unknown as CloudflareWasmExports;
  wasmMod.initSync({ module: wasmModule });
  cachedClient = new VerifiedCoreClient(wasmMod);
  return cachedClient;
}
