import { VerifiedCoreClient, type CoreWasmModule } from "@ticket-escrow/shared";
import initWasm, * as rawWasm from "../../core-wasm/pkg/core_wasm.js";

let browserClient: VerifiedCoreClient | null = null;

export async function loadBrowserVerifiedCore(): Promise<VerifiedCoreClient> {
  if (browserClient !== null) {
    return browserClient;
  }
  await initWasm();
  browserClient = new VerifiedCoreClient(rawWasm as unknown as CoreWasmModule);
  return browserClient;
}
