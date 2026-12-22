import { z } from "zod";
import {
  ItemStatusSchema,
  QuotaAuditSchema,
  type ActorRole,
  type ItemStatus,
  type QuotaAudit,
  type WorkflowAction,
} from "./schemas.js";

export interface RawWasmQuotaLedger {
  reserve(amount: bigint): string;
  release(amount: bigint): string;
  audit_json(): string;
  free(): void;
}

export interface CoreWasmModule {
  preview_reserve_json(remaining: bigint, amount: bigint): string;
  authorize_workflow_json(statusJson: string, roleJson: string, actionJson: string): string;
  WasmQuotaLedger: new (limit: bigint) => RawWasmQuotaLedger;
}

export type BridgeOutcome<T> = { ok: true; value: T } | { ok: false; error: string };

function parseBridge<T>(rawJson: string, schema: z.ZodType<T>): BridgeOutcome<T> {
  const envelope = z
    .object({
      ok: z.boolean(),
      value: z.unknown().optional(),
      error: z.string().optional(),
    })
    .parse(JSON.parse(rawJson));
  if (!envelope.ok) {
    return { ok: false, error: envelope.error ?? "UnknownCoreError" };
  }
  return { ok: true, value: schema.parse(envelope.value) };
}

export function toSafeBigInt(n: number | bigint): bigint {
  if (typeof n === "bigint") {
    if (n < 0n) {
      throw new RangeError("Negative value is not allowed across u64 WASM boundary");
    }
    return n;
  }
  if (!Number.isSafeInteger(n) || n < 0) {
    throw new RangeError(`Unsafe or negative integer for u64 WASM boundary: ${n}`);
  }
  return BigInt(n);
}

export class VerifiedQuotaHandle {
  private readonly raw: RawWasmQuotaLedger;

  constructor(raw: RawWasmQuotaLedger) {
    this.raw = raw;
  }

  reserve(amount: number | bigint): BridgeOutcome<null> {
    return parseBridge(this.raw.reserve(toSafeBigInt(amount)), z.null());
  }

  release(amount: number | bigint): BridgeOutcome<null> {
    return parseBridge(this.raw.release(toSafeBigInt(amount)), z.null());
  }

  audit(): QuotaAudit {
    return QuotaAuditSchema.parse(JSON.parse(this.raw.audit_json()));
  }

  free(): void {
    this.raw.free();
  }
}

export class VerifiedCoreClient {
  private readonly mod: CoreWasmModule;

  constructor(mod: CoreWasmModule) {
    this.mod = mod;
  }

  createQuotaLedger(limit: number | bigint): VerifiedQuotaHandle {
    return new VerifiedQuotaHandle(new this.mod.WasmQuotaLedger(toSafeBigInt(limit)));
  }

  previewReserve(remaining: number | bigint, amount: number | bigint): BridgeOutcome<number> {
    return parseBridge(
      this.mod.preview_reserve_json(toSafeBigInt(remaining), toSafeBigInt(amount)),
      z.number().int().nonnegative(),
    );
  }

  authorizeWorkflow(
    status: ItemStatus,
    role: ActorRole,
    action: WorkflowAction,
  ): BridgeOutcome<ItemStatus> {
    return parseBridge(
      this.mod.authorize_workflow_json(
        JSON.stringify(status),
        JSON.stringify(role),
        JSON.stringify(action),
      ),
      ItemStatusSchema,
    );
  }
}
