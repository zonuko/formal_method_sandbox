import { z } from "zod";
import {
  EscrowLedgerSnapshotSchema,
  LedgerAuditReportSchema,
  PrimarySplitSchema,
  RefundSplitSchema,
  ResaleSettlementSchema,
  type EscrowLedgerSnapshot,
  type LedgerAuditReport,
  type PrimarySplit,
  type RefundSplit,
  type ResaleSettlement,
} from "./schemas.js";

export interface RawWasmEscrowLedger {
  add_seat(seatId: bigint, facePrice: bigint): string;
  hold_seat(seatIdx: number, buyerId: bigint): string;
  release_hold(seatIdx: number, actorId: bigint, isSystem: boolean): string;
  confirm_purchase(seatIdx: number, buyerId: bigint): string;
  list_for_resale(seatIdx: number, sellerId: bigint, askPrice: bigint): string;
  cancel_resale(seatIdx: number, sellerId: bigint): string;
  buy_resale(seatIdx: number, buyerId: bigint): string;
  check_in(seatIdx: number): string;
  refund(seatIdx: number): string;
  snapshot_json(): string;
  audit_json(): string;
  free(): void;
}

export interface CoreWasmModule {
  preview_primary_split_json(facePrice: bigint): string;
  preview_resale_json(facePrice: bigint, askPrice: bigint): string;
  preview_refund_json(paidAmount: bigint): string;
  WasmEscrowLedger: new () => RawWasmEscrowLedger;
}

export type BridgeOutcome<T> = { ok: true; value: T } | { ok: false; error: string };

function parseBridgeResponse<T>(rawJson: string, valueSchema: z.ZodType<T>): BridgeOutcome<T> {
  const parsed: unknown = JSON.parse(rawJson);
  const envelope = z
    .object({
      ok: z.boolean(),
      value: z.unknown().optional(),
      error: z.string().optional(),
    })
    .parse(parsed);
  if (!envelope.ok) {
    return { ok: false, error: envelope.error ?? "UnknownCoreError" };
  }
  return { ok: true, value: valueSchema.parse(envelope.value) };
}

function toSafeBigInt(n: number | bigint): bigint {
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

export class VerifiedLedgerHandle {
  private readonly raw: RawWasmEscrowLedger;

  constructor(raw: RawWasmEscrowLedger) {
    this.raw = raw;
  }

  addSeat(seatId: number, facePrice: number): BridgeOutcome<number> {
    return parseBridgeResponse(
      this.raw.add_seat(toSafeBigInt(seatId), toSafeBigInt(facePrice)),
      z.number().int().nonnegative(),
    );
  }

  holdSeat(seatIdx: number, buyerId: number): BridgeOutcome<null> {
    return parseBridgeResponse(this.raw.hold_seat(seatIdx, toSafeBigInt(buyerId)), z.null());
  }

  releaseHold(seatIdx: number, actorId: number, isSystem: boolean): BridgeOutcome<null> {
    return parseBridgeResponse(
      this.raw.release_hold(seatIdx, toSafeBigInt(actorId), isSystem),
      z.null(),
    );
  }

  confirmPurchase(seatIdx: number, buyerId: number): BridgeOutcome<null> {
    return parseBridgeResponse(this.raw.confirm_purchase(seatIdx, toSafeBigInt(buyerId)), z.null());
  }

  listForResale(seatIdx: number, sellerId: number, askPrice: number): BridgeOutcome<null> {
    return parseBridgeResponse(
      this.raw.list_for_resale(seatIdx, toSafeBigInt(sellerId), toSafeBigInt(askPrice)),
      z.null(),
    );
  }

  cancelResale(seatIdx: number, sellerId: number): BridgeOutcome<null> {
    return parseBridgeResponse(this.raw.cancel_resale(seatIdx, toSafeBigInt(sellerId)), z.null());
  }

  buyResale(seatIdx: number, buyerId: number): BridgeOutcome<null> {
    return parseBridgeResponse(this.raw.buy_resale(seatIdx, toSafeBigInt(buyerId)), z.null());
  }

  checkIn(seatIdx: number): BridgeOutcome<null> {
    return parseBridgeResponse(this.raw.check_in(seatIdx), z.null());
  }

  refund(seatIdx: number): BridgeOutcome<null> {
    return parseBridgeResponse(this.raw.refund(seatIdx), z.null());
  }

  snapshot(): EscrowLedgerSnapshot {
    return EscrowLedgerSnapshotSchema.parse(JSON.parse(this.raw.snapshot_json()));
  }

  audit(): LedgerAuditReport {
    return LedgerAuditReportSchema.parse(JSON.parse(this.raw.audit_json()));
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

  createLedger(): VerifiedLedgerHandle {
    return new VerifiedLedgerHandle(new this.mod.WasmEscrowLedger());
  }

  previewPrimarySplit(facePrice: number | bigint): BridgeOutcome<PrimarySplit> {
    return parseBridgeResponse(
      this.mod.preview_primary_split_json(toSafeBigInt(facePrice)),
      PrimarySplitSchema,
    );
  }

  previewResale(
    facePrice: number | bigint,
    askPrice: number | bigint,
  ): BridgeOutcome<ResaleSettlement> {
    return parseBridgeResponse(
      this.mod.preview_resale_json(toSafeBigInt(facePrice), toSafeBigInt(askPrice)),
      ResaleSettlementSchema,
    );
  }

  previewRefund(paidAmount: number | bigint): BridgeOutcome<RefundSplit> {
    return parseBridgeResponse(
      this.mod.preview_refund_json(toSafeBigInt(paidAmount)),
      RefundSplitSchema,
    );
  }
}
