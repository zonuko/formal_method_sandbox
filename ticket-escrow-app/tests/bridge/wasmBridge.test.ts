import { describe, expect, it } from "vitest";
import { MAX_SAFE_JS_INT, MAX_TICKET_PRICE } from "@ticket-escrow/shared";
import { loadNodeVerifiedCore } from "../../packages/api/src/wasmLoader.js";

describe("L4a Bridge: TS <-> Rust/WASM Verified Core Boundary", () => {
  it("matches exact golden calculations across the WASM boundary", async () => {
    const core = await loadNodeVerifiedCore();

    const primary = core.previewPrimarySplit(12_000);
    expect(primary).toEqual({
      ok: true,
      value: { face_price: 12_000, platform_fee: 1_200, organizer_net: 10_800 },
    });

    const resaleOk = core.previewResale(12_000, 10_000);
    expect(resaleOk).toEqual({
      ok: true,
      value: {
        face_price: 12_000,
        resale_price: 10_000,
        platform_fee: 500,
        seller_payout: 9_500,
      },
    });

    const scalper = core.previewResale(12_000, 12_001);
    expect(scalper).toEqual({ ok: false, error: "ExceedsFaceValue" });

    const refundClamped = core.previewRefund(300);
    expect(refundClamped).toEqual({
      ok: true,
      value: { paid_amount: 300, buyer_refund: 0, retained_fee: 300 },
    });
  });

  it("safely rejects JS 53-bit overflow, negative, float, and u64::MAX inputs", async () => {
    const core = await loadNodeVerifiedCore();

    expect(core.previewPrimarySplit(0)).toEqual({ ok: false, error: "InvalidPrice" });
    expect(core.previewPrimarySplit(MAX_TICKET_PRICE + 1)).toEqual({
      ok: false,
      error: "InvalidPrice",
    });
    expect(core.previewPrimarySplit(BigInt(MAX_SAFE_JS_INT))).toEqual({
      ok: false,
      error: "InvalidPrice",
    });
    expect(core.previewResale(10_000, 18446744073709551615n)).toEqual({
      ok: false,
      error: "ExceedsFaceValue",
    });

    expect(() => core.previewPrimarySplit(-1)).toThrow(RangeError);
    expect(() => core.previewPrimarySplit(100.5)).toThrow(RangeError);
    expect(() => core.previewPrimarySplit(MAX_SAFE_JS_INT + 2)).toThrow(RangeError);
  });
});
