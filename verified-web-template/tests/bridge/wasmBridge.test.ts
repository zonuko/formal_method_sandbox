import { describe, expect, it } from "vitest";
import { MAX_QUOTA_LIMIT, MAX_SAFE_JS_INT } from "@app/shared";
import { loadNodeVerifiedCore } from "../../packages/api/src/adapters/secondary/nodeWasmCoreAdapter.js";

describe("Core Bridge: TS <-> Rust/WASM Verified Core Boundary", () => {
  it("executes golden workflow authorization and quota preview across WASM", async () => {
    const core = await loadNodeVerifiedCore();

    expect(core.authorizeWorkflow("Draft", "Owner", "Publish")).toEqual({
      ok: true,
      value: "Active",
    });
    expect(core.authorizeWorkflow("Draft", "Outsider", "Publish")).toEqual({
      ok: false,
      error: "UnauthorizedTransition",
    });
    expect(core.authorizeWorkflow("Archived", "Admin", "Publish")).toEqual({
      ok: false,
      error: "UnauthorizedTransition",
    });

    expect(core.previewReserve(1_000, 350)).toEqual({ ok: true, value: 650 });
    expect(core.previewReserve(1_000, 1_001)).toEqual({
      ok: false,
      error: "InsufficientRemaining",
    });
  });

  it("safely rejects negative, float, 53-bit unsafe, and u64::MAX inputs", async () => {
    const core = await loadNodeVerifiedCore();

    expect(core.previewReserve(1_000, 0)).toEqual({ ok: false, error: "InvalidAmount" });
    expect(core.previewReserve(MAX_QUOTA_LIMIT + 1, 10)).toEqual({
      ok: false,
      error: "LimitExceeded",
    });
    expect(core.previewReserve(1_000, 18446744073709551615n)).toEqual({
      ok: false,
      error: "InsufficientRemaining",
    });

    expect(() => core.previewReserve(-1, 10)).toThrow(RangeError);
    expect(() => core.previewReserve(100.5, 10)).toThrow(RangeError);
    expect(() => core.previewReserve(MAX_SAFE_JS_INT + 2, 10)).toThrow(RangeError);
  });
});
