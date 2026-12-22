import { describe, expect, it } from "vitest";
import {
  formatReservePreviewMessage,
  formatUtilizationPercent,
  parsePositiveIntInput,
} from "../../packages/ui/src/viewModel.js";

describe("L4a Unit: Pure UI ViewModel Helpers", () => {
  it("parses only positive safe integer strings", () => {
    expect(parsePositiveIntInput("250")).toBe(250);
    expect(parsePositiveIntInput(" 42 ")).toBe(42);
    expect(parsePositiveIntInput("0")).toBe(0);
    expect(parsePositiveIntInput("-10")).toBe(0);
    expect(parsePositiveIntInput("12.5")).toBe(0);
    expect(parsePositiveIntInput("abc")).toBe(0);
  });

  it("formats utilization percentage and reserve preview messages", () => {
    expect(
      formatUtilizationPercent({
        limit: 1_000,
        used: 350,
        remaining: 650,
        conservation_holds: true,
        js_safe_integer_holds: true,
      }),
    ).toBe("35%");

    expect(
      formatUtilizationPercent({
        limit: 0,
        used: 0,
        remaining: 0,
        conservation_holds: true,
        js_safe_integer_holds: true,
      }),
    ).toBe("0%");

    expect(formatReservePreviewMessage({ ok: true, value: 750 })).toContain("750");
    expect(formatReservePreviewMessage({ ok: false, error: "InsufficientRemaining" })).toContain(
      "InsufficientRemaining",
    );
  });
});
