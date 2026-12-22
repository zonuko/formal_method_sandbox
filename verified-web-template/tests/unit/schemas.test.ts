import { describe, expect, it } from "vitest";
import { MAX_QUOTA_LIMIT, QuotaOpBodySchema, TransitionBodySchema } from "@app/shared";

describe("L4a Unit: Zod Boundary Schemas", () => {
  it("rejects invalid workflow transition payloads", () => {
    expect(TransitionBodySchema.safeParse({ role: "Owner", action: "Publish" }).success).toBe(true);
    expect(TransitionBodySchema.safeParse({ role: "SuperUser", action: "Publish" }).success).toBe(
      false,
    );
    expect(TransitionBodySchema.safeParse({ role: "Owner", action: "Delete" }).success).toBe(false);
  });

  it("rejects non-positive, over-limit, or empty idempotencyKey quota payloads", () => {
    expect(QuotaOpBodySchema.safeParse({ amount: 10, idempotencyKey: "k-1" }).success).toBe(true);
    expect(QuotaOpBodySchema.safeParse({ amount: 0, idempotencyKey: "k-1" }).success).toBe(false);
    expect(QuotaOpBodySchema.safeParse({ amount: -5, idempotencyKey: "k-1" }).success).toBe(false);
    expect(
      QuotaOpBodySchema.safeParse({ amount: MAX_QUOTA_LIMIT + 1, idempotencyKey: "k-1" }).success,
    ).toBe(false);
    expect(QuotaOpBodySchema.safeParse({ amount: 10, idempotencyKey: "" }).success).toBe(false);
  });
});
