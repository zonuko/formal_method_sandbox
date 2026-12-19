import { z } from "zod";

export const MAX_TICKET_PRICE = 10_000_000;
export const MAX_SAFE_JS_INT = 9_007_199_254_740_991;

export const SeatStatusSchema = z.enum([
  "Available",
  "Held",
  "Issued",
  "ListedForResale",
  "CheckedIn",
  "Refunded",
]);
export type SeatStatus = z.infer<typeof SeatStatusSchema>;

export const SeatRecordSchema = z.object({
  seat_id: z.number().int().nonnegative(),
  face_price: z.number().int().positive().max(MAX_TICKET_PRICE),
  status: SeatStatusSchema,
  owner_id: z.number().int().nonnegative(),
  paid_amount: z.number().int().nonnegative(),
  listed_price: z.number().int().nonnegative(),
});
export type SeatRecord = z.infer<typeof SeatRecordSchema>;

export const EscrowLedgerSnapshotSchema = z.object({
  seats: z.array(SeatRecordSchema),
  total_buyer_paid: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
  escrow_held: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
  organizer_payable: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
  platform_fee_total: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
  seller_payout_total: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
  refunded_total: z.number().int().nonnegative().max(MAX_SAFE_JS_INT),
});
export type EscrowLedgerSnapshot = z.infer<typeof EscrowLedgerSnapshotSchema>;

export const LedgerAuditReportSchema = z.object({
  total_seats: z.number().int().nonnegative(),
  available_count: z.number().int().nonnegative(),
  held_count: z.number().int().nonnegative(),
  issued_count: z.number().int().nonnegative(),
  listed_count: z.number().int().nonnegative(),
  checked_in_count: z.number().int().nonnegative(),
  refunded_count: z.number().int().nonnegative(),
  total_buyer_paid: z.number().int().nonnegative(),
  escrow_held: z.number().int().nonnegative(),
  active_seat_escrow_sum: z.number().int().nonnegative(),
  organizer_payable: z.number().int().nonnegative(),
  platform_fee_total: z.number().int().nonnegative(),
  seller_payout_total: z.number().int().nonnegative(),
  refunded_total: z.number().int().nonnegative(),
  seat_conservation_holds: z.boolean(),
  accounting_conservation_holds: z.boolean(),
  escrow_matches_seats: z.boolean(),
  js_safe_integer_holds: z.boolean(),
});
export type LedgerAuditReport = z.infer<typeof LedgerAuditReportSchema>;

export const PrimarySplitSchema = z.object({
  face_price: z.number().int().nonnegative(),
  platform_fee: z.number().int().nonnegative(),
  organizer_net: z.number().int().nonnegative(),
});
export type PrimarySplit = z.infer<typeof PrimarySplitSchema>;

export const ResaleSettlementSchema = z.object({
  face_price: z.number().int().positive(),
  resale_price: z.number().int().positive(),
  platform_fee: z.number().int().nonnegative(),
  seller_payout: z.number().int().nonnegative(),
});
export type ResaleSettlement = z.infer<typeof ResaleSettlementSchema>;

export const RefundSplitSchema = z.object({
  paid_amount: z.number().int().nonnegative(),
  buyer_refund: z.number().int().nonnegative(),
  retained_fee: z.number().int().nonnegative(),
});
export type RefundSplit = z.infer<typeof RefundSplitSchema>;

export const SeatMetaSchema = z.object({
  seatIdx: z.number().int().nonnegative(),
  label: z.string().min(1),
  tier: z.enum(["S", "A", "B"]),
});
export type SeatMeta = z.infer<typeof SeatMetaSchema>;

export const EventStateResponseSchema = z.object({
  eventName: z.string(),
  seatMeta: z.array(SeatMetaSchema),
  ledger: EscrowLedgerSnapshotSchema,
  audit: LedgerAuditReportSchema,
  appliedIdempotencyKeys: z.array(z.string()),
});
export type EventStateResponse = z.infer<typeof EventStateResponseSchema>;

export const ActionErrorResponseSchema = z.object({
  ok: z.literal(false),
  error: z.string(),
});

export const HoldBodySchema = z.object({
  actorId: z.number().int().positive(),
});

export const ReleaseBodySchema = z.object({
  actorId: z.number().int().nonnegative(),
  isSystem: z.boolean().default(false),
});

export const ConfirmBodySchema = z.object({
  actorId: z.number().int().positive(),
  idempotencyKey: z.string().min(1).max(128),
});

export const ListResaleBodySchema = z.object({
  actorId: z.number().int().positive(),
  askPrice: z.number().int().positive(),
});

export const CancelResaleBodySchema = z.object({
  actorId: z.number().int().positive(),
});

export const BuyResaleBodySchema = z.object({
  actorId: z.number().int().positive(),
  idempotencyKey: z.string().min(1).max(128),
});

export const OrganizerBodySchema = z.object({
  isOrganizer: z.boolean(),
});

export interface ActorIdentity {
  id: number;
  name: string;
  roleLabel: string;
  isOrganizer: boolean;
  isSystem: boolean;
}

export const DEMO_ACTORS: readonly ActorIdentity[] = [
  {
    id: 101,
    name: "Alice (Buyer #101)",
    roleLabel: "Buyer / Holder",
    isOrganizer: false,
    isSystem: false,
  },
  {
    id: 202,
    name: "Bob (Buyer #202)",
    roleLabel: "Buyer / Holder",
    isOrganizer: false,
    isSystem: false,
  },
  {
    id: 900,
    name: "Event Organizer",
    roleLabel: "Organizer / Gate",
    isOrganizer: true,
    isSystem: false,
  },
  { id: 0, name: "Timeout Sweeper", roleLabel: "System", isOrganizer: false, isSystem: true },
] as const;
