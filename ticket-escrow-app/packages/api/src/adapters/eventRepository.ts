import type {
  BridgeOutcome,
  EventStateResponse,
  SeatMeta,
  VerifiedCoreClient,
  VerifiedLedgerHandle,
} from "@ticket-escrow/shared";

const DEFAULT_EVENT_NAME = "Formal Expo Live 2026 — Verified Seat Escrow";

const SEED_SEATS: readonly {
  seatId: number;
  label: string;
  tier: "S" | "A" | "B";
  price: number;
}[] = [
  { seatId: 101, label: "S-1", tier: "S", price: 12_000 },
  { seatId: 102, label: "S-2", tier: "S", price: 12_000 },
  { seatId: 103, label: "S-3", tier: "S", price: 12_000 },
  { seatId: 104, label: "S-4", tier: "S", price: 12_000 },
  { seatId: 201, label: "A-1", tier: "A", price: 8_000 },
  { seatId: 202, label: "A-2", tier: "A", price: 8_000 },
  { seatId: 203, label: "A-3", tier: "A", price: 8_000 },
  { seatId: 204, label: "A-4", tier: "A", price: 8_000 },
  { seatId: 301, label: "B-1", tier: "B", price: 4_500 },
  { seatId: 302, label: "B-2", tier: "B", price: 4_500 },
  { seatId: 303, label: "B-3", tier: "B", price: 4_500 },
  { seatId: 304, label: "B-4", tier: "B", price: 4_500 },
];

export interface EventRepository {
  getState(): EventStateResponse;
  reset(): EventStateResponse;
  holdSeat(seatIdx: number, buyerId: number): BridgeOutcome<EventStateResponse>;
  releaseHold(
    seatIdx: number,
    actorId: number,
    isSystem: boolean,
  ): BridgeOutcome<EventStateResponse>;
  confirmPurchase(
    seatIdx: number,
    buyerId: number,
    idempotencyKey: string,
  ): BridgeOutcome<EventStateResponse>;
  listForResale(
    seatIdx: number,
    sellerId: number,
    askPrice: number,
  ): BridgeOutcome<EventStateResponse>;
  cancelResale(seatIdx: number, sellerId: number): BridgeOutcome<EventStateResponse>;
  buyResale(
    seatIdx: number,
    buyerId: number,
    idempotencyKey: string,
  ): BridgeOutcome<EventStateResponse>;
  checkIn(seatIdx: number): BridgeOutcome<EventStateResponse>;
  refund(seatIdx: number): BridgeOutcome<EventStateResponse>;
}

export class InMemoryEventRepository implements EventRepository {
  private readonly core: VerifiedCoreClient;
  private ledger: VerifiedLedgerHandle;
  private seatMeta: SeatMeta[];
  private appliedKeys: Set<string>;

  constructor(core: VerifiedCoreClient) {
    this.core = core;
    this.ledger = this.core.createLedger();
    this.seatMeta = [];
    this.appliedKeys = new Set();
    this.seed();
  }

  private seed(): void {
    this.seatMeta = [];
    this.appliedKeys = new Set();
    for (const s of SEED_SEATS) {
      const outcome = this.ledger.addSeat(s.seatId, s.price);
      if (outcome.ok) {
        this.seatMeta.push({ seatIdx: outcome.value, label: s.label, tier: s.tier });
      }
    }
  }

  getState(): EventStateResponse {
    return {
      eventName: DEFAULT_EVENT_NAME,
      seatMeta: [...this.seatMeta],
      ledger: this.ledger.snapshot(),
      audit: this.ledger.audit(),
      appliedIdempotencyKeys: [...this.appliedKeys],
    };
  }

  reset(): EventStateResponse {
    this.ledger.free();
    this.ledger = this.core.createLedger();
    this.seed();
    return this.getState();
  }

  holdSeat(seatIdx: number, buyerId: number): BridgeOutcome<EventStateResponse> {
    const res = this.ledger.holdSeat(seatIdx, buyerId);
    return res.ok ? { ok: true, value: this.getState() } : res;
  }

  releaseHold(
    seatIdx: number,
    actorId: number,
    isSystem: boolean,
  ): BridgeOutcome<EventStateResponse> {
    const res = this.ledger.releaseHold(seatIdx, actorId, isSystem);
    return res.ok ? { ok: true, value: this.getState() } : res;
  }

  confirmPurchase(
    seatIdx: number,
    buyerId: number,
    idempotencyKey: string,
  ): BridgeOutcome<EventStateResponse> {
    if (this.appliedKeys.has(idempotencyKey)) {
      return { ok: true, value: this.getState() };
    }
    const res = this.ledger.confirmPurchase(seatIdx, buyerId);
    if (!res.ok) {
      return res;
    }
    this.appliedKeys.add(idempotencyKey);
    return { ok: true, value: this.getState() };
  }

  listForResale(
    seatIdx: number,
    sellerId: number,
    askPrice: number,
  ): BridgeOutcome<EventStateResponse> {
    const res = this.ledger.listForResale(seatIdx, sellerId, askPrice);
    return res.ok ? { ok: true, value: this.getState() } : res;
  }

  cancelResale(seatIdx: number, sellerId: number): BridgeOutcome<EventStateResponse> {
    const res = this.ledger.cancelResale(seatIdx, sellerId);
    return res.ok ? { ok: true, value: this.getState() } : res;
  }

  buyResale(
    seatIdx: number,
    buyerId: number,
    idempotencyKey: string,
  ): BridgeOutcome<EventStateResponse> {
    if (this.appliedKeys.has(idempotencyKey)) {
      return { ok: true, value: this.getState() };
    }
    const res = this.ledger.buyResale(seatIdx, buyerId);
    if (!res.ok) {
      return res;
    }
    this.appliedKeys.add(idempotencyKey);
    return { ok: true, value: this.getState() };
  }

  checkIn(seatIdx: number): BridgeOutcome<EventStateResponse> {
    const res = this.ledger.checkIn(seatIdx);
    return res.ok ? { ok: true, value: this.getState() } : res;
  }

  refund(seatIdx: number): BridgeOutcome<EventStateResponse> {
    const res = this.ledger.refund(seatIdx);
    return res.ok ? { ok: true, value: this.getState() } : res;
  }
}
