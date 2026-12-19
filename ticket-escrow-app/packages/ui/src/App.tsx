import { useState } from "react";
import {
  DEMO_ACTORS,
  type ActorIdentity,
  type EventStateResponse,
  type VerifiedCoreClient,
} from "@ticket-escrow/shared";
import { postResetEvent, postSeatAction } from "./apiClient.js";

interface AppProps {
  initialState: EventStateResponse;
  coreClient: VerifiedCoreClient;
}

function formatYen(amount: number): string {
  return `¥${amount.toLocaleString("ja-JP")}`;
}

function formatOwner(ownerId: number): string {
  if (ownerId === 0) return "Unassigned";
  const found = DEMO_ACTORS.find((a) => a.id === ownerId);
  return found ? found.name : `User #${ownerId}`;
}

export function App({ initialState, coreClient }: AppProps) {
  const [eventState, setEventState] = useState<EventStateResponse>(initialState);
  const [selectedIdx, setSelectedIdx] = useState<number>(0);
  const [actor, setActor] = useState<ActorIdentity>(DEMO_ACTORS[0] as ActorIdentity);
  const [resaleInput, setResaleInput] = useState<string>("9000");
  const [opCounter, setOpCounter] = useState<number>(1);
  const [feedback, setFeedback] = useState<{ kind: "idle" | "ok" | "err"; text: string }>({
    kind: "idle",
    text: "Ready. All domain transitions and pricing rules run through Verus-proven WASM.",
  });

  const selectedSeat = eventState.ledger.seats[selectedIdx];
  const selectedMeta = eventState.seatMeta[selectedIdx];

  const parsedAsk = /^\d+$/.test(resaleInput.trim()) ? Number(resaleInput.trim()) : 0;
  const resalePreview =
    selectedSeat !== undefined
      ? coreClient.previewResale(selectedSeat.face_price, parsedAsk)
      : null;

  async function runAction(
    label: string,
    endpoint: string,
    payload: Record<string, unknown>,
  ): Promise<void> {
    const outcome = await postSeatAction(selectedIdx, endpoint, payload);
    setOpCounter((c) => c + 1);
    if (outcome.ok) {
      setEventState(outcome.state);
      setFeedback({
        kind: "ok",
        text: `OK [${label}] on ${selectedMeta?.label ?? `#${selectedIdx}`} as ${actor.name}`,
      });
    } else {
      setFeedback({
        kind: "err",
        text: `REJECTED [${label}]: ${outcome.error}`,
      });
    }
  }

  async function handleReset(): Promise<void> {
    const next = await postResetEvent();
    setEventState(next);
    setFeedback({ kind: "ok", text: "Event ledger reset to initial 12 seats." });
  }

  const audit = eventState.audit;

  return (
    <div className="app-shell">
      <header className="top-header">
        <div>
          <h1 className="brand-title">{eventState.eventName}</h1>
          <p className="brand-subtitle">
            TypeScript Shell (React + Hono) × Rust/WASM Verus-Verified Core
          </p>
        </div>
        <div className="actor-bar" data-feature="actor-switcher" data-testid="actor-switcher">
          {DEMO_ACTORS.map((candidate) => (
            <button
              key={candidate.id}
              type="button"
              data-testid={`actor-btn-${candidate.id}`}
              className={`btn ${actor.id === candidate.id ? "btn-active" : ""}`}
              onClick={() => setActor(candidate)}
            >
              {candidate.name}
            </button>
          ))}
          <button
            type="button"
            data-testid="reset-event-btn"
            className="btn btn-danger"
            onClick={() => void handleReset()}
          >
            Reset
          </button>
        </div>
      </header>

      <div
        className={`feedback-banner ${
          feedback.kind === "ok" ? "feedback-ok" : feedback.kind === "err" ? "feedback-err" : ""
        }`}
        data-feature="action-feedback"
        data-testid="action-feedback"
      >
        {feedback.text}
      </div>

      <main className="main-grid">
        <section className="panel" data-feature="seat-map" data-testid="seat-map">
          <h2 className="panel-title">Interactive Seat Map (12 Seats)</h2>
          <div className="stage-banner">MAIN STAGE</div>
          <div className="seat-grid">
            {eventState.ledger.seats.map((seat, idx) => {
              const meta = eventState.seatMeta[idx];
              return (
                <button
                  key={seat.seat_id}
                  type="button"
                  data-testid={`seat-card-${idx}`}
                  className={`seat-card ${selectedIdx === idx ? "seat-card-selected" : ""}`}
                  onClick={() => setSelectedIdx(idx)}
                >
                  <span className="seat-label">{meta?.label ?? `Seat ${idx}`}</span>
                  <span className={`badge status-${seat.status}`}>{seat.status}</span>
                  <span className="seat-price">{formatYen(seat.face_price)}</span>
                  <span className="seat-owner">
                    {seat.status === "ListedForResale"
                      ? `Ask ${formatYen(seat.listed_price)}`
                      : formatOwner(seat.owner_id)}
                  </span>
                </button>
              );
            })}
          </div>
        </section>

        <div className="panel">
          <section data-feature="seat-inspector" data-testid="seat-inspector">
            <h2 className="panel-title">
              Seat Inspector: {selectedMeta?.label ?? "-"} ({selectedSeat?.status ?? "-"})
            </h2>
            {selectedSeat !== undefined && (
              <div className="mono-text">
                Face: {formatYen(selectedSeat.face_price)} | Owner:{" "}
                {formatOwner(selectedSeat.owner_id)} | Paid: {formatYen(selectedSeat.paid_amount)}
              </div>
            )}

            <div className="action-row">
              <button
                type="button"
                data-testid="btn-hold"
                className="btn"
                onClick={() => void runAction("Hold", "hold", { actorId: actor.id })}
              >
                Hold Seat
              </button>
              <button
                type="button"
                data-testid="btn-confirm"
                className="btn btn-success"
                onClick={() =>
                  void runAction("ConfirmPurchase", "confirm", {
                    actorId: actor.id,
                    idempotencyKey: `confirm-${selectedIdx}-${actor.id}-${opCounter}`,
                  })
                }
              >
                Confirm Purchase
              </button>
              <button
                type="button"
                data-testid="btn-release"
                className="btn"
                onClick={() =>
                  void runAction(actor.isSystem ? "ExpireHold" : "ReleaseHold", "release", {
                    actorId: actor.id,
                    isSystem: actor.isSystem,
                  })
                }
              >
                {actor.isSystem ? "Expire Hold (System)" : "Release Hold"}
              </button>
              <button
                type="button"
                data-testid="btn-cancel-resale"
                className="btn"
                onClick={() =>
                  void runAction("CancelResale", "resale/cancel", {
                    actorId: actor.id,
                  })
                }
              >
                Cancel Resale
              </button>
              <button
                type="button"
                data-testid="btn-buy-resale"
                className="btn btn-success"
                onClick={() =>
                  void runAction("BuyResale", "resale/buy", {
                    actorId: actor.id,
                    idempotencyKey: `resale-${selectedIdx}-${actor.id}-${opCounter}`,
                  })
                }
              >
                Buy Resale
              </button>
              <button
                type="button"
                data-testid="btn-checkin"
                className="btn"
                onClick={() =>
                  void runAction("CheckIn", "checkin", {
                    isOrganizer: actor.isOrganizer,
                  })
                }
              >
                Check-In (Gate)
              </button>
              <button
                type="button"
                data-testid="btn-refund"
                className="btn btn-danger"
                onClick={() =>
                  void runAction("Refund", "refund", {
                    isOrganizer: actor.isOrganizer,
                  })
                }
              >
                Refund
              </button>
            </div>
          </section>

          <section
            className="preview-box"
            data-feature="resale-preview-box"
            data-testid="resale-preview-box"
          >
            <h3 className="panel-title">Official Resale (WASM Live Price-Cap Check)</h3>
            <div className="input-row">
              <input
                type="text"
                inputMode="numeric"
                className="price-input"
                data-testid="resale-price-input"
                value={resaleInput}
                onChange={(e) => setResaleInput(e.target.value)}
                aria-label="Resale Ask Price"
              />
              <button
                type="button"
                data-testid="btn-list-resale"
                className="btn"
                onClick={() =>
                  void runAction("ListForResale", "resale/list", {
                    actorId: actor.id,
                    askPrice: parsedAsk,
                  })
                }
              >
                List for Resale
              </button>
            </div>
            <div className="mono-text" data-testid="resale-preview-output">
              {resalePreview === null
                ? "Select a seat"
                : resalePreview.ok
                  ? `VALID (<= Face): Fee ${formatYen(resalePreview.value.platform_fee)} (5%) | Seller Payout ${formatYen(resalePreview.value.seller_payout)}`
                  : `BLOCKED BY VERIFIED CORE: ${resalePreview.error}`}
            </div>
          </section>

          <section data-feature="audit-panel" data-testid="audit-panel">
            <h3 className="panel-title">Live Formal Invariant Audit</h3>
            <div className="audit-grid">
              <div className="audit-metric">
                <span className="audit-label">Total Buyer Paid</span>
                <span className="audit-value" data-testid="audit-total-paid">
                  {formatYen(audit.total_buyer_paid)}
                </span>
              </div>
              <div className="audit-metric">
                <span className="audit-label">Escrow Held</span>
                <span className="audit-value" data-testid="audit-escrow-held">
                  {formatYen(audit.escrow_held)}
                </span>
              </div>
              <div className="audit-metric">
                <span className="audit-label">Organizer Payable</span>
                <span className="audit-value" data-testid="audit-organizer">
                  {formatYen(audit.organizer_payable)}
                </span>
              </div>
              <div className="audit-metric">
                <span className="audit-label">Platform Fee</span>
                <span className="audit-value" data-testid="audit-fee">
                  {formatYen(audit.platform_fee_total)}
                </span>
              </div>
              <div className="audit-metric">
                <span className="audit-label">Seller Payout (Resale)</span>
                <span className="audit-value" data-testid="audit-seller">
                  {formatYen(audit.seller_payout_total)}
                </span>
              </div>
              <div className="audit-metric">
                <span className="audit-label">Refunded</span>
                <span className="audit-value" data-testid="audit-refunded">
                  {formatYen(audit.refunded_total)}
                </span>
              </div>
            </div>

            <div className="invariant-list">
              <div className="invariant-item">
                <span>Seat Conservation ({audit.total_seats} seats)</span>
                <span className="badge status-Available" data-testid="inv-seat">
                  {audit.seat_conservation_holds ? "PASS" : "FAIL"}
                </span>
              </div>
              <div className="invariant-item">
                <span>Double-Entry Accounting Conservation</span>
                <span className="badge status-Available" data-testid="inv-acct">
                  {audit.accounting_conservation_holds ? "PASS" : "FAIL"}
                </span>
              </div>
              <div className="invariant-item">
                <span>Escrow == Active Issued/Listed Seats</span>
                <span className="badge status-Available" data-testid="inv-escrow">
                  {audit.escrow_matches_seats ? "PASS" : "FAIL"}
                </span>
              </div>
              <div className="invariant-item">
                <span>JS 53-bit Safe Integer Bound</span>
                <span className="badge status-Available" data-testid="inv-js-safe">
                  {audit.js_safe_integer_holds ? "PASS" : "FAIL"}
                </span>
              </div>
            </div>
          </section>
        </div>
      </main>
    </div>
  );
}
