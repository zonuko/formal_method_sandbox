import type { QuotaAudit } from "@app/shared";

export interface InvariantViolationEvent {
  operation: string;
  audit: QuotaAudit;
  timestampIso: string;
}

/**
 * Secondary Port: Production Runtime Observability for Trust Boundary breaches.
 * If external DB corruption or a boundary assumption violation ever causes an
 * invariant check to fail at runtime, this port emits a structured alert.
 */
export interface AuditObserverPort {
  onInvariantViolation(event: InvariantViolationEvent): void;
}
