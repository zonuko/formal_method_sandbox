import type { AuditObserverPort, InvariantViolationEvent } from "../../ports/auditObserverPort.js";

/** Secondary Adapter: Structured runtime alert logger for production observability. */
export class ConsoleAuditObserver implements AuditObserverPort {
  onInvariantViolation(event: InvariantViolationEvent): void {
    console.error(
      JSON.stringify({
        level: "fatal",
        event: "INVARIANT_VIOLATION",
        operation: event.operation,
        audit: event.audit,
        timestampIso: event.timestampIso,
      }),
    );
  }
}
