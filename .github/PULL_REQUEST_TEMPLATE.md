## Summary

<!-- Describe WHAT behavior, contract, or UX changed and WHY (avoid explaining line-by-line code mechanics). -->

## Verification-First Review Checklist

> **Review Principle**: When all deterministic CI gates are green, do **not** read implementation code line-by-line. Base the merge decision on the auto-posted **PR Review Packet** comment and the three checks below.

### 1. Verification Evidence & Contract Changes
- [ ] CI **PR Review Packet** confirms all gates are green (`verify:fast`, Verus, TLA+, PBT, Playwright E2E)
- [ ] Any changes to **contracts / behavior** (`Extracted Verus Contract Diff`, `artifacts/state-chart.md`, `specs/feature-map.json`, `specs/TicketEscrow.tla`, or Golden Examples) match intended business requirements

### 2. High-Attention Alerts (Only when flagged by PR Review Packet)
- [ ] **Guardrails / Meta-Review**: If flagged, confirmed no lint rule, cheat guard, CI gate, or `requires`/`ensures` contract was weakened
- [ ] **Trust Boundary**: If flagged, confirmed external assumptions (serialization/locking, idempotency persistence, auth extraction, 53-bit JS/WASM boundary) still hold

### 3. Runtime & UX Evidence
- [ ] Reviewed `e2e-evidence` artifact (E2E user flows + screenshots) when UI or user-facing behavior changed
