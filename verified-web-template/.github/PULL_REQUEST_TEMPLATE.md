## Summary

<!-- Describe WHAT behavior, contract, or policy changed and WHY. -->

## Verification-First Review Checklist

> When all deterministic CI gates are green, review the auto-posted **PR Review Packet** (Verification Evidence, Active Policy, Contract Diff, Alerts, and E2E screenshots) instead of reading implementation code line-by-line.

- [ ] **Verification Evidence**: All gates required by `verification.policy.json` are PASS
- [ ] **High-Attention Alerts**: If Guardrails/Policy or Trust Boundary were flagged, verified no guard was weakened and external assumptions still hold
- [ ] **Contracts & UX**: Extracted Verus contract diff, `artifacts/state-chart.md`, and `e2e-evidence` screenshots match intended behavior
