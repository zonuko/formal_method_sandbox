# AGENTS.md

This repository is a Software Factory template (**TypeScript Shell × Rust/WASM Verus-Verified Core × 6-Layer Deterministic Gates**).
Do not add prose coding rules here if they can be encoded in `crates/xtask`, `tools/`, `tests/arch/`, `eslint.config.mjs`, or `crates/verified-core`.

## Golden Gate (Required before completing any task)

```bash
npm run wasm:build   # whenever crates/verified-core or crates/wasm-bridge changes
npm run verify:pr    # Fast Gate (L1-L4a) + Verus (L6) + PBT (L4b) + UI build + Playwright E2E (L5)
npm run verify:tla   # whenever specs/TicketEscrow.tla changes
```

## Non-Negotiable Rules

1. **All domain state transitions, fee/refund arithmetic, and invariants live ONLY in `crates/verified-core`.**
   - Never duplicate fee percentages or state rules in `crates/wasm-bridge`, `packages/api`, or `packages/ui`.
2. **Never bypass or weaken guards.**
   - Forbidden: `assume()`, `admit()`, `external_body`, `#[allow(...)]`, `@ts-ignore`, `eslint-disable`, `.skip(`.
3. **Keep generated artifacts synchronized.**
   - Run `npm run statechart` whenever state transitions change; `npm run statechart:check` enforces freshness.
   - Keep `specs/feature-map.json` and UI `data-feature` / `data-testid` synchronized.
4. **Gardening principle.**
   - If a bug or mistake slips past the gates, promote the check into `crates/xtask`, `tests/arch/`, or `tests/` instead of adding prose here.
