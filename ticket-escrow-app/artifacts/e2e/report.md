# E2E Runtime Verification Report

- Date: 2026-12-19T15:08:31.601Z
- Result: **PASS**

## Verified User Flows
1. Verified all `specs/feature-map.json` UI elements are mounted and visible.
2. Alice held & confirmed S-1 (¥12,000); live audit confirmed Escrow Held = ¥12,000.
3. Browser WASM & API both blocked scalper resale ask ¥15,000 (> ¥12,000 face value).
4. Bob bought resale at ¥10,000 and Organizer completed Check-In; Escrow settled to ¥0, Organizer Payable ¥10,800, Platform Fee ¥1,700, all 4 invariant badges PASS.

## Captured Screenshots (for Human UX Review)
- `artifacts/e2e/screenshots/01-primary-issued.png`
- `artifacts/e2e/screenshots/02-scalper-blocked.png`
- `artifacts/e2e/screenshots/03-resale-and-checkin-settled.png`
