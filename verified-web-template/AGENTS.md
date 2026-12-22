# AGENTS.md

This project is a **Verification-First Hexagonal Web App Template** (`TypeScript Shell × Rust/WASM Verus Core`).
Rules live in executable gates (`verification.policy.json`, `crates/xtask`, `tools/`, `tests/arch/`), not long prose here.

## Golden Gate

```bash
npm run wasm:build   # when crates/verified-core or crates/wasm-bridge changes
npm run verify:fast  # quick feedback loop (Core Guards + fast policy gates)
npm run verify:pr    # required before marking a task or PR complete
npm run verify:deep  # includes heavy/model-checking gates (e.g., TLA+)
```

## Non-Negotiable Rules

1. **Respect Hexagonal Architecture**: `packages/api/src/domain` and `ports` must never import HTTP frameworks, DB adapters, Node APIs, or Cloudflare APIs.
2. **Keep Core Domain Invariants in `crates/verified-core`**: Never duplicate critical state transitions or numeric invariants in `wasm-bridge`, `api`, or `ui`.
3. **Never disable Core Guards or cheat**: No `assume()`, `admit()`, `#[allow(...)]`, `@ts-ignore`, `eslint-disable`, or `.skip(`.
4. **Promote recurring mistakes into `tests/arch/custom/` or `crates/xtask`** instead of adding prose instructions here.
