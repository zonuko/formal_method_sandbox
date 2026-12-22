import { useState } from "react";
import type { ActorRole, VerifiedCoreClient, WorkspaceSnapshot } from "@app/shared";
import { postWorkspace } from "./apiClient.js";
import {
  formatReservePreviewMessage,
  formatUtilizationPercent,
  parsePositiveIntInput,
} from "./viewModel.js";

interface AppProps {
  initialSnapshot: WorkspaceSnapshot;
  coreClient: VerifiedCoreClient;
}

const ROLES: readonly ActorRole[] = ["Owner", "Admin", "Outsider"];

export function App({ initialSnapshot, coreClient }: AppProps) {
  const [snapshot, setSnapshot] = useState<WorkspaceSnapshot>(initialSnapshot);
  const [role, setRole] = useState<ActorRole>("Owner");
  const [amountInput, setAmountInput] = useState<string>("250");
  const [opSeq, setOpSeq] = useState<number>(1);
  const [feedback, setFeedback] = useState<{ kind: "idle" | "ok" | "err"; text: string }>({
    kind: "idle",
    text: "Ready. Verified Core (Verus -> WASM) drives both UI preview and API state.",
  });

  const parsedAmount = parsePositiveIntInput(amountInput);
  const preview = coreClient.previewReserve(snapshot.audit.remaining, parsedAmount);

  async function runAction(
    label: string,
    endpoint: string,
    payload?: Record<string, unknown>,
  ): Promise<void> {
    const outcome = await postWorkspace(endpoint, payload);
    setOpSeq((n) => n + 1);
    if (outcome.ok) {
      setSnapshot(outcome.snapshot);
      setFeedback({ kind: "ok", text: `OK [${label}] -> status=${outcome.snapshot.status}` });
    } else {
      setFeedback({ kind: "err", text: `REJECTED [${label}]: ${outcome.error}` });
    }
  }

  return (
    <div className="shell">
      <header className="header">
        <div>
          <h1 className="title">Verified Web App Template</h1>
          <p className="subtitle">
            Hexagonal TypeScript Shell (Node / Cloudflare) × Rust/WASM Verus Core
          </p>
        </div>
        <div className="row" data-feature="role-switcher" data-testid="role-switcher">
          {ROLES.map((r) => (
            <button
              key={r}
              type="button"
              data-testid={`role-${r}`}
              className={`btn ${role === r ? "btn-active" : ""}`}
              onClick={() => setRole(r)}
            >
              {r}
            </button>
          ))}
          <button
            type="button"
            data-testid="btn-reset"
            className="btn btn-danger"
            onClick={() => void runAction("Reset", "reset")}
          >
            Reset
          </button>
        </div>
      </header>

      <div
        className={`banner ${
          feedback.kind === "ok" ? "banner-ok" : feedback.kind === "err" ? "banner-err" : ""
        }`}
        data-feature="action-feedback"
        data-testid="action-feedback"
      >
        {feedback.text}
      </div>

      <main className="grid">
        <section className="panel" data-feature="workflow-panel" data-testid="workflow-panel">
          <h2 className="panel-title">
            Workflow Status: <span data-testid="status-value">{snapshot.status}</span>
          </h2>
          <div className="row">
            <button
              type="button"
              data-testid="btn-publish"
              className="btn"
              onClick={() => void runAction("Publish", "transition", { role, action: "Publish" })}
            >
              Publish (Draft -&gt; Active)
            </button>
            <button
              type="button"
              data-testid="btn-archive"
              className="btn btn-danger"
              onClick={() => void runAction("Archive", "transition", { role, action: "Archive" })}
            >
              Archive (Active -&gt; Archived)
            </button>
          </div>

          <div className="row">
            <input
              type="text"
              inputMode="numeric"
              className="input"
              data-testid="quota-amount-input"
              value={amountInput}
              onChange={(e) => setAmountInput(e.target.value)}
              aria-label="Quota Amount"
            />
            <button
              type="button"
              data-testid="btn-reserve"
              className="btn"
              onClick={() =>
                void runAction("Reserve", "quota/reserve", {
                  amount: parsedAmount,
                  idempotencyKey: `reserve-${opSeq}`,
                })
              }
            >
              Reserve
            </button>
            <button
              type="button"
              data-testid="btn-release"
              className="btn"
              onClick={() =>
                void runAction("Release", "quota/release", {
                  amount: parsedAmount,
                  idempotencyKey: `release-${opSeq}`,
                })
              }
            >
              Release
            </button>
          </div>
          <div className="mono" data-feature="wasm-preview" data-testid="wasm-preview">
            {formatReservePreviewMessage(preview)}
          </div>
        </section>

        <section className="panel" data-feature="audit-panel" data-testid="audit-panel">
          <h2 className="panel-title">Live Invariant Audit</h2>
          <div className="metric-grid">
            <div className="metric">
              <span className="metric-label">Limit</span>
              <span className="metric-value" data-testid="audit-limit">
                {snapshot.audit.limit}
              </span>
            </div>
            <div className="metric">
              <span className="metric-label">
                Used ({formatUtilizationPercent(snapshot.audit)})
              </span>
              <span className="metric-value" data-testid="audit-used">
                {snapshot.audit.used}
              </span>
            </div>
            <div className="metric">
              <span className="metric-label">Remaining</span>
              <span className="metric-value" data-testid="audit-remaining">
                {snapshot.audit.remaining}
              </span>
            </div>
          </div>
          <div className="row">
            <span className="badge" data-testid="inv-conservation">
              Conservation: {snapshot.audit.conservation_holds ? "PASS" : "FAIL"}
            </span>
            <span className="badge" data-testid="inv-js-safe">
              JS 53-bit Safe: {snapshot.audit.js_safe_integer_holds ? "PASS" : "FAIL"}
            </span>
          </div>
        </section>
      </main>
    </div>
  );
}
