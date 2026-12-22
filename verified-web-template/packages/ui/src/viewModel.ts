import type { BridgeOutcome, QuotaAudit } from "@app/shared";

export function parsePositiveIntInput(raw: string): number {
  const trimmed = raw.trim();
  if (!/^\d+$/.test(trimmed)) {
    return 0;
  }
  const value = Number(trimmed);
  return Number.isSafeInteger(value) && value > 0 ? value : 0;
}

export function formatUtilizationPercent(audit: QuotaAudit): string {
  if (audit.limit === 0) {
    return "0%";
  }
  const pct = Math.floor((audit.used * 100) / audit.limit);
  return `${pct}%`;
}

export function formatReservePreviewMessage(outcome: BridgeOutcome<number>): string {
  if (outcome.ok) {
    return `VALID: Remaining after reserve = ${outcome.value.toLocaleString("en-US")}`;
  }
  return `BLOCKED BY VERIFIED CORE: ${outcome.error}`;
}
