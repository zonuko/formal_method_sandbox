import fs from "node:fs";
import path from "node:path";
import { describe, expect, it } from "vitest";

/**
 * Extension Slot: `tests/arch/custom/`
 * Put your organization / product-specific engineering guardrails here
 * (e.g., PostGIS index protection, PII logging ban, tenant-id query scoping).
 */
describe("Custom App-Specific Guardrail Example", () => {
  it("forbids console.log inside hexagonal inner domain layer", () => {
    const domainDir = path.join(process.cwd(), "packages/api/src/domain");
    for (const entry of fs.readdirSync(domainDir, { withFileTypes: true })) {
      if (!entry.isFile() || !entry.name.endsWith(".ts")) continue;
      const text = fs.readFileSync(path.join(domainDir, entry.name), "utf8");
      expect(text, entry.name).not.toMatch(/\bconsole\.log\(/);
    }
  });
});
