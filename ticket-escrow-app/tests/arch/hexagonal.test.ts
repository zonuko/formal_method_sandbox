import fs from "node:fs";
import path from "node:path";
import { describe, expect, it } from "vitest";

const root = process.cwd();

function collectTsFiles(dir: string): string[] {
  if (!fs.existsSync(dir)) return [];
  const out: string[] = [];
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      out.push(...collectTsFiles(full));
    } else if (/\.(ts|tsx)$/.test(entry.name)) {
      out.push(full);
    }
  }
  return out;
}

describe("L1 Architecture: Hexagonal & Domain Purity Boundaries", () => {
  it("packages/shared has no dependency on api, ui, react, hono, or DOM", () => {
    const files = collectTsFiles(path.join(root, "packages/shared/src"));
    expect(files.length).toBeGreaterThan(0);
    for (const file of files) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/from\s+["'](?:react|hono|node:|@ticket-escrow\/(?:api|ui))/);
      expect(text, file).not.toMatch(/\b(?:window|document)\./);
    }
  });

  it("packages/api has no dependency on ui, react, or DOM globals", () => {
    const files = collectTsFiles(path.join(root, "packages/api/src"));
    expect(files.length).toBeGreaterThan(0);
    for (const file of files) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/from\s+["'](?:react|react-dom|@ticket-escrow\/ui)/);
      expect(text, file).not.toMatch(/\b(?:window|document)\./);
    }
  });

  it("packages/ui has no dependency on api, hono, or Node built-ins", () => {
    const files = collectTsFiles(path.join(root, "packages/ui/src"));
    expect(files.length).toBeGreaterThan(0);
    for (const file of files) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/from\s+["'](?:hono|node:|@ticket-escrow\/api)/);
    }
  });

  it("TypeScript shell does not re-implement fee arithmetic outside verified-core", () => {
    const shellFiles = [
      ...collectTsFiles(path.join(root, "packages/api/src")),
      ...collectTsFiles(path.join(root, "packages/ui/src")),
    ];
    for (const file of shellFiles) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/PRIMARY_FEE_BPS|RESALE_FEE_BPS|REFUND_FEE_CAP/);
      expect(text, file).not.toMatch(/\*\s*0\.(?:05|1|10|9|95)\b/);
    }
  });
});
