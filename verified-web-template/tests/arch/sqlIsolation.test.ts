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
    } else if (entry.name.endsWith(".ts") || entry.name.endsWith(".tsx")) {
      out.push(full);
    }
  }
  return out;
}

describe("Core Boundary: Raw SQL Isolation", () => {
  it("forbids raw SQL outside packages/api/src/db/queries/", () => {
    const allowedDir = path.join(root, "packages/api/src/db/queries");
    const files = [
      ...collectTsFiles(path.join(root, "packages/shared/src")),
      ...collectTsFiles(path.join(root, "packages/api/src")),
      ...collectTsFiles(path.join(root, "packages/ui/src")),
    ];
    for (const file of files) {
      if (file.startsWith(allowedDir)) continue;
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/\bSELECT\s+.+\s+FROM\b/i);
      expect(text, file).not.toMatch(/\bINSERT\s+INTO\b/i);
      expect(text, file).not.toMatch(/\bCREATE\s+TABLE\b/i);
    }
  });
});
