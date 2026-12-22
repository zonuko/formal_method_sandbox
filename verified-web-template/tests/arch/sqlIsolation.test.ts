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

describe("Core Boundary: Raw SQL Isolation & Migration Safety", () => {
  const queriesDir = path.join(root, "packages/api/src/db/queries");

  it("forbids raw SQL outside packages/api/src/db/queries/", () => {
    const files = [
      ...collectTsFiles(path.join(root, "packages/shared/src")),
      ...collectTsFiles(path.join(root, "packages/api/src")),
      ...collectTsFiles(path.join(root, "packages/ui/src")),
    ];
    for (const file of files) {
      if (file.startsWith(queriesDir)) continue;
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/\bSELECT\s+.+\s+FROM\b/i);
      expect(text, file).not.toMatch(/\bINSERT\s+INTO\b/i);
      expect(text, file).not.toMatch(/\bCREATE\s+TABLE\b/i);
    }
  });

  it("forbids destructive DDL (DROP TABLE / TRUNCATE) and requires PRIMARY KEY in schema queries", () => {
    const queryFiles = collectTsFiles(queriesDir);
    expect(queryFiles.length).toBeGreaterThan(0);
    for (const file of queryFiles) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/\bDROP\s+TABLE\b/i);
      expect(text, file).not.toMatch(/\bTRUNCATE\s+TABLE\b/i);
      if (/\bCREATE\s+TABLE\b/i.test(text)) {
        expect(text, file).toMatch(/\bPRIMARY\s+KEY\b/i);
      }
    }
  });
});
