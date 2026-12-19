import fs from "node:fs";
import path from "node:path";
import { describe, expect, it } from "vitest";

const root = process.cwd();

function collectTsxFiles(dir: string): string[] {
  if (!fs.existsSync(dir)) return [];
  const out: string[] = [];
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      out.push(...collectTsxFiles(full));
    } else if (entry.name.endsWith(".tsx")) {
      out.push(full);
    }
  }
  return out;
}

describe("L1 Architecture: UI Design Token Isolation", () => {
  it("forbids hardcoded HEX colors and inline style objects in TSX files", () => {
    const tsxFiles = collectTsxFiles(path.join(root, "packages/ui/src"));
    expect(tsxFiles.length).toBeGreaterThan(0);

    for (const file of tsxFiles) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/#[0-9a-fA-F]{3,8}\b/);
      expect(text, file).not.toMatch(/style=\{\{/);
    }
  });
});
