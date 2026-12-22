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

describe("Core Boundary: Strict Hexagonal Architecture (Ports & Adapters)", () => {
  it("packages/shared has no dependency on api, ui, react, hono, node:*, or DOM", () => {
    const files = collectTsFiles(path.join(root, "packages/shared/src"));
    expect(files.length).toBeGreaterThan(0);
    for (const file of files) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/from\s+["'](?:react|hono|node:|@app\/(?:api|ui))/);
      expect(text, file).not.toMatch(/\b(?:window|document)\./);
    }
  });

  it("packages/api/src/domain and ports depend ONLY on ports & @app/shared (zero adapters/hono/node/db)", () => {
    const innerFiles = [
      ...collectTsFiles(path.join(root, "packages/api/src/domain")),
      ...collectTsFiles(path.join(root, "packages/api/src/ports")),
    ];
    expect(innerFiles.length).toBeGreaterThan(0);
    for (const file of innerFiles) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/from\s+["'](?:hono|@hono\/|node:|react|@app\/ui)/);
      expect(text, file).not.toMatch(/from\s+["'][^"']*(?:adapters|db\/queries|entry\.)/);
    }
  });

  it("packages/api/src/adapters/primary does not import secondary adapters or raw db queries directly", () => {
    const primaryFiles = collectTsFiles(path.join(root, "packages/api/src/adapters/primary"));
    expect(primaryFiles.length).toBeGreaterThan(0);
    for (const file of primaryFiles) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/from\s+["'][^"']*(?:adapters\/secondary|db\/queries)/);
    }
  });

  it("packages/ui has no dependency on api, hono, or Node built-ins", () => {
    const uiFiles = collectTsFiles(path.join(root, "packages/ui/src"));
    expect(uiFiles.length).toBeGreaterThan(0);
    for (const file of uiFiles) {
      const text = fs.readFileSync(file, "utf8");
      expect(text, file).not.toMatch(/from\s+["'](?:hono|@hono\/|node:|@app\/api)/);
    }
  });
});
