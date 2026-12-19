import fs from "node:fs";
import path from "node:path";

const root = process.cwd();
const scanDirs = ["packages/shared/src", "packages/api/src", "packages/ui/src", "tests"];

const forbiddenTokens = [
  "@ts-ignore",
  "@ts-expect-error",
  "@ts-nocheck",
  "eslint-disable",
  "oxlint-disable",
  "test.skip(",
  "it.skip(",
  "describe.skip(",
  "test.only(",
  "it.only(",
  "describe.only(",
  "TODO",
  "FIXME",
  "HACK",
];

function collectFiles(dir, out) {
  if (!fs.existsSync(dir)) return;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      collectFiles(full, out);
    } else if (/\.(ts|tsx|mjs|js)$/.test(entry.name)) {
      out.push(full);
    }
  }
}

const files = [];
for (const rel of scanDirs) {
  collectFiles(path.join(root, rel), files);
}

const violations = [];
for (const file of files) {
  const relPath = path.relative(root, file);
  const content = fs.readFileSync(file, "utf8");
  const lines = content.split(/\r?\n/);
  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i] ?? "";
    for (const token of forbiddenTokens) {
      if (line.includes(token)) {
        violations.push(`[ts-cheat-guard] ${relPath}:${i + 1} contains forbidden token "${token}"`);
      }
    }
  }
}

if (violations.length > 0) {
  for (const v of violations) {
    console.error(v);
  }
  process.exit(1);
}

console.log(`guard:ts passed (${files.length} files checked, 0 cheat/skip tokens).`);
