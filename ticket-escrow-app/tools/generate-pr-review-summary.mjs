import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const appRoot = process.cwd();
const repoRoot = execGit(["rev-parse", "--show-toplevel"]) ?? appRoot;

function execGit(args, cwd = appRoot) {
  try {
    return execFileSync("git", args, {
      cwd,
      encoding: "utf8",
      stdio: ["ignore", "pipe", "ignore"],
    }).trim();
  } catch {
    return null;
  }
}

function parseArgs(argv) {
  let baseRef = null;
  let outFile = path.join(appRoot, "artifacts/pr-review-summary.md");
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--base" && argv[i + 1]) {
      baseRef = argv[i + 1];
      i += 1;
    } else if (arg === "--out" && argv[i + 1]) {
      outFile = path.resolve(appRoot, argv[i + 1]);
      i += 1;
    }
  }
  return { baseRef, outFile };
}

function readIfExists(filePath) {
  if (!fs.existsSync(filePath)) return null;
  return fs.readFileSync(filePath, "utf8");
}

function parseVerusSummary(text) {
  if (!text) return { status: "NOT RUN", detail: "verus-report.txt not found" };
  const exitMatch = text.match(/ExitCode:\s*(\d+)/);
  const exitCode = exitMatch ? Number(exitMatch[1]) : 1;
  const matches = [
    ...text.matchAll(/verification results::\s*(\d+)\s+verified,\s*(\d+)\s+errors/g),
  ];
  const coreResult = matches.length > 0 ? matches[matches.length - 1] : null;
  if (coreResult) {
    const verified = coreResult[1];
    const errors = coreResult[2];
    return {
      status: exitCode === 0 && errors === "0" ? "PASS" : "FAIL",
      detail: `${verified} verified, ${errors} errors (verified-core)`,
    };
  }
  return {
    status: exitCode === 0 ? "PASS" : "FAIL",
    detail: `ExitCode ${exitCode}`,
  };
}

function parseTlaSummary(text) {
  if (!text) return { status: "NOT RUN", detail: "tla-report.txt not found" };
  const exitMatch = text.match(/ExitCode:\s*(\d+)/);
  const exitCode = exitMatch ? Number(exitMatch[1]) : 1;
  const statesMatch = text.match(/(\d+)\s+states generated,\s+(\d+)\s+distinct states found/);
  const noErr = text.includes("No error has been found.");
  const statesInfo = statesMatch
    ? `${statesMatch[2]} distinct states (${statesMatch[1]} generated)`
    : "completed";
  return {
    status: exitCode === 0 && noErr ? "PASS" : "FAIL",
    detail: noErr ? `${statesInfo}, 0 errors` : `ExitCode ${exitCode}`,
  };
}

function parseE2eSummary(text) {
  if (!text) return { status: "NOT RUN", flows: [], screenshots: [] };
  const passed = text.includes("Result: **PASS**");
  const flows = text
    .split(/\r?\n/)
    .filter((line) => /^\d+\.\s+/.test(line.trim()))
    .map((line) => line.trim());
  const screenshots = text
    .split(/\r?\n/)
    .filter((line) => line.trim().startsWith("- `artifacts/e2e/screenshots/"))
    .map((line) => line.trim());
  return { status: passed ? "PASS" : "FAIL", flows, screenshots };
}

function resolveDiffRange(explicitBase) {
  if (explicitBase) {
    const mergeBase = execGit(["merge-base", explicitBase, "HEAD"]);
    if (mergeBase) return `${mergeBase}..HEAD`;
    return `${explicitBase}..HEAD`;
  }
  const hasPrev = execGit(["rev-parse", "--verify", "HEAD~1"]);
  return hasPrev ? "HEAD~1..HEAD" : null;
}

function getChangedFiles(diffRange) {
  const fromDiff = diffRange ? execGit(["diff", "--name-only", diffRange]) : null;
  const working = execGit(["status", "--porcelain"]);
  const set = new Set();
  if (fromDiff) {
    for (const line of fromDiff.split(/\r?\n/)) {
      if (line.trim()) set.add(line.trim());
    }
  }
  if (!diffRange && working) {
    for (const line of working.split(/\r?\n/)) {
      const file = line.slice(3).trim();
      if (file) set.add(file);
    }
  }
  return [...set].sort();
}

function extractContractDiffLines(diffRange) {
  if (!diffRange) return [];
  const coreRel = path
    .relative(repoRoot, path.join(appRoot, "crates/verified-core/src"))
    .replaceAll("\\", "/");
  const rawDiff = execGit(["diff", "-U0", diffRange, "--", coreRel], repoRoot);
  if (!rawDiff) return [];

  const contractPattern =
    /^[+-]\s*(?:pub\s+(?:open\s+|closed\s+)?(?:spec\s+fn|proof\s+fn|fn|const|enum|struct)|requires\b|ensures\b|invariant\b|&&&|\|\|\||==>|old\(|final\()/;
  const out = [];
  let currentFile = "";
  for (const line of rawDiff.split(/\r?\n/)) {
    if (line.startsWith("+++ b/")) {
      currentFile = line.slice(6);
      continue;
    }
    if (line.startsWith("+++") || line.startsWith("---")) continue;
    if (contractPattern.test(line)) {
      out.push(`${currentFile}: ${line}`);
    }
  }
  return out.slice(0, 60);
}

const GUARDRAIL_PATTERNS = [
  /crates\/xtask\//,
  /tools\//,
  /tests\/arch\//,
  /eslint\.config\.mjs$/,
  /\.oxlintrc\.json$/,
  /\.oxfmtrc\.json$/,
  /ticket-escrow-app\/package\.json$/,
  /\.github\/workflows\/ticket_escrow_ci\.yml$/,
  /\.github\/CODEOWNERS$/,
];

const TRUST_BOUNDARY_PATTERNS = [
  /crates\/wasm-bridge\//,
  /packages\/shared\/src\/wasmClient\.ts$/,
  /packages\/api\/src\/adapters\//,
  /packages\/api\/src\/app\.ts$/,
  /packages\/api\/src\/db\/queries\//,
  /packages\/api\/src\/wasmLoader\.ts$/,
];

const BEHAVIOR_SPEC_PATTERNS = [
  /artifacts\/state-chart\.md$/,
  /specs\/feature-map\.json$/,
  /specs\/TicketEscrow\.(?:tla|cfg)$/,
  /crates\/verified-core\/src\//,
];

function filterByPatterns(files, patterns) {
  return files.filter((f) => patterns.some((re) => re.test(f)));
}

function main() {
  const { baseRef, outFile } = parseArgs(process.argv.slice(2));
  const diffRange = resolveDiffRange(baseRef);
  const changedFiles = getChangedFiles(diffRange);

  const verus = parseVerusSummary(readIfExists(path.join(appRoot, "artifacts/verus-report.txt")));
  const tla = parseTlaSummary(readIfExists(path.join(appRoot, "artifacts/tla-report.txt")));
  const e2e = parseE2eSummary(readIfExists(path.join(appRoot, "artifacts/e2e/report.md")));
  const hasStatechart = fs.existsSync(path.join(appRoot, "artifacts/state-chart.md"));

  const guardrailFiles = filterByPatterns(changedFiles, GUARDRAIL_PATTERNS);
  const boundaryFiles = filterByPatterns(changedFiles, TRUST_BOUNDARY_PATTERNS);
  const specFiles = filterByPatterns(changedFiles, BEHAVIOR_SPEC_PATTERNS);
  const contractDiffLines = extractContractDiffLines(diffRange);

  const lines = [
    "<!-- ticket-escrow-review-summary -->",
    "# Verification-First PR Review Packet (`ticket-escrow-app`)",
    "",
    "> **Review Principle**: Do not review implementation line-by-line when all deterministic gates are green. Review **Verification Evidence**, **Behavior/Contract Changes**, and **Guardrail / Trust-Boundary Alerts** below.",
    "",
    "## 1. Verification Evidence",
    "",
    "| Layer / Gate | Status | Evidence Summary |",
    "| --- | :---: | --- |",
    `| **Verus Unbounded Proof (L6)** | **${verus.status}** | ${verus.detail} |`,
    `| **TLA+ / TLC Model Check (L6)** | **${tla.status}** | ${tla.detail} |`,
    `| **State Chart Freshness (L3)** | **${hasStatechart ? "PRESENT" : "MISSING"}** | \`ticket-escrow-app/artifacts/state-chart.md\` |`,
    `| **Playwright Runtime E2E (L5)** | **${e2e.status}** | ${e2e.flows.length} verified user flows (${e2e.screenshots.length} screenshots in CI artifact) |`,
    "",
  ];

  if (e2e.flows.length > 0) {
    lines.push("### Verified E2E User Flows", ...e2e.flows, "");
  }

  lines.push("## 2. High-Attention Alerts (Meta-Review & Trust Boundary)", "");

  if (guardrailFiles.length > 0) {
    lines.push(
      "### ⚠️ Guardrail / Verification Gate Modified (Human Meta-Review Required)",
      "Verify no lint rule, cheat check, CI gate, or assertion was weakened:",
      ...guardrailFiles.map((f) => `- \`${f}\``),
      "",
    );
  } else {
    lines.push(
      "- ✅ **Guardrails**: No changes to `xtask`, `tools/`, `tests/arch/`, CI, or cheat guards.",
    );
  }

  if (boundaryFiles.length > 0) {
    lines.push(
      "",
      "### ⚠️ Trust Boundary Modified (Verify External Assumptions)",
      "Check serialization/locking, idempotency persistence, auth extraction, and 53-bit JS/WASM boundary:",
      ...boundaryFiles.map((f) => `- \`${f}\``),
      "",
    );
  } else {
    lines.push(
      "- ✅ **Trust Boundary**: No changes to `wasm-bridge`, `wasmClient`, API adapters/auth, or SQL queries.",
    );
  }

  lines.push("", "## 3. Specification & Behavior Changes", "");
  if (specFiles.length > 0) {
    lines.push(
      "Changed specification / model / generated behavior files:",
      ...specFiles.map((f) => `- \`${f}\``),
      "",
    );
  } else {
    lines.push(
      "- ✅ No changes to `verified-core`, `state-chart.md`, `feature-map.json`, or `TicketEscrow.tla`.",
      "",
    );
  }

  if (contractDiffLines.length > 0) {
    lines.push(
      "### Extracted Verus Contract Diff (`requires` / `ensures` / `spec fn` / signatures only)",
      "```diff",
      ...contractDiffLines,
      "```",
      "",
    );
  }

  lines.push(
    "## 4. Diff Scope Overview",
    `- Diff range: \`${diffRange ?? "working-tree"}\``,
    `- Total changed files: **${changedFiles.length}**`,
    `- Full review guide: \`ticket-escrow-app/docs/human-review-guide.md\``,
    "",
  );

  const markdown = lines.join("\n");
  fs.mkdirSync(path.dirname(outFile), { recursive: true });
  fs.writeFileSync(outFile, markdown, "utf8");
  console.log(markdown);
}

main();
