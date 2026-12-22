import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const appRoot = process.cwd();
const repoRoot = execGit(["rev-parse", "--show-toplevel"]) ?? appRoot;
const policy = JSON.parse(fs.readFileSync(path.join(appRoot, "verification.policy.json"), "utf8"));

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
    if (argv[i] === "--base" && argv[i + 1]) {
      baseRef = argv[i + 1];
      i += 1;
    } else if (argv[i] === "--out" && argv[i + 1]) {
      outFile = path.resolve(appRoot, argv[i + 1]);
      i += 1;
    }
  }
  return { baseRef, outFile };
}

function readIfExists(filePath) {
  return fs.existsSync(filePath) ? fs.readFileSync(filePath, "utf8") : null;
}

function parseVerusSummary(text) {
  if (!policy.gates?.verus?.enabled)
    return { status: "DISABLED BY POLICY", detail: "Disabled in verification.policy.json" };
  if (!text) return { status: "NOT RUN", detail: "verus-report.txt not found" };
  const exitCode = Number(text.match(/ExitCode:\s*(\d+)/)?.[1] ?? "1");
  const matches = [
    ...text.matchAll(/verification results::\s*(\d+)\s+verified,\s*(\d+)\s+errors/g),
  ];
  const last = matches[matches.length - 1];
  if (last) {
    return {
      status: exitCode === 0 && last[2] === "0" ? "PASS" : "FAIL",
      detail: `${last[1]} verified, ${last[2]} errors`,
    };
  }
  return { status: exitCode === 0 ? "PASS" : "FAIL", detail: `ExitCode ${exitCode}` };
}

function parseTlaSummary(text) {
  if (!policy.gates?.tla?.enabled)
    return { status: "DISABLED BY POLICY", detail: "Disabled in verification.policy.json" };
  if (!text) return { status: "NOT RUN", detail: "tla-report.txt not found" };
  const exitCode = Number(text.match(/ExitCode:\s*(\d+)/)?.[1] ?? "1");
  const statesMatch = text.match(/(\d+)\s+states generated,\s+(\d+)\s+distinct states found/);
  const ok = exitCode === 0 && text.includes("No error has been found.");
  return {
    status: ok ? "PASS" : "FAIL",
    detail: statesMatch ? `${statesMatch[2]} distinct states, 0 errors` : `ExitCode ${exitCode}`,
  };
}

function parseE2eSummary(text) {
  if (!policy.gates?.e2e?.enabled)
    return { status: "DISABLED BY POLICY", flows: [], screenshots: [] };
  if (!text) return { status: "NOT RUN", flows: [], screenshots: [] };
  const flows = text
    .split(/\r?\n/)
    .filter((l) => /^\d+\.\s+/.test(l.trim()))
    .map((l) => l.trim());
  const screenshots = text
    .split(/\r?\n/)
    .filter((l) => l.trim().startsWith("- `artifacts/e2e/screenshots/"))
    .map((l) => l.trim());
  return { status: text.includes("Result: **PASS**") ? "PASS" : "FAIL", flows, screenshots };
}

function resolveDiffRange(explicitBase) {
  if (explicitBase) {
    const mb = execGit(["merge-base", explicitBase, "HEAD"], repoRoot);
    return mb ? `${mb}..HEAD` : `${explicitBase}..HEAD`;
  }
  return execGit(["rev-parse", "--verify", "HEAD~1"], repoRoot) ? "HEAD~1..HEAD" : null;
}

function getChangedFiles(diffRange) {
  const out = new Set();
  const diffOut = diffRange ? execGit(["diff", "--name-only", diffRange], repoRoot) : null;
  if (diffOut) {
    for (const line of diffOut.split(/\r?\n/)) {
      if (line.trim()) out.add(line.trim());
    }
  }
  const statusOut = execGit(["status", "--porcelain"], repoRoot);
  if (statusOut) {
    for (const line of statusOut.split(/\r?\n/)) {
      const f = line.slice(3).trim();
      if (f) out.add(f);
    }
  }
  return [...out].sort();
}

function matchesAny(file, prefixes) {
  return prefixes.some((p) => file.includes(p));
}

function extractContractDiffLines(diffRange) {
  if (!diffRange) return [];
  const coreRel = path
    .relative(repoRoot, path.join(appRoot, "crates/verified-core/src"))
    .replaceAll("\\", "/");
  const rawDiff = execGit(["diff", "-U0", diffRange, "--", coreRel], repoRoot);
  if (!rawDiff) return [];
  const pat =
    /^[+-]\s*(?:pub\s+(?:open\s+|closed\s+)?(?:spec\s+fn|proof\s+fn|fn|const|enum|struct)|requires\b|ensures\b|invariant\b|&&&|\|\|\||==>|old\(|final\()/;
  const lines = [];
  let currentFile = "";
  for (const line of rawDiff.split(/\r?\n/)) {
    if (line.startsWith("+++ b/")) {
      currentFile = line.slice(6);
      continue;
    }
    if (line.startsWith("+++") || line.startsWith("---")) continue;
    if (pat.test(line)) lines.push(`${currentFile}: ${line}`);
  }
  return lines.slice(0, 60);
}

function main() {
  const { baseRef, outFile } = parseArgs(process.argv.slice(2));
  const diffRange = resolveDiffRange(baseRef);
  const changedFiles = getChangedFiles(diffRange);

  const verus = parseVerusSummary(readIfExists(path.join(appRoot, "artifacts/verus-report.txt")));
  const tla = parseTlaSummary(readIfExists(path.join(appRoot, "artifacts/tla-report.txt")));
  const e2e = parseE2eSummary(readIfExists(path.join(appRoot, "artifacts/e2e/report.md")));
  const hasStatechart = fs.existsSync(path.join(appRoot, "artifacts/state-chart.md"));

  const guardrailFiles = changedFiles.filter((f) =>
    matchesAny(f, policy.reviewPacket?.guardrailPaths ?? []),
  );
  const boundaryFiles = changedFiles.filter((f) =>
    matchesAny(f, policy.reviewPacket?.trustBoundaryPaths ?? []),
  );
  const specFiles = changedFiles.filter((f) =>
    matchesAny(f, policy.reviewPacket?.behaviorSpecPaths ?? []),
  );
  const contractDiff = extractContractDiffLines(diffRange);

  const policyRows = Object.entries(policy.gates ?? {}).map(
    ([name, cfg]) =>
      `| \`${name}\` | ${cfg.enabled ? "ENABLED" : "DISABLED"} | \`${cfg.requiredIn}\` | ${cfg.rationale ?? ""} |`,
  );

  const lines = [
    "<!-- verified-web-template-review-summary -->",
    `# Verification-First PR Review Packet (\`${policy.profile}\`)`,
    "",
    "> **Review Principle**: Review **Verification Evidence**, **Active Policy**, **Contract/Behavior Diff**, and **Guardrail / Trust-Boundary Alerts** instead of line-by-line implementation code.",
    "",
    "## 1. Verification Evidence",
    "",
    "| Layer / Gate | Status | Summary |",
    "| --- | :---: | --- |",
    `| **Verus Unbounded Proof** | **${verus.status}** | ${verus.detail} |`,
    `| **TLA+ / TLC Model Check** | **${tla.status}** | ${tla.detail} |`,
    `| **State Chart Sync** | **${hasStatechart ? "PRESENT" : "MISSING"}** | \`artifacts/state-chart.md\` |`,
    `| **Playwright E2E** | **${e2e.status}** | ${e2e.flows.length} flows, ${e2e.screenshots.length} screenshots |`,
    "",
    "## 2. High-Attention Alerts",
    "",
    guardrailFiles.length > 0
      ? [
          "### ⚠️ Guardrails / Verification Policy Modified (Meta-Review Required)",
          ...guardrailFiles.map((f) => `- \`${f}\``),
        ].join("\n")
      : "- ✅ **Guardrails & Policy**: No changes.",
    "",
    boundaryFiles.length > 0
      ? [
          "### ⚠️ Trust Boundary Modified (Verify External Assumptions)",
          ...boundaryFiles.map((f) => `- \`${f}\``),
        ].join("\n")
      : "- ✅ **Trust Boundary**: No changes.",
    "",
    "## 3. Specification & Behavior Changes",
    "",
    specFiles.length > 0
      ? specFiles.map((f) => `- \`${f}\``).join("\n")
      : "- ✅ No changes to specifications or `verified-core`.",
    "",
  ];

  if (contractDiff.length > 0) {
    lines.push("### Extracted Verus Contract Diff", "```diff", ...contractDiff, "```", "");
  }

  lines.push(
    "## 4. Active Verification Policy (`verification.policy.json`)",
    "",
    "| Gate | State | Required In | Rationale |",
    "| --- | :---: | :---: | --- |",
    ...policyRows,
    "",
    `- Diff range: \`${diffRange ?? "working-tree"}\` | Total changed files: **${changedFiles.length}**`,
    "",
  );

  const md = lines.join("\n");
  fs.mkdirSync(path.dirname(outFile), { recursive: true });
  fs.writeFileSync(outFile, md, "utf8");
  console.log(md);
}

main();
