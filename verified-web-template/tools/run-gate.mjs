import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const root = process.cwd();
const policyPath = path.join(root, "verification.policy.json");
const policy = JSON.parse(fs.readFileSync(policyPath, "utf8"));

const GATE_RANK = {
  fast: 1,
  pr: 2,
  deep: 3,
};

const requested = process.argv[2] ?? "fast";
if (!(requested in GATE_RANK)) {
  console.error(`Usage: node tools/run-gate.mjs <fast|pr|deep> (got "${requested}")`);
  process.exit(1);
}
const targetRank = GATE_RANK[requested];

// 1. Enforce non-negotiable minimum Core Guards
const mandatoryCoreKeys = [
  "cheatGuard",
  "boundaryGuard",
  "strictTypesAndClippy",
  "wasmBridgeTests",
];
for (const key of mandatoryCoreKeys) {
  if (policy.coreGuards?.[key] !== true) {
    console.error(
      `[POLICY VIOLATION] coreGuards.${key} must remain true in verification.policy.json.`,
    );
    process.exit(1);
  }
}

function runNpmScript(scriptName) {
  console.log(`\n=== [GATE:${requested}] npm run ${scriptName} ===`);
  const cmd = process.platform === "win32" ? "cmd.exe" : "npm";
  const args = process.platform === "win32" ? ["/c", `npm run ${scriptName}`] : ["run", scriptName];
  const res = spawnSync(cmd, args, { cwd: root, stdio: "inherit" });
  if (res.status !== 0) {
    console.error(`\n[GATE FAILED] script "${scriptName}" exited with code ${res.status}`);
    process.exit(res.status ?? 1);
  }
}

function shouldRunGate(gateName) {
  const cfg = policy.gates?.[gateName];
  if (!cfg || cfg.enabled !== true) {
    console.log(`[SKIPPED BY POLICY] gate "${gateName}" is disabled in verification.policy.json.`);
    return false;
  }
  const requiredRank = GATE_RANK[cfg.requiredIn];
  if (!requiredRank) {
    console.error(`[POLICY ERROR] Unknown requiredIn "${cfg.requiredIn}" for gate "${gateName}"`);
    process.exit(1);
  }
  return requiredRank <= targetRank;
}

// 2. Core Mandatory Steps (always run in fast / pr / deep)
const coreScripts = [
  "guard:rust",
  "guard:ts",
  "format:check",
  "lint:ox",
  "typecheck",
  "clippy",
  "test:rust",
  "test:bridge",
  "test:integration",
];
for (const script of coreScripts) {
  runNpmScript(script);
}

// 3. Pluggable App-Specific Gates (driven by verification.policy.json)
const pluggablePlan = [
  { gate: "slopGuard", scripts: ["lint:slop"] },
  { gate: "statechart", scripts: ["statechart:check"] },
  { gate: "archRules", scripts: ["test:arch"] },
  { gate: "uiUnit", scripts: ["test:unit"] },
  { gate: "verus", scripts: ["verify:verus"] },
  { gate: "pbt", scripts: ["test:pbt"] },
  { gate: "e2e", scripts: ["build:ui", "verify:e2e"] },
  { gate: "tla", scripts: ["verify:tla"] },
];

for (const item of pluggablePlan) {
  if (shouldRunGate(item.gate)) {
    for (const script of item.scripts) {
      runNpmScript(script);
    }
  }
}

console.log(`\n=== [GATE:${requested}] ALL CONFIGURED CHECKS PASSED ===`);
