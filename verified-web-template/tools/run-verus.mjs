import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const root = process.cwd();
const policy = JSON.parse(fs.readFileSync(path.join(root, "verification.policy.json"), "utf8"));
const crateName = policy.gates?.verus?.crate ?? "verified-core";

const candidates = [
  process.env.VERUS_DIR,
  path.resolve(root, ".tools/verus"),
  path.resolve(root, "../cf-payout-app/.tools/verus/verus-x86-win"),
  path.resolve(root, "../cf-payout-app/.tools/verus"),
].filter(Boolean);

const exeName = process.platform === "win32" ? "cargo-verus.exe" : "cargo-verus";
const verusDir = candidates.find((dir) => fs.existsSync(path.join(dir, exeName))) ?? null;
const cmd = verusDir ? path.join(verusDir, exeName) : exeName;
const env = {
  ...process.env,
  PATH: verusDir ? `${verusDir}${path.delimiter}${process.env.PATH ?? ""}` : process.env.PATH,
};

const result = spawnSync(cmd, ["verify", "-p", crateName], {
  cwd: root,
  env,
  encoding: "utf8",
});

const combined = `${result.stdout ?? ""}\n${result.stderr ?? ""}`.trim();
fs.mkdirSync(path.join(root, "artifacts"), { recursive: true });
fs.writeFileSync(
  path.join(root, "artifacts/verus-report.txt"),
  `Command: cargo-verus verify -p ${crateName}\nExitCode: ${result.status}\n\n${combined}\n`,
  "utf8",
);

console.log(combined);
if (result.status !== 0) {
  process.exit(result.status ?? 1);
}
