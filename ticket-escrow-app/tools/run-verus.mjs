import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const root = process.cwd();
const candidates = [
  process.env.VERUS_DIR,
  path.resolve(root, ".tools/verus"),
  path.resolve(root, "../cf-payout-app/.tools/verus/verus-x86-win"),
  path.resolve(root, "../cf-payout-app/.tools/verus"),
].filter(Boolean);

const exeName = process.platform === "win32" ? "cargo-verus.exe" : "cargo-verus";
let verusDir = null;
for (const dir of candidates) {
  if (fs.existsSync(path.join(dir, exeName))) {
    verusDir = dir;
    break;
  }
}

const cmd = verusDir ? path.join(verusDir, exeName) : exeName;
const env = {
  ...process.env,
  PATH: verusDir ? `${verusDir}${path.delimiter}${process.env.PATH ?? ""}` : process.env.PATH,
};

const result = spawnSync(cmd, ["verify", "-p", "verified-core"], {
  cwd: root,
  env,
  encoding: "utf8",
});

const combined = `${result.stdout ?? ""}\n${result.stderr ?? ""}`.trim();
fs.mkdirSync(path.join(root, "artifacts"), { recursive: true });
fs.writeFileSync(
  path.join(root, "artifacts/verus-report.txt"),
  `Command: cargo-verus verify -p verified-core\nExitCode: ${result.status}\n\n${combined}\n`,
  "utf8",
);

console.log(combined);
if (result.status !== 0) {
  process.exit(result.status ?? 1);
}
