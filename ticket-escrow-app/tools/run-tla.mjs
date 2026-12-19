import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const root = process.cwd();
const jarCandidates = [
  process.env.TLA2TOOLS_JAR,
  path.resolve(root, ".tools/tla2tools.jar"),
  path.resolve(root, "../tla-sandbox/.tools/tla2tools.jar"),
].filter(Boolean);

const jarPath = jarCandidates.find((p) => fs.existsSync(p));
if (!jarPath) {
  console.error("tla2tools.jar not found. Set TLA2TOOLS_JAR or place it in .tools/tla2tools.jar");
  process.exit(1);
}

const result = spawnSync(
  "java",
  [
    "-cp",
    jarPath,
    "tlc2.TLC",
    "-cleanup",
    "-deadlock",
    "-config",
    "TicketEscrow.cfg",
    "TicketEscrow.tla",
  ],
  {
    cwd: path.join(root, "specs"),
    encoding: "utf8",
  },
);

const combined = `${result.stdout ?? ""}\n${result.stderr ?? ""}`.trim();
fs.mkdirSync(path.join(root, "artifacts"), { recursive: true });
fs.writeFileSync(
  path.join(root, "artifacts/tla-report.txt"),
  `Command: tlc2.TLC specs/TicketEscrow.tla\nExitCode: ${result.status}\n\n${combined}\n`,
  "utf8",
);

console.log(combined);
if (result.status !== 0) {
  process.exit(result.status ?? 1);
}
