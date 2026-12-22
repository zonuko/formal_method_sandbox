import { spawn } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { chromium } from "@playwright/test";

const root = process.cwd();
const apiPort = 4335;
const uiPort = 5192;
const apiOrigin = `http://127.0.0.1:${apiPort}`;
const uiOrigin = `http://127.0.0.1:${uiPort}`;

async function waitForHttp(url, timeoutMs = 20_000) {
  const start = Date.now();
  while (Date.now() - start < timeoutMs) {
    try {
      const res = await fetch(url);
      if (res.ok) return;
    } catch {
      // retry
    }
    await new Promise((r) => setTimeout(r, 250));
  }
  throw new Error(`Timed out waiting for ${url}`);
}

function killProc(proc) {
  if (!proc || proc.killed) return;
  if (process.platform === "win32") {
    spawn("taskkill", ["/pid", String(proc.pid), "/T", "/F"], { stdio: "ignore" });
  } else {
    proc.kill("SIGTERM");
  }
}

async function launchBrowser() {
  try {
    return await chromium.launch({ headless: true });
  } catch {
    try {
      return await chromium.launch({ headless: true, channel: "chrome" });
    } catch {
      return await chromium.launch({ headless: true, channel: "msedge" });
    }
  }
}

async function main() {
  const screenshotDir = path.join(root, "artifacts/e2e/screenshots");
  fs.mkdirSync(screenshotDir, { recursive: true });
  const featureMap = JSON.parse(fs.readFileSync(path.join(root, "specs/feature-map.json"), "utf8"));

  const apiProc = spawn(
    process.platform === "win32" ? "cmd.exe" : "npx",
    process.platform === "win32"
      ? ["/c", "npx tsx packages/api/src/entry.node.ts"]
      : ["tsx", "packages/api/src/entry.node.ts"],
    { cwd: root, env: { ...process.env, PORT: String(apiPort) }, stdio: "pipe" },
  );

  const uiProc = spawn(
    process.platform === "win32" ? "cmd.exe" : "npx",
    process.platform === "win32"
      ? [
          "/c",
          `npx vite --config packages/ui/vite.config.ts packages/ui --host 127.0.0.1 --port ${uiPort} --strictPort`,
        ]
      : [
          "vite",
          "--config",
          "packages/ui/vite.config.ts",
          "packages/ui",
          "--host",
          "127.0.0.1",
          "--port",
          String(uiPort),
          "--strictPort",
        ],
    { cwd: root, env: { ...process.env, API_ORIGIN: apiOrigin }, stdio: "pipe" },
  );

  let browser;
  const steps = [];

  try {
    await waitForHttp(`${apiOrigin}/api/health`);
    await waitForHttp(uiOrigin);

    browser = await launchBrowser();
    const page = await browser.newPage({ viewport: { width: 1200, height: 820 } });
    await page.goto(uiOrigin, { waitUntil: "networkidle" });

    for (const feat of featureMap.features) {
      if (feat.layer === "ui") {
        await page.getByTestId(feat.testId).waitFor({ state: "visible", timeout: 5000 });
      }
    }
    steps.push("All `specs/feature-map.json` UI elements are visible.");

    await page.getByTestId("role-Outsider").click();
    await page.getByTestId("btn-publish").click();
    await page.waitForFunction(() =>
      document
        .querySelector('[data-testid="action-feedback"]')
        ?.textContent?.includes("UnauthorizedTransition"),
    );
    steps.push("Outsider publish attempt was rejected by Verus-verified core.");

    await page.getByTestId("role-Owner").click();
    await page.getByTestId("btn-publish").click();
    await page.waitForFunction(
      () =>
        document.querySelector('[data-testid="status-value"]')?.textContent?.trim() === "Active",
    );

    await page.getByTestId("quota-amount-input").fill("1500");
    await page.waitForFunction(() =>
      document
        .querySelector('[data-testid="wasm-preview"]')
        ?.textContent?.includes("InsufficientRemaining"),
    );
    await page.screenshot({
      path: path.join(screenshotDir, "01-overflow-blocked.png"),
      fullPage: true,
    });
    steps.push("Browser WASM live preview blocked over-capacity reserve (1500 > 1000).");

    await page.getByTestId("quota-amount-input").fill("300");
    await page.getByTestId("btn-reserve").click();
    await page.waitForFunction(
      () => document.querySelector('[data-testid="audit-used"]')?.textContent?.trim() === "300",
    );
    await page.getByTestId("btn-archive").click();
    await page.waitForFunction(
      () =>
        document.querySelector('[data-testid="status-value"]')?.textContent?.trim() === "Archived",
    );
    await page.screenshot({
      path: path.join(screenshotDir, "02-archived-verified.png"),
      fullPage: true,
    });
    steps.push("Owner published, reserved 300/1000, and archived workspace with invariants PASS.");

    const report = [
      "# E2E Runtime Verification Report",
      "",
      `- Date: ${new Date().toISOString()}`,
      "- Result: **PASS**",
      "",
      "## Verified Flows",
      ...steps.map((s, i) => `${i + 1}. ${s}`),
      "",
      "## Screenshots",
      "- `artifacts/e2e/screenshots/01-overflow-blocked.png`",
      "- `artifacts/e2e/screenshots/02-archived-verified.png`",
      "",
    ].join("\n");
    fs.writeFileSync(path.join(root, "artifacts/e2e/report.md"), report, "utf8");
    console.log("Playwright E2E verification PASSED.");
  } finally {
    if (browser) await browser.close();
    killProc(uiProc);
    killProc(apiProc);
  }
}

main().catch((err) => {
  console.error("E2E verification FAILED:", err);
  process.exit(1);
});
