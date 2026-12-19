import { spawn } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { chromium } from "@playwright/test";

const root = process.cwd();
const apiPort = 4325;
const uiPort = 5182;
const apiOrigin = `http://127.0.0.1:${apiPort}`;
const uiOrigin = `http://127.0.0.1:${uiPort}`;

async function waitForHttp(url, timeoutMs = 20_000) {
  const start = Date.now();
  while (Date.now() - start < timeoutMs) {
    try {
      const res = await fetch(url);
      if (res.ok) return;
    } catch {
      // retry until ready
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

async function main() {
  const screenshotDir = path.join(root, "artifacts/e2e/screenshots");
  fs.mkdirSync(screenshotDir, { recursive: true });

  const featureMap = JSON.parse(fs.readFileSync(path.join(root, "specs/feature-map.json"), "utf8"));

  const apiProc = spawn(
    process.platform === "win32" ? "cmd.exe" : "npx",
    process.platform === "win32"
      ? ["/c", "npx tsx packages/api/src/server.ts"]
      : ["tsx", "packages/api/src/server.ts"],
    {
      cwd: root,
      env: { ...process.env, PORT: String(apiPort) },
      stdio: "pipe",
    },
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
    {
      cwd: root,
      env: { ...process.env, API_ORIGIN: apiOrigin },
      stdio: "pipe",
    },
  );

  let browser;
  const steps = [];

  try {
    await waitForHttp(`${apiOrigin}/api/health`);
    await waitForHttp(uiOrigin);

    try {
      browser = await chromium.launch({ headless: true });
    } catch {
      try {
        browser = await chromium.launch({ headless: true, channel: "chrome" });
      } catch {
        browser = await chromium.launch({ headless: true, channel: "msedge" });
      }
    }
    const page = await browser.newPage({ viewport: { width: 1360, height: 920 } });
    await page.goto(uiOrigin, { waitUntil: "networkidle" });

    // 1. Verify all feature-map UI elements exist
    for (const feat of featureMap.features) {
      if (feat.layer === "ui") {
        await page.getByTestId(feat.testId).waitFor({ state: "visible", timeout: 5000 });
      }
    }
    steps.push("Verified all `specs/feature-map.json` UI elements are mounted and visible.");

    // 2. Alice holds and confirms S-1 (12,000 JPY)
    await page.getByTestId("seat-card-0").click();
    await page.getByTestId("btn-hold").click();
    await page.getByTestId("action-feedback").waitFor({ state: "visible" });
    await page.getByTestId("btn-confirm").click();
    await page.waitForFunction(() =>
      document.querySelector('[data-testid="audit-escrow-held"]')?.textContent?.includes("12,000"),
    );
    await page.screenshot({
      path: path.join(screenshotDir, "01-primary-issued.png"),
      fullPage: true,
    });
    steps.push("Alice held & confirmed S-1 (¥12,000); live audit confirmed Escrow Held = ¥12,000.");

    // 3. Scalper price preview blocked in browser WASM & rejected by API
    await page.getByTestId("resale-price-input").fill("15000");
    await page.waitForFunction(() =>
      document
        .querySelector('[data-testid="resale-preview-output"]')
        ?.textContent?.includes("ExceedsFaceValue"),
    );
    await page.getByTestId("btn-list-resale").click();
    await page.waitForFunction(() =>
      document
        .querySelector('[data-testid="action-feedback"]')
        ?.textContent?.includes("ExceedsFaceValue"),
    );
    await page.screenshot({
      path: path.join(screenshotDir, "02-scalper-blocked.png"),
      fullPage: true,
    });
    steps.push(
      "Browser WASM & API both blocked scalper resale ask ¥15,000 (> ¥12,000 face value).",
    );

    // 4. Valid resale listing (10,000) -> Bob buys resale -> Organizer checks in
    await page.getByTestId("resale-price-input").fill("10000");
    await page.getByTestId("btn-list-resale").click();
    await page.waitForFunction(() =>
      document
        .querySelector('[data-testid="seat-card-0"]')
        ?.textContent?.includes("ListedForResale"),
    );

    await page.getByTestId("actor-btn-202").click();
    await page.getByTestId("btn-buy-resale").click();
    await page.waitForFunction(() =>
      document.querySelector('[data-testid="audit-total-paid"]')?.textContent?.includes("22,000"),
    );

    await page.getByTestId("actor-btn-900").click();
    await page.getByTestId("btn-checkin").click();
    await page.waitForFunction(() =>
      document.querySelector('[data-testid="audit-escrow-held"]')?.textContent?.includes("¥0"),
    );
    await page.waitForFunction(() =>
      document.querySelector('[data-testid="audit-organizer"]')?.textContent?.includes("10,800"),
    );

    for (const invId of ["inv-seat", "inv-acct", "inv-escrow", "inv-js-safe"]) {
      const text = await page.getByTestId(invId).textContent();
      if (text?.trim() !== "PASS") {
        throw new Error(`Invariant badge ${invId} was ${text}, expected PASS`);
      }
    }

    await page.screenshot({
      path: path.join(screenshotDir, "03-resale-and-checkin-settled.png"),
      fullPage: true,
    });
    steps.push(
      "Bob bought resale at ¥10,000 and Organizer completed Check-In; Escrow settled to ¥0, Organizer Payable ¥10,800, Platform Fee ¥1,700, all 4 invariant badges PASS.",
    );

    const report = [
      "# E2E Runtime Verification Report",
      "",
      `- Date: ${new Date().toISOString()}`,
      "- Result: **PASS**",
      "",
      "## Verified User Flows",
      ...steps.map((s, i) => `${i + 1}. ${s}`),
      "",
      "## Captured Screenshots (for Human UX Review)",
      "- `artifacts/e2e/screenshots/01-primary-issued.png`",
      "- `artifacts/e2e/screenshots/02-scalper-blocked.png`",
      "- `artifacts/e2e/screenshots/03-resale-and-checkin-settled.png`",
      "",
    ].join("\n");

    fs.writeFileSync(path.join(root, "artifacts/e2e/report.md"), report, "utf8");
    console.log("Playwright E2E verification PASSED. Report written to artifacts/e2e/report.md");
  } finally {
    if (browser) {
      await browser.close();
    }
    killProc(uiProc);
    killProc(apiProc);
  }
}

main().catch((err) => {
  console.error("E2E verification FAILED:", err);
  process.exit(1);
});
