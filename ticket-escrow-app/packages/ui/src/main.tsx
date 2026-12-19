import { StrictMode } from "react";
import { createRoot } from "react-dom/client";
import "./styles/themeTokens.css";
import "./styles/app.css";
import { fetchEventState } from "./apiClient.js";
import { App } from "./App.js";
import { loadBrowserVerifiedCore } from "./wasmBrowser.js";

async function bootstrap(): Promise<void> {
  const [coreClient, initialState] = await Promise.all([
    loadBrowserVerifiedCore(),
    fetchEventState(),
  ]);
  const rootEl = document.getElementById("root");
  if (!rootEl) {
    throw new Error("Root element not found");
  }
  createRoot(rootEl).render(
    <StrictMode>
      <App initialState={initialState} coreClient={coreClient} />
    </StrictMode>,
  );
}

void bootstrap();
