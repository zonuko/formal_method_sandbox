import tsParser from "@typescript-eslint/parser";
import slopGuard from "./tools/eslint-plugin-slop-guard/index.mjs";

export default [
  {
    files: ["packages/ui/src/**/*.{ts,tsx}"],
    ignores: ["packages/ui/src/effects/**/*.{ts,tsx}"],
    languageOptions: {
      parser: tsParser,
      parserOptions: {
        ecmaVersion: "latest",
        sourceType: "module",
        ecmaFeatures: { jsx: true },
      },
    },
    plugins: {
      "slop-guard": slopGuard,
    },
    rules: {
      "slop-guard/no-use-effect": "error",
      "slop-guard/no-raw-timers": "error",
      "slop-guard/no-comments": "error",
    },
  },
  {
    // Escape hatch mirroring SQL isolation: external widget / WebSocket / subscription
    // effects must be isolated inside `packages/ui/src/effects/`.
    files: ["packages/ui/src/effects/**/*.{ts,tsx}"],
    languageOptions: {
      parser: tsParser,
      parserOptions: {
        ecmaVersion: "latest",
        sourceType: "module",
        ecmaFeatures: { jsx: true },
      },
    },
    plugins: {
      "slop-guard": slopGuard,
    },
    rules: {
      "slop-guard/no-comments": "error",
    },
  },
];
