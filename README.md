# formal_method_sandbox

形式手法・Lean 4 学習用の個人サンドボックスです。

## 構成

- [`lean-sandbox/`](lean-sandbox/) — Lean 4 プロジェクト（`v4.36.0`）
  - [`LeanSandbox/Basic.lean`](lean-sandbox/LeanSandbox/Basic.lean) — 帰納的型・証明の基礎メモ
  - [`LeanSandbox/Simplex.lean`](lean-sandbox/LeanSandbox/Simplex.lean) — 有理数による二段階シンプレクス法
  - [`LeanSandbox/SimplexProof.lean`](lean-sandbox/LeanSandbox/SimplexProof.lean) — シンプレクス法の健全性証明
  - [`LeanSandbox/Farkas.lean`](lean-sandbox/LeanSandbox/Farkas.lean) — Farkas の補題の構成的証明と LP ソルバー
  - [`docs/`](lean-sandbox/docs/) — 学習ノート

## ビルド・実行

```bash
cd lean-sandbox
lake build
lake exe lean-sandbox
```
