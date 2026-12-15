# formal_method_sandbox

形式手法・Lean 4 学習用の個人サンドボックスです。

## 構成

- [`lean-sandbox/`](lean-sandbox/) — Lean 4 プロジェクト（`v4.36.0`）
  - [`LeanSandbox/Basic.lean`](lean-sandbox/LeanSandbox/Basic.lean) — 帰納的型・証明の基礎メモ
  - [`LeanSandbox/Simplex.lean`](lean-sandbox/LeanSandbox/Simplex.lean) — 有理数による二段階シンプレクス法
  - [`LeanSandbox/SimplexProof.lean`](lean-sandbox/LeanSandbox/SimplexProof.lean) — シンプレクス法の健全性証明（事後検証）
  - [`LeanSandbox/Farkas.lean`](lean-sandbox/LeanSandbox/Farkas.lean) — Farkas の補題の構成的証明と LP ソルバー（構成的証明）
  - [`LeanSandbox/LPCertificate.lean`](lean-sandbox/LeanSandbox/LPCertificate.lean) — 証明書検証 (Certifying Algorithm) による LP 検証器と未検証命令型ソルバー
  - [`docs/`](lean-sandbox/docs/) — 学習ノート・入門ガイド
    - [第 0 章：全体マップ＆高校数学からの準備](lean-sandbox/docs/guide-00-overview.md)
    - [準備編：このプロジェクトで使う Lean 4 文法・タクティク完全ガイド](lean-sandbox/docs/guide-00b-lean-syntax.md)
    - [第 1 章：シンプレクス法と健全性証明（`Simplex.lean` / `SimplexProof.lean`）](lean-sandbox/docs/guide-01-simplex.md)
    - [第 2 章：Farkas の補題・Fourier–Motzkin 消去法・双対性（`Farkas.lean`）](lean-sandbox/docs/guide-02-farkas.md)
    - [第 3 章：証明書検証の仕組みとコード解説（`LPCertificate.lean`）](lean-sandbox/docs/guide-03-certificate.md)

## ビルド・実行

```bash
cd lean-sandbox
lake build
lake exe lean-sandbox
```
