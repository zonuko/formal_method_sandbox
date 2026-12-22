use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde::Deserialize;
use verified_core::{
    authorize_workflow, ActorRole, ItemStatus, WorkflowAction, MAX_QUOTA_LIMIT, MAX_SAFE_JS_INT,
};

#[derive(Deserialize)]
struct FeatureMap {
    features: Vec<FeatureEntry>,
}

#[derive(Deserialize)]
struct FeatureEntry {
    id: String,
    #[serde(rename = "testId")]
    test_id: String,
    layer: String,
}

fn repo_root() -> Result<PathBuf, String> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .ok_or_else(|| String::from("Failed to resolve template root"))
}

fn collect_files(dir: &Path, exts: &[&str], out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_files(&path, exts, out)?;
        } else if let Some(ext) = path.extension().and_then(|s| s.to_str()) {
            if exts.contains(&ext) {
                out.push(path);
            }
        }
    }
    Ok(())
}

fn run_guard(root: &Path) -> Result<(), Vec<String>> {
    let mut violations = Vec::new();

    // 1. Mandatory Core Guard: Verus cheat & suppression prevention
    let mut core_files = Vec::new();
    if let Err(e) = collect_files(&root.join("crates/verified-core/src"), &["rs"], &mut core_files) {
        violations.push(e);
    }
    let forbidden_core = [
        "assume(",
        "admit(",
        "external_body",
        "#[verifier::external",
        "#[allow(",
        "#[expect(",
        "#[ignore",
        "TODO",
        "FIXME",
        "HACK",
    ];
    for file in &core_files {
        match fs::read_to_string(file) {
            Ok(content) => {
                for (idx, line) in content.lines().enumerate() {
                    if line.trim().starts_with("//") {
                        continue;
                    }
                    for token in &forbidden_core {
                        if line.contains(token) {
                            violations.push(format!(
                                "[core-cheat-guard] {}:{} contains forbidden token `{}`",
                                file.display(),
                                idx + 1,
                                token
                            ));
                        }
                    }
                }
            }
            Err(e) => violations.push(format!("read {}: {e}", file.display())),
        }
    }

    // 2. Mandatory Core Guard: verified-core purity (no I/O or WASM crates)
    let core_cargo = root.join("crates/verified-core/Cargo.toml");
    match fs::read_to_string(&core_cargo) {
        Ok(content) => {
            for banned in ["wasm-bindgen", "tokio", "axum", "sqlx", "reqwest"] {
                if content.contains(banned) {
                    violations.push(format!(
                        "[core-boundary] verified-core/Cargo.toml must not depend on `{banned}`"
                    ));
                }
            }
        }
        Err(e) => violations.push(format!("read {}: {e}", core_cargo.display())),
    }

    // 3. Mandatory Core Guard: wasm-bridge thinness (no domain branching)
    let mut bridge_files = Vec::new();
    if let Err(e) = collect_files(&root.join("crates/wasm-bridge/src"), &["rs"], &mut bridge_files)
    {
        violations.push(e);
    }
    let forbidden_bridge = ["ItemStatus::", "WorkflowAction::", "#[allow(", "TODO", "FIXME"];
    for file in &bridge_files {
        match fs::read_to_string(file) {
            Ok(content) => {
                if content.lines().count() > 160 {
                    violations.push(format!(
                        "[wasm-bridge-thinness] {} exceeds 160 lines; keep logic in verified-core",
                        file.display()
                    ));
                }
                for (idx, line) in content.lines().enumerate() {
                    if line.trim().starts_with("//") {
                        continue;
                    }
                    for token in &forbidden_bridge {
                        if line.contains(token) {
                            violations.push(format!(
                                "[wasm-bridge-guard] {}:{} contains forbidden token `{}`",
                                file.display(),
                                idx + 1,
                                token
                            ));
                        }
                    }
                }
            }
            Err(e) => violations.push(format!("read {}: {e}", file.display())),
        }
    }

    // 4. feature-map.json contract check
    let feature_map_path = root.join("specs/feature-map.json");
    if feature_map_path.exists() {
        match fs::read_to_string(&feature_map_path)
            .map_err(|e| format!("read feature-map.json: {e}"))
            .and_then(|raw| {
                serde_json::from_str::<FeatureMap>(&raw)
                    .map_err(|e| format!("parse feature-map.json: {e}"))
            }) {
            Ok(map) => {
                let ui_src = root.join("packages/ui/src");
                if ui_src.exists() {
                    let mut ui_files = Vec::new();
                    if let Err(e) = collect_files(&ui_src, &["ts", "tsx"], &mut ui_files) {
                        violations.push(e);
                    }
                    let mut combined = String::new();
                    for f in &ui_files {
                        if let Ok(s) = fs::read_to_string(f) {
                            combined.push_str(&s);
                            combined.push('\n');
                        }
                    }
                    let mut seen = BTreeSet::new();
                    for feat in &map.features {
                        if !seen.insert(feat.id.clone()) {
                            violations.push(format!("[feature-map] duplicate id `{}`", feat.id));
                        }
                        if feat.layer == "ui" {
                            let expected_feat = format!("data-feature=\"{}\"", feat.id);
                            let expected_tid = format!("data-testid=\"{}\"", feat.test_id);
                            if !combined.contains(&expected_feat) {
                                violations.push(format!(
                                    "[feature-map] missing `{expected_feat}` in packages/ui/src"
                                ));
                            }
                            if !combined.contains(&expected_tid) {
                                violations.push(format!(
                                    "[feature-map] missing `{expected_tid}` in packages/ui/src"
                                ));
                            }
                        }
                    }
                }
            }
            Err(e) => violations.push(e),
        }
    }

    if violations.is_empty() {
        println!(
            "xtask guard passed ({} verified-core files, {} wasm-bridge files checked).",
            core_files.len(),
            bridge_files.len()
        );
        Ok(())
    } else {
        Err(violations)
    }
}

fn generate_statechart_markdown() -> String {
    let statuses = [ItemStatus::Draft, ItemStatus::Active, ItemStatus::Archived];
    let roles = [ActorRole::Owner, ActorRole::Admin, ActorRole::Outsider];
    let actions = [WorkflowAction::Publish, WorkflowAction::Archive];

    let mut out = String::new();
    out.push_str("# Generated State Chart & Verified Bounds\n\n");
    out.push_str(
        "> AUTO-GENERATED by `cargo run -p xtask -- statechart` from `verified_core::authorize_workflow`.\n\n",
    );
    out.push_str("## 1. Workflow State Machine\n\n```mermaid\nstateDiagram-v2\n    [*] --> Draft\n");

    let mut rows = Vec::new();
    for s in statuses {
        for r in roles {
            for a in actions {
                if let Some(next) = authorize_workflow(s, r, a) {
                    out.push_str(&format!("    {s:?} --> {next:?}: {a:?} ({r:?})\n"));
                    rows.push(format!("| `{s:?}` | `{r:?}` | `{a:?}` | `{next:?}` |"));
                }
            }
        }
    }
    out.push_str("    Archived --> [*]\n```\n\n");
    out.push_str("## 2. Authorization Matrix\n\n");
    out.push_str("| Status | Role | Action | Next Status |\n| --- | --- | --- | --- |\n");
    for row in rows {
        out.push_str(&row);
        out.push('\n');
    }
    out.push_str("\n## 3. Verified Numeric Bounds\n\n");
    out.push_str("| Constant | Value | Meaning |\n| --- | ---: | --- |\n");
    out.push_str(&format!(
        "| `MAX_QUOTA_LIMIT` | {MAX_QUOTA_LIMIT} | Max verified ledger capacity (< JS MAX_SAFE_INTEGER) |\n"
    ));
    out.push_str(&format!(
        "| `MAX_SAFE_JS_INT` | {MAX_SAFE_JS_INT} | JS `Number.MAX_SAFE_INTEGER` (2^53 - 1) |\n"
    ));
    out
}

fn run_statechart(root: &Path, check_only: bool) -> Result<(), String> {
    let generated = generate_statechart_markdown();
    let target = root.join("artifacts/state-chart.md");
    if check_only {
        let existing = fs::read_to_string(&target)
            .map_err(|e| format!("read {}: {e}", target.display()))?;
        if existing.replace("\r\n", "\n") != generated.replace("\r\n", "\n") {
            return Err(String::from(
                "artifacts/state-chart.md is stale. Run `npm run statechart`.",
            ));
        }
        println!("xtask statechart --check passed.");
        return Ok(());
    }
    if let Some(parent) = target.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create_dir_all: {e}"))?;
    }
    fs::write(&target, generated).map_err(|e| format!("write {}: {e}", target.display()))?;
    println!("Generated {}", target.display());
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let root = match repo_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    match args.first().map(String::as_str) {
        Some("guard") => match run_guard(&root) {
            Ok(()) => ExitCode::SUCCESS,
            Err(vs) => {
                for v in vs {
                    eprintln!("GUARD VIOLATION: {v}");
                }
                ExitCode::FAILURE
            }
        },
        Some("statechart") => {
            let check = args.iter().any(|a| a == "--check");
            match run_statechart(&root, check) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("STATECHART ERROR: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        _ => {
            eprintln!("Usage: cargo run -p xtask -- <guard | statechart [--check]>");
            ExitCode::FAILURE
        }
    }
}
