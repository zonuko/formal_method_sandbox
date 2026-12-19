use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde::Deserialize;
use verified_core::{
    authorize_ticket_action, SeatStatus, TicketAction, TicketActorRole, BPS_DENOM,
    MAX_LEDGER_TOTAL, MAX_SAFE_JS_INT, MAX_SEATS, MAX_TICKET_PRICE, PRIMARY_FEE_BPS,
    REFUND_FEE_CAP, RESALE_FEE_BPS,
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
        .ok_or_else(|| String::from("Failed to resolve workspace root"))
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    Ok(())
}

fn collect_tsx_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_tsx_files(&path, out)?;
        } else if matches!(path.extension().and_then(|s| s.to_str()), Some("tsx" | "ts")) {
            out.push(path);
        }
    }
    Ok(())
}

fn run_guard(root: &Path) -> Result<(), Vec<String>> {
    let mut violations = Vec::new();

    // 1. Verus チート検出 & 言い訳禁止（crates/verified-core）
    let mut core_files = Vec::new();
    if let Err(e) = collect_rs_files(&root.join("crates/verified-core/src"), &mut core_files) {
        violations.push(e);
    }
    let forbidden_core_tokens = [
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
                for (line_idx, line) in content.lines().enumerate() {
                    let trimmed = line.trim();
                    if trimmed.starts_with("//") {
                        continue;
                    }
                    for token in &forbidden_core_tokens {
                        if line.contains(token) {
                            violations.push(format!(
                                "[verus-cheat-guard] {}:{} contains forbidden token `{}`",
                                file.display(),
                                line_idx + 1,
                                token
                            ));
                        }
                    }
                }
            }
            Err(e) => violations.push(format!("Failed to read {}: {e}", file.display())),
        }
    }

    // 2. verified-core 依存境界（I/O・WASM 依存禁止）
    let core_cargo = root.join("crates/verified-core/Cargo.toml");
    match fs::read_to_string(&core_cargo) {
        Ok(content) => {
            for banned_dep in ["wasm-bindgen", "tokio", "axum", "sqlx", "reqwest"] {
                if content.contains(banned_dep) {
                    violations.push(format!(
                        "[crate-boundary] verified-core/Cargo.toml must not depend on `{banned_dep}`"
                    ));
                }
            }
        }
        Err(e) => violations.push(format!("Failed to read {}: {e}", core_cargo.display())),
    }

    // 3. wasm-bridge ロジック混入禁止（薄い FFI 境界を維持）
    let mut bridge_files = Vec::new();
    if let Err(e) = collect_rs_files(&root.join("crates/wasm-bridge/src"), &mut bridge_files) {
        violations.push(e);
    }
    let forbidden_bridge_tokens = [
        "SeatStatus::",
        "TicketAction::",
        "PRIMARY_FEE_BPS",
        "RESALE_FEE_BPS",
        "REFUND_FEE_CAP",
        "#[allow(",
        "TODO",
        "FIXME",
    ];
    for file in &bridge_files {
        match fs::read_to_string(file) {
            Ok(content) => {
                let line_count = content.lines().count();
                if line_count > 180 {
                    violations.push(format!(
                        "[wasm-bridge-thinness] {} has {} lines (> 180); keep logic inside verified-core",
                        file.display(),
                        line_count
                    ));
                }
                for (line_idx, line) in content.lines().enumerate() {
                    let trimmed = line.trim();
                    if trimmed.starts_with("//") {
                        continue;
                    }
                    for token in &forbidden_bridge_tokens {
                        if line.contains(token) {
                            violations.push(format!(
                                "[wasm-bridge-guard] {}:{} contains forbidden domain token `{}`",
                                file.display(),
                                line_idx + 1,
                                token
                            ));
                        }
                    }
                }
            }
            Err(e) => violations.push(format!("Failed to read {}: {e}", file.display())),
        }
    }

    // 4. feature-map.json 契約チェック（UI 実装が存在する場合、全 UI 要素が data-feature を持つ）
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
                    if let Err(e) = collect_tsx_files(&ui_src, &mut ui_files) {
                        violations.push(e);
                    }
                    let mut combined_ui = String::new();
                    for f in &ui_files {
                        if let Ok(s) = fs::read_to_string(f) {
                            combined_ui.push_str(&s);
                            combined_ui.push('\n');
                        }
                    }
                    let mut seen_ids = BTreeSet::new();
                    for feat in &map.features {
                        if !seen_ids.insert(feat.id.clone()) {
                            violations.push(format!(
                                "[feature-map] duplicate feature id `{}`",
                                feat.id
                            ));
                        }
                        if feat.layer == "ui" {
                            let expected_feature = format!("data-feature=\"{}\"", feat.id);
                            let expected_testid = format!("data-testid=\"{}\"", feat.test_id);
                            if !combined_ui.contains(&expected_feature) {
                                violations.push(format!(
                                    "[feature-map] missing `{}` in packages/ui/src",
                                    expected_feature
                                ));
                            }
                            if !combined_ui.contains(&expected_testid) {
                                violations.push(format!(
                                    "[feature-map] missing `{}` in packages/ui/src",
                                    expected_testid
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
    let statuses = [
        SeatStatus::Available,
        SeatStatus::Held,
        SeatStatus::Issued,
        SeatStatus::ListedForResale,
        SeatStatus::CheckedIn,
        SeatStatus::Refunded,
    ];
    let roles = [
        TicketActorRole::Buyer,
        TicketActorRole::Holder,
        TicketActorRole::Organizer,
        TicketActorRole::System,
        TicketActorRole::Outsider,
    ];
    let actions = [
        TicketAction::Hold,
        TicketAction::ExpireHold,
        TicketAction::ReleaseHold,
        TicketAction::ConfirmPurchase,
        TicketAction::ListForResale,
        TicketAction::CancelResale,
        TicketAction::BuyResale,
        TicketAction::CheckIn,
        TicketAction::Refund,
    ];

    let mut out = String::new();
    out.push_str("# Generated State Chart & Verified Domain Rules\n\n");
    out.push_str(
        "> AUTO-GENERATED by `cargo run -p xtask -- statechart` directly from `verified_core::authorize_ticket_action`. Do not edit manually.\n\n",
    );
    out.push_str("## 1. Ticket Seat State Machine (Mermaid)\n\n");
    out.push_str("```mermaid\nstateDiagram-v2\n    [*] --> Available\n");

    let mut rows = Vec::new();
    for status in statuses {
        for role in roles {
            for action in actions {
                if let Some(next) = authorize_ticket_action(status, role, action) {
                    out.push_str(&format!(
                        "    {status:?} --> {next:?}: {action:?} ({role:?})\n"
                    ));
                    rows.push(format!(
                        "| `{status:?}` | `{role:?}` | `{action:?}` | `{next:?}` |"
                    ));
                }
            }
        }
    }
    out.push_str("    CheckedIn --> [*]\n    Refunded --> [*]\n```\n\n");

    out.push_str("## 2. Exhaustive Transition & Authorization Matrix\n\n");
    out.push_str("| Current Status | Actor Role | Action | Next Status |\n");
    out.push_str("| --- | --- | --- | --- |\n");
    for row in rows {
        out.push_str(&row);
        out.push('\n');
    }

    out.push_str("\n## 3. Verified Numeric Constants & JS 53-bit Safety Bounds\n\n");
    out.push_str("| Constant | Value | Meaning |\n");
    out.push_str("| --- | ---: | --- |\n");
    out.push_str(&format!(
        "| `MAX_SEATS` | {MAX_SEATS} | Max seats per event ledger |\n"
    ));
    out.push_str(&format!(
        "| `MAX_TICKET_PRICE` | {MAX_TICKET_PRICE} | Max face value (JPY) |\n"
    ));
    out.push_str(&format!(
        "| `MAX_LEDGER_TOTAL` | {MAX_LEDGER_TOTAL} | Max cumulative ledger total (< JS MAX_SAFE_INTEGER) |\n"
    ));
    out.push_str(&format!(
        "| `MAX_SAFE_JS_INT` | {MAX_SAFE_JS_INT} | JS `Number.MAX_SAFE_INTEGER` (2^53 - 1) |\n"
    ));
    out.push_str(&format!(
        "| `PRIMARY_FEE_BPS` | {PRIMARY_FEE_BPS} / {BPS_DENOM} | Primary platform fee (10%) |\n"
    ));
    out.push_str(&format!(
        "| `RESALE_FEE_BPS` | {RESALE_FEE_BPS} / {BPS_DENOM} | Official resale fee (5%) |\n"
    ));
    out.push_str(&format!(
        "| `REFUND_FEE_CAP` | {REFUND_FEE_CAP} | Refund handling fee cap (JPY, clamped to paid amount) |\n"
    ));

    out
}

fn run_statechart(root: &Path, check_only: bool) -> Result<(), String> {
    let generated = generate_statechart_markdown();
    let target = root.join("artifacts/state-chart.md");
    if check_only {
        let existing = fs::read_to_string(&target)
            .map_err(|e| format!("Failed to read {}: {e}", target.display()))?;
        let norm_existing = existing.replace("\r\n", "\n");
        let norm_generated = generated.replace("\r\n", "\n");
        if norm_existing != norm_generated {
            return Err(String::from(
                "artifacts/state-chart.md is out of date! Run `cargo run -p xtask -- statechart`.",
            ));
        }
        println!("xtask statechart --check passed (matches verified-core implementation).");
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
            Err(violations) => {
                for v in violations {
                    eprintln!("GUARD VIOLATION: {v}");
                }
                ExitCode::FAILURE
            }
        },
        Some("statechart") => {
            let check_only = args.iter().any(|a| a == "--check");
            match run_statechart(&root, check_only) {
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
