mod loader;
mod translate;

use loader::CrateIndex;
use pudding_core::protocol::{
    self, Finding, FindingKind, ProveBatchRequest, ProveLawRequest, Status,
};
use serde::Serialize;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Reporter {
    Default,
    Verbose,
    Json,
    Github,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CargoTarget {
    Lib,
    Bin,
    Test(String),
    Example(String),
    Bench(String),
}

#[derive(Debug, Serialize)]
struct LawOutcomeReport {
    name: String,
    fn_name: String,
    #[serde(skip)]
    test_path: String,
    #[serde(skip)]
    cargo_target: CargoTarget,
    file: String,
    line: usize,
    status: Status,
    theorems: usize,
    cases: usize,
    findings: Vec<Finding>,
    notes: Vec<String>,
}

#[derive(Debug, Serialize)]
struct RunReport {
    lean_version: String,
    laws: Vec<LawOutcomeReport>,
    proved: usize,
    checked: usize,
    sampled: usize,
    skipped: usize,
    failed: usize,
    theorems: usize,
    cases: usize,
    elapsed_ms: u128,
}

fn run_bridge() -> ExitCode {
    let mut input = String::new();
    if let Err(e) = io::stdin().read_to_string(&mut input) {
        eprintln!("pudding bridge: failed to read stdin: {e}");
        return ExitCode::from(2);
    }
    let req: ProveBatchRequest = match serde_json::from_str(&input) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("pudding bridge: invalid JSON request: {e}");
            return ExitCode::from(2);
        }
    };
    match protocol::prove_batch(&req) {
        Ok(resp) => {
            let out = serde_json::to_string(&resp).unwrap();
            let _ = io::stdout().write_all(out.as_bytes());
            let _ = io::stdout().write_all(b"\n");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("pudding bridge error: {e}");
            ExitCode::from(1)
        }
    }
}

fn run_rpc() -> ExitCode {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    for line in stdin.lock().lines() {
        let Ok(line) = line else {
            break;
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let resp = match serde_json::from_str::<protocol::RpcRequest>(trimmed) {
            Ok(req) => protocol::handle_rpc(req),
            Err(e) => protocol::RpcResponse::Error {
                message: format!("invalid RPC request JSON: {e}"),
            },
        };
        if serde_json::to_writer(&mut out, &resp).is_err()
            || out.write_all(b"\n").is_err()
            || out.flush().is_err()
        {
            break;
        }
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let mut args: Vec<String> = env::args().skip(1).collect();
    // When invoked as `cargo pudding ...`, Cargo passes "pudding" as the first argument.
    if args.first().map(String::as_str) == Some("pudding") {
        args.remove(0);
    }

    if args.iter().any(|a| a == "--bridge") {
        return run_bridge();
    }

    if args.iter().any(|a| a == "--rpc") {
        return run_rpc();
    }

    if args.first().map(String::as_str) == Some("install-lean") {
        let full = args.iter().any(|a| a == "--full");
        let local = args.iter().any(|a| a == "--local");
        let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        return match pudding_core::install::install_lean(&cwd, full, local) {
            Ok(_) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("error: {e}");
                ExitCode::from(1)
            }
        };
    }

    if args.iter().any(|a| a == "-h" || a == "--help") {
        print_help();
        return ExitCode::SUCCESS;
    }

    let mut strict = false;
    let mut use_cache = true;
    let mut cross_check = true;
    let mut pre_check = true;
    let mut emit_path: Option<PathBuf> = None;
    let mut reporter = if env::var("GITHUB_ACTIONS").ok().as_deref() == Some("true") {
        Reporter::Github
    } else {
        Reporter::Default
    };
    let mut name_filter: Option<String> = None;
    let mut package: Option<String> = None;
    let mut target_path: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--strict" => strict = true,
            "--no-cache" => use_cache = false,
            "--no-cross-check" => cross_check = false,
            "--no-check" => pre_check = false,
            "--emit" => {
                i += 1;
                if i < args.len() {
                    emit_path = Some(PathBuf::from(&args[i]));
                }
            }
            "--reporter" => {
                i += 1;
                if i < args.len() {
                    reporter = match args[i].as_str() {
                        "verbose" => Reporter::Verbose,
                        "json" => Reporter::Json,
                        "github" => Reporter::Github,
                        _ => Reporter::Default,
                    };
                }
            }
            "-t" | "--name" => {
                i += 1;
                if i < args.len() {
                    name_filter = Some(args[i].clone());
                }
            }
            "-p" | "--package" => {
                i += 1;
                if i < args.len() {
                    package = Some(args[i].clone());
                }
            }
            other if !other.starts_with('-') => {
                target_path = Some(PathBuf::from(other));
            }
            other => {
                eprintln!("unknown option: {other}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let started = Instant::now();
    let root = target_path.unwrap_or_else(|| env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));

    // Pre-proof `cargo check --tests` gate so ill-typed Rust stops before anything is proved.
    if pre_check && let Some(cargo_dir) = cargo_dir_for(&root) {
        let mut check_cmd = Command::new("cargo");
        check_cmd.arg("check").arg("--tests").arg("--quiet");
        if let Some(pkg) = &package {
            check_cmd.arg("-p").arg(pkg);
        }
        check_cmd.current_dir(&cargo_dir);
        match check_cmd.output() {
            Ok(out) if !out.status.success() => {
                eprintln!(
                    "Rust type-check failed; fix compiler errors before proving laws:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                );
                return ExitCode::from(1);
            }
            Err(e) => {
                eprintln!(
                    "failed to run `cargo check --tests` (pass --no-check to skip): {e}"
                );
                return ExitCode::from(1);
            }
            Ok(_) => {}
        }
    }
    let index = match CrateIndex::load(&root) {
        Ok(idx) => idx,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(1);
        }
    };

    let had_parse_errors = !index.parse_errors.is_empty();
    if had_parse_errors {
        for err in &index.parse_errors {
            eprintln!("parse error: {err}");
        }
    }

    let laws: Vec<_> = index
        .laws
        .iter()
        .filter(|l| {
            name_filter
                .as_ref()
                .is_none_or(|pat| l.display_name.contains(pat) || l.fn_name.contains(pat))
        })
        .cloned()
        .collect();

    if laws.is_empty() {
        eprintln!("No #[pudding::law] functions found under {}", root.display());
        return if had_parse_errors {
            ExitCode::from(1)
        } else {
            ExitCode::SUCCESS
        };
    }

    // Step 1: Translate each law symbolically; unsupported laws fall back to execution.
    enum Prepared {
        Translated,
        Refused(String),
    }

    let mut prepared: Vec<Prepared> = Vec::with_capacity(laws.len());
    let mut prove_indices: Vec<usize> = Vec::new();
    let mut batch_reqs: Vec<ProveLawRequest> = Vec::new();

    for (idx, law) in laws.iter().enumerate() {
        match translate::translate_law(&index, law) {
            Ok(tr) => {
                let req = ProveLawRequest {
                    name: law.display_name.clone(),
                    file: rel_display(&index.root, &law.file),
                    line: law.line,
                    binders: tr.binders,
                    obligations: tr.obligations,
                    fn_defs: tr.fn_defs,
                    proof: law.proof.clone(),
                    use_cache,
                    lean_path: None,
                    cwd: Some(index.root.display().to_string()),
                };
                prove_indices.push(idx);
                batch_reqs.push(req);
                prepared.push(Prepared::Translated);
            }
            Err(unsup) => {
                prepared.push(Prepared::Refused(format!("not proved: {unsup}")));
            }
        }
    }

    // Step 2: Prove all translated laws via pudding-core + Lean 4.
    let batch_resp = if !batch_reqs.is_empty() {
        match protocol::prove_batch(&ProveBatchRequest {
            laws: batch_reqs,
            use_cache,
            lean_path: None,
            cwd: Some(index.root.display().to_string()),
            emit_lean: emit_path.is_some(),
        }) {
            Ok(r) => Some(r),
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    let mut emit_failed = false;
    if let (Some(out_file), Some(resp)) = (&emit_path, &batch_resp)
        && let Some(lean_src) = &resp.emitted_lean
        && let Err(e) = fs::write(out_file, lean_src)
    {
        eprintln!("failed to write {}: {e}", out_file.display());
        emit_failed = true;
    }

    let lean_version = batch_resp
        .as_ref()
        .map(|r| r.lean_version.clone())
        .unwrap_or_else(|| "none".to_string());

    let mut prove_results: BTreeMap<usize, protocol::ProveLawResponse> = BTreeMap::new();
    if let Some(resp) = batch_resp {
        for (idx, res) in prove_indices.into_iter().zip(resp.results.into_iter()) {
            prove_results.insert(idx, res);
        }
    }

    let will_run_crosscheck = cross_check && cargo_dir_for(&root).is_some();
    let mut reports: Vec<LawOutcomeReport> = Vec::with_capacity(laws.len());
    for (idx, law) in laws.iter().enumerate() {
        let rel = rel_display(&index.root, &law.file);
        let test_path = cargo_test_path(&law.module_path, &law.fn_name);
        let cargo_target = cargo_target_of(&law.module_path);
        match &prepared[idx] {
            Prepared::Translated => {
                let res = prove_results.remove(&idx).unwrap();
                reports.push(LawOutcomeReport {
                    name: law.display_name.clone(),
                    fn_name: law.fn_name.clone(),
                    test_path,
                    cargo_target,
                    file: rel,
                    line: law.line,
                    status: res.status,
                    theorems: res.theorems,
                    cases: res.cases,
                    findings: res.findings,
                    notes: res.notes,
                });
            }
            Prepared::Refused(reason) => {
                let status = if strict || law.strict {
                    Status::Failed
                } else if will_run_crosscheck {
                    Status::Sampled
                } else {
                    Status::Skipped
                };
                let mut findings = Vec::new();
                if status == Status::Failed {
                    findings.push(Finding {
                        kind: FindingKind::Unsupported,
                        message: format!("strict mode: {reason}"),
                        file: rel.clone(),
                        line: law.line,
                        column: 1,
                        text: None,
                        inputs: None,
                        detail: None,
                    });
                }
                reports.push(LawOutcomeReport {
                    name: law.display_name.clone(),
                    fn_name: law.fn_name.clone(),
                    test_path,
                    cargo_target,
                    file: rel,
                    line: law.line,
                    status,
                    theorems: 0,
                    cases: 0,
                    findings,
                    notes: vec![reason.clone()],
                });
            }
        }
    }

    // Step 3: Cross-check proved laws and execute refused laws via `cargo test`.
    if cross_check && let Some(cargo_dir) = cargo_dir_for(&root) {
        run_cargo_crosscheck(&cargo_dir, package.as_deref(), &mut reports);
    }

    let proved = reports.iter().filter(|r| r.status == Status::Proved).count();
    let checked = reports.iter().filter(|r| r.status == Status::Checked).count();
    let sampled = reports.iter().filter(|r| r.status == Status::Sampled).count();
    let skipped = reports.iter().filter(|r| r.status == Status::Skipped).count();
    let failed = reports.iter().filter(|r| r.status == Status::Failed).count();
    let theorems: usize = reports.iter().map(|r| r.theorems).sum();
    let cases: usize = reports.iter().map(|r| r.cases).sum();

    let summary = RunReport {
        lean_version,
        laws: reports,
        proved,
        checked,
        sampled,
        skipped,
        failed,
        theorems,
        cases,
        elapsed_ms: started.elapsed().as_millis(),
    };

    match reporter {
        Reporter::Json => {
            println!("{}", serde_json::to_string_pretty(&summary).unwrap());
        }
        Reporter::Github => {
            print_report(&summary, false);
            print_github_annotations(&summary);
        }
        Reporter::Default | Reporter::Verbose => {
            print_report(&summary, reporter == Reporter::Verbose);
        }
    }

    if summary.failed > 0 || had_parse_errors || emit_failed {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn cargo_target_of(module_path: &[String]) -> CargoTarget {
    match module_path.first().map(String::as_str) {
        Some("__test") if module_path.len() >= 2 => CargoTarget::Test(module_path[1].clone()),
        Some("__example") if module_path.len() >= 2 => CargoTarget::Example(module_path[1].clone()),
        Some("__bench") if module_path.len() >= 2 => CargoTarget::Bench(module_path[1].clone()),
        Some("__bin") => CargoTarget::Bin,
        _ => CargoTarget::Lib,
    }
}

fn cargo_dir_for(path: &Path) -> Option<PathBuf> {
    let start = if path.is_file() {
        path.parent()?
    } else {
        path
    };
    let mut cur = Some(start);
    while let Some(d) = cur {
        if d.join("Cargo.toml").is_file() {
            return Some(start.to_path_buf());
        }
        cur = d.parent();
    }
    None
}

fn cargo_test_path(module_path: &[String], fn_name: &str) -> String {
    let inner = match module_path.first().map(String::as_str) {
        Some("__test" | "__example" | "__bench") if module_path.len() >= 2 => &module_path[2..],
        Some("__bin") => &module_path[1..],
        _ => module_path,
    };
    if inner.is_empty() {
        fn_name.to_string()
    } else {
        format!("{}::{fn_name}", inner.join("::"))
    }
}

fn escape_tsv(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            other => out.push(other),
        }
    }
    out
}

fn run_cargo_crosscheck(root: &Path, package: Option<&str>, reports: &mut [LawOutcomeReport]) {
    let to_check: Vec<usize> = reports
        .iter()
        .enumerate()
        .filter(|(_, r)| r.status != Status::Failed)
        .map(|(i, _)| i)
        .collect();
    if to_check.is_empty() {
        return;
    }

    let Ok(mut verdict_file) = tempfile::NamedTempFile::new() else {
        return;
    };
    for r in reports.iter() {
        let status_str = match r.status {
            Status::Proved => "proved",
            Status::Checked => "checked",
            Status::Sampled => "sampled",
            Status::Failed => "failed",
            _ => continue,
        };
        let detail = r
            .findings
            .first()
            .map(|f| escape_tsv(&f.message))
            .unwrap_or_default();
        let _ = writeln!(
            verdict_file,
            "{status_str}\t{}\t{}\t{detail}",
            escape_tsv(&r.file),
            escape_tsv(&r.test_path)
        );
    }
    let _ = verdict_file.flush();

    // If two checked laws share the same test_path across distinct Cargo targets (e.g.
    // `tests/a.rs::check` and `tests/b.rs::check`), invoke `cargo test` per target so
    // results cannot cross-match; otherwise run a single batched `cargo test --no-fail-fast`.
    let mut seen_paths: std::collections::HashMap<&str, &CargoTarget> =
        std::collections::HashMap::new();
    let mut has_target_collision = false;
    for &idx in &to_check {
        let r = &reports[idx];
        if let Some(prev) = seen_paths.insert(r.test_path.as_str(), &r.cargo_target)
            && *prev != r.cargo_target
        {
            has_target_collision = true;
            break;
        }
    }

    let groups: Vec<(Option<CargoTarget>, Vec<usize>)> = if has_target_collision {
        let mut by_target: Vec<(CargoTarget, Vec<usize>)> = Vec::new();
        for idx in to_check {
            let tgt = reports[idx].cargo_target.clone();
            if let Some((_, list)) = by_target.iter_mut().find(|(t, _)| *t == tgt) {
                list.push(idx);
            } else {
                by_target.push((tgt, vec![idx]));
            }
        }
        by_target
            .into_iter()
            .map(|(t, idxs)| (Some(t), idxs))
            .collect()
    } else {
        vec![(None, to_check)]
    };

    for (target_scope, idxs) in groups {
        let mut cmd = Command::new("cargo");
        cmd.arg("test").arg("--no-fail-fast");
        if let Some(pkg) = package {
            cmd.arg("-p").arg(pkg);
        }
        if let Some(ref scope) = target_scope {
            match scope {
                CargoTarget::Lib => {
                    cmd.arg("--lib");
                }
                CargoTarget::Bin => {
                    cmd.arg("--bins");
                }
                CargoTarget::Test(name) => {
                    cmd.arg("--test").arg(name);
                }
                CargoTarget::Example(name) => {
                    cmd.arg("--example").arg(name);
                }
                CargoTarget::Bench(name) => {
                    cmd.arg("--bench").arg(name);
                }
            }
        }
        cmd.current_dir(root);
        cmd.env("PUDDING_VERDICTS_FILE", verdict_file.path());

        match cmd.output() {
            Ok(out) => {
                let stdout = String::from_utf8_lossy(&out.stdout);
                let stderr = String::from_utf8_lossy(&out.stderr);
                let mut failed_tests: std::collections::HashSet<String> =
                    std::collections::HashSet::new();
                let mut passed_tests: std::collections::HashSet<String> =
                    std::collections::HashSet::new();

                for line in stdout.lines() {
                    let trimmed = line.trim();
                    if let Some(rest) = trimmed.strip_prefix("test ") {
                        if let Some(name) = rest.strip_suffix(" ... FAILED") {
                            failed_tests.insert(name.trim().to_string());
                        } else if let Some(name) = rest.strip_suffix(" ... ok") {
                            passed_tests.insert(name.trim().to_string());
                        }
                    }
                }

                if !out.status.success() && failed_tests.is_empty() && passed_tests.is_empty() {
                    let detail = format!("{stdout}\n{stderr}");
                    for idx in idxs {
                        let r = &mut reports[idx];
                        let kind = if r.status == Status::Proved {
                            FindingKind::Mismatch
                        } else {
                            FindingKind::Counterexample
                        };
                        r.status = Status::Failed;
                        r.findings.push(Finding {
                            kind,
                            message: "cross-check failed: `cargo test` exited abnormally"
                                .to_string(),
                            file: r.file.clone(),
                            line: r.line,
                            column: 1,
                            text: None,
                            inputs: None,
                            detail: Some(detail.trim().chars().take(1200).collect()),
                        });
                    }
                    continue;
                }

                for idx in idxs {
                    let r = &mut reports[idx];
                    if failed_tests.contains(&r.test_path) {
                        let kind = if r.status == Status::Proved {
                            FindingKind::Mismatch
                        } else {
                            FindingKind::Counterexample
                        };
                        let msg = if r.status == Status::Proved {
                            "cross-check failed: Lean proved this law, but Rust execution panicked"
                        } else {
                            "law failed during runtime execution"
                        };
                        r.status = Status::Failed;
                        r.findings.push(Finding {
                            kind,
                            message: msg.to_string(),
                            file: r.file.clone(),
                            line: r.line,
                            column: 1,
                            text: None,
                            inputs: None,
                            detail: Some(
                                extract_test_failure(&stdout, &r.test_path, &r.fn_name)
                                    .unwrap_or_else(|| stdout.trim().chars().take(1000).collect()),
                            ),
                        });
                    } else if r.status == Status::Sampled
                        && !passed_tests.contains(&r.test_path)
                    {
                        r.status = Status::Failed;
                        r.findings.push(Finding {
                            kind: FindingKind::Unsupported,
                            message:
                                "law was not proved by Lean and did not execute under `cargo test`"
                                    .to_string(),
                            file: r.file.clone(),
                            line: r.line,
                            column: 1,
                            text: None,
                            inputs: None,
                            detail: None,
                        });
                    }
                }
            }
            Err(e) => {
                for idx in idxs {
                    if reports[idx].status == Status::Sampled {
                        reports[idx].status = Status::Skipped;
                    }
                    reports[idx]
                        .notes
                        .push(format!("cross-check skipped: could not run `cargo test`: {e}"));
                }
            }
        }
    }
}

fn extract_test_failure(stdout: &str, test_path: &str, fn_name: &str) -> Option<String> {
    let exact = format!("---- {test_path} stdout ----");
    if let Some(start) = stdout.find(&exact) {
        let rest = &stdout[start + exact.len()..];
        let end = rest
            .find("\n---- ")
            .or_else(|| rest.find("\nfailures:"))
            .unwrap_or(rest.len());
        return Some(rest[..end].trim().chars().take(1000).collect());
    }
    let suffix = format!("::{fn_name}");
    let mut offset = 0;
    for line in stdout.split_inclusive('\n') {
        let trimmed = line.trim();
        if let Some(inner) = trimmed
            .strip_prefix("---- ")
            .and_then(|s| s.strip_suffix(" stdout ----"))
            && (inner == fn_name || inner.ends_with(&suffix))
        {
            let rest = &stdout[offset + line.len()..];
            let end = rest
                .find("\n---- ")
                .or_else(|| rest.find("\nfailures:"))
                .unwrap_or(rest.len());
            return Some(rest[..end].trim().chars().take(1000).collect());
        }
        offset += line.len();
    }
    None
}

fn print_github_annotations(summary: &RunReport) {
    for law in &summary.laws {
        if law.status != Status::Failed {
            continue;
        }
        for f in &law.findings {
            let msg = f.message.replace('\n', "%0A");
            println!(
                "::error file={},line={},col={},title={}::{}",
                f.file, f.line, f.column, law.name, msg
            );
        }
    }
}

fn rel_display(root: &Path, file: &Path) -> String {
    file.strip_prefix(root)
        .unwrap_or(file)
        .display()
        .to_string()
}

fn print_report(summary: &RunReport, verbose: bool) {
    let mut by_file: BTreeMap<&str, Vec<&LawOutcomeReport>> = BTreeMap::new();
    for r in &summary.laws {
        by_file.entry(r.file.as_str()).or_default().push(r);
    }

    for (file, laws) in by_file {
        let any_failed = laws.iter().any(|l| l.status == Status::Failed);
        let any_fallback = laws
            .iter()
            .any(|l| matches!(l.status, Status::Checked | Status::Sampled));
        let mark = if any_failed {
            "✗"
        } else if any_fallback {
            "~"
        } else {
            "✓"
        };
        println!(" {mark} {file} ({} laws)", laws.len());

        for law in laws {
            if !verbose && law.status == Status::Proved {
                continue;
            }
            let sym = match law.status {
                Status::Proved => "✓",
                Status::Checked | Status::Sampled => "~",
                Status::Failed => "✗",
                _ => "-",
            };
            let suffix = match law.status {
                Status::Checked => "  executed on all finite inputs, not proved",
                Status::Sampled => "  executed on sampled inputs, not proved",
                Status::Skipped => "  not proved (runtime check skipped)",
                _ => "",
            };
            println!("   {sym} {}{suffix}", law.name);
            for note in &law.notes {
                println!("      note: {note}");
            }
            for f in &law.findings {
                println!("      {}", f.message);
                if let Some(txt) = &f.text {
                    println!("      {}:{}:{}  {txt}", f.file, f.line, f.column);
                }
                if let Some(inputs) = &f.inputs
                    && !inputs.is_empty()
                {
                    let shown = loader::format_fields_debug(inputs);
                    println!("      with {shown}");
                }
                if let Some(detail) = &f.detail {
                    for line in detail.lines() {
                        println!("      {line}");
                    }
                }
            }
        }
    }

    println!();
    let mut counts = Vec::new();
    if summary.proved > 0 {
        counts.push(format!("{} proved", summary.proved));
    }
    if summary.checked > 0 {
        counts.push(format!("{} checked only", summary.checked));
    }
    if summary.sampled > 0 {
        counts.push(format!("{} sampled only", summary.sampled));
    }
    if summary.skipped > 0 {
        counts.push(format!("{} skipped", summary.skipped));
    }
    if summary.failed > 0 {
        counts.push(format!("{} failed", summary.failed));
    }
    println!("  Laws    {}", counts.join(", "));
    println!(
        "  Proofs  {} theorems, {} finite cases, Lean {}",
        summary.theorems, summary.cases, summary.lean_version
    );
    println!("  Time    {} ms", summary.elapsed_ms);
}

fn print_help() {
    println!(
        "cargo pudding — Prove laws about Rust functions with Lean 4

USAGE:
  cargo pudding [OPTIONS] [PATH]
  cargo pudding install-lean [--full] [--local]
  cargo-pudding --bridge            Single-shot JSON prover bridge
  cargo-pudding --rpc               Persistent NDJSON RPC bridge for TS/external frontends

OPTIONS:
  -t, --name <pattern>    Only check laws matching this substring
  -p, --package <name>    Cargo package to pass to `cargo check` / `cargo test`
  --strict                Fail when a law is only executed, not proved
  --no-cache              Ignore cached theorem proofs
  --no-check              Skip pre-proof `cargo check --tests`
  --no-cross-check        Skip running `cargo test` cross-checks
  --emit <file>           Write the generated Lean 4 theorems to <file>
  --reporter <kind>       default | verbose | json | github"
    );
}
