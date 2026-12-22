mod audit;
mod loader;
mod regression;
mod translate;

use loader::CrateIndex;
use pudding_core::protocol::{
    self, Finding, FindingKind, ProveBatchRequest, ProveLawRequest, Status,
};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashSet};
use std::env;
use std::fs;
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

const BUNDLED_SKILL: &str = include_str!("../skills/pudding/SKILL.md");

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
    #[serde(skip_serializing_if = "Option::is_none")]
    regression: Option<String>,
    #[serde(skip)]
    test_path: String,
    #[serde(skip)]
    cargo_target: CargoTarget,
    #[serde(skip)]
    proof_script: Option<String>,
    #[serde(skip)]
    used_authored_proof: bool,
    #[serde(skip)]
    all_finite: bool,
    #[serde(skip)]
    cached_theorems: usize,
    file: String,
    line: usize,
    status: Status,
    theorems: usize,
    cases: usize,
    findings: Vec<Finding>,
    notes: Vec<String>,
}

#[derive(Debug, Serialize)]
struct ReceiptTaint {
    code: &'static str,
    message: String,
}

#[derive(Debug, Serialize)]
struct ReceiptInput {
    path: String,
    role: &'static str,
    sha256: String,
}

#[derive(Debug, Serialize)]
struct ReceiptAuthoredProof {
    law: String,
    file: String,
    line: usize,
    proof_sha256: String,
}

#[derive(Debug, Serialize)]
struct ReceiptLaw {
    name: String,
    file: String,
    line: usize,
    status: Status,
    proof_mode: &'static str,
    obligations: usize,
    cases: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof_sha256: Option<String>,
}

#[derive(Debug, Serialize)]
struct ReceiptCounts {
    proved: usize,
    checked: usize,
    sampled: usize,
    failed: usize,
    skipped: usize,
    todo: usize,
}

#[derive(Debug, Serialize)]
struct ReceiptOptions {
    strict: bool,
    cross_check: bool,
    cache: bool,
    pre_check: bool,
    package: Option<String>,
    filters: Vec<String>,
    name_filter: Option<String>,
}

#[derive(Debug, Serialize)]
struct Receipt {
    schema_version: u32,
    verdict: &'static str,
    ok: bool,
    pudding_version: &'static str,
    language: &'static str,
    backend: &'static str,
    compiler: &'static str,
    lean_version: String,
    lean_trust_level: u32,
    options: ReceiptOptions,
    taints: Vec<ReceiptTaint>,
    counts: ReceiptCounts,
    obligations: usize,
    cached_obligations: usize,
    cases: usize,
    authored_proofs: Vec<ReceiptAuthoredProof>,
    inputs: Vec<ReceiptInput>,
    laws: Vec<ReceiptLaw>,
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    format!("{:x}", h.finalize())
}

fn short_lean_version(raw: &str) -> String {
    if let Some(rest) = raw.split("version ").nth(1) {
        let ver = rest
            .split(|c: char| c.is_whitespace() || c == ',')
            .next()
            .unwrap_or(raw);
        if !ver.is_empty() {
            return ver.to_string();
        }
    }
    raw.to_string()
}

fn write_receipt_atomic(path: &Path, receipt: &Receipt) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory for {}: {e}", path.display()))?;
    }
    let json = serde_json::to_string_pretty(receipt)
        .map_err(|e| format!("failed to serialize receipt: {e}"))?
        + "\n";
    let mut tmp_os = path.as_os_str().to_os_string();
    tmp_os.push(format!(".tmp.{}", std::process::id()));
    let tmp = PathBuf::from(tmp_os);
    fs::write(&tmp, json).map_err(|e| format!("failed to write {}: {e}", tmp.display()))?;
    fs::rename(&tmp, path).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("failed to move receipt to {}: {e}", path.display())
    })
}

fn write_failed_receipt(path: &Path, receipt: &Receipt) {
    if let Err(e) = write_receipt_atomic(path, receipt) {
        eprintln!("warning: could not write failure receipt: {e}");
    }
}

#[allow(clippy::too_many_arguments)]
fn build_failed_receipt(
    strict: bool,
    cross_check: bool,
    use_cache: bool,
    pre_check: bool,
    package: Option<&str>,
    name_filter: Option<&str>,
    lean_version: &str,
) -> Receipt {
    let mut taints = Vec::new();
    if !cross_check {
        taints.push(ReceiptTaint {
            code: "cross_check_disabled",
            message: "laws were not executed against the real code (--no-cross-check)".into(),
        });
    }
    if !pre_check {
        taints.push(ReceiptTaint {
            code: "pre_check_disabled",
            message: "pre-proof `cargo check --tests` was skipped (--no-check)".into(),
        });
    }
    if package.is_some() || name_filter.is_some() {
        taints.push(ReceiptTaint {
            code: "filtered_run",
            message: "only a filtered subset of laws ran".into(),
        });
    }
    Receipt {
        schema_version: 1,
        verdict: "failed",
        ok: false,
        pudding_version: env!("CARGO_PKG_VERSION"),
        language: "rust",
        backend: "rust",
        compiler: "rustc",
        lean_version: short_lean_version(lean_version),
        lean_trust_level: 0,
        options: ReceiptOptions {
            strict,
            cross_check,
            cache: use_cache,
            pre_check,
            package: package.map(String::from),
            filters: Vec::new(),
            name_filter: name_filter.map(String::from),
        },
        taints,
        counts: ReceiptCounts {
            proved: 0,
            checked: 0,
            sampled: 0,
            failed: 0,
            skipped: 0,
            todo: 0,
        },
        obligations: 0,
        cached_obligations: 0,
        cases: 0,
        authored_proofs: Vec::new(),
        inputs: Vec::new(),
        laws: Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_receipt(
    index: &CrateIndex,
    manifest_snapshot: Option<(PathBuf, String)>,
    summary: &RunReport,
    ok: bool,
    had_parse_errors: bool,
    crosscheck_skipped: Option<&str>,
    strict: bool,
    cross_check: bool,
    use_cache: bool,
    pre_check: bool,
    package: Option<&str>,
    name_filter: Option<&str>,
) -> Receipt {
    let mut taints = Vec::new();
    if !cross_check {
        taints.push(ReceiptTaint {
            code: "cross_check_disabled",
            message: "laws were not executed against the real code (--no-cross-check)".into(),
        });
    } else if let Some(reason) = crosscheck_skipped {
        taints.push(ReceiptTaint {
            code: "cross_check_skipped",
            message: reason.to_string(),
        });
    }
    if !pre_check {
        taints.push(ReceiptTaint {
            code: "pre_check_disabled",
            message: "pre-proof `cargo check --tests` was skipped (--no-check)".into(),
        });
    }
    if package.is_some() || name_filter.is_some() {
        taints.push(ReceiptTaint {
            code: "filtered_run",
            message: "only a filtered subset of laws ran".into(),
        });
    }
    let unproved = summary.checked + summary.sampled;
    if unproved > 0 {
        taints.push(ReceiptTaint {
            code: "unproved_laws",
            message: format!(
                "{unproved} {} only executed, not proved",
                if unproved == 1 { "law was" } else { "laws were" }
            ),
        });
    }
    if summary.skipped > 0 {
        taints.push(ReceiptTaint {
            code: "skipped_laws",
            message: format!(
                "{} {} skipped",
                summary.skipped,
                if summary.skipped == 1 { "law was" } else { "laws were" }
            ),
        });
    }
    if had_parse_errors {
        taints.push(ReceiptTaint {
            code: "parse_errors",
            message: "one or more Rust source files had parse errors".into(),
        });
    }
    if ok && summary.proved == 0 {
        taints.push(ReceiptTaint {
            code: "no_laws_proved",
            message: "no laws were proved in this run".into(),
        });
    }

    let base_dir = if index.root.is_file() {
        index.root.parent().unwrap_or(&index.root)
    } else {
        &index.root
    };
    let law_files: HashSet<PathBuf> = index.laws.iter().map(|l| l.file.clone()).collect();
    let mut input_map: BTreeMap<String, ReceiptInput> = BTreeMap::new();
    let mut unhashed = 0usize;
    let mut add_input = |file: &Path, role: &'static str, prehashed: Option<&str>| {
        let digest = if let Some(h) = prehashed {
            Some(h.to_string())
        } else if let Some(h) = index.file_hashes.get(file) {
            Some(h.clone())
        } else {
            fs::read(file).ok().map(|b| sha256_hex(&b))
        };
        let Some(sha256) = digest else {
            unhashed += 1;
            return;
        };
        let canon = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
        let path = rel_display(base_dir, &canon).replace('\\', "/");
        input_map.entry(path.clone()).or_insert(ReceiptInput {
            path,
            role,
            sha256,
        });
    };
    for lf in &law_files {
        add_input(lf, "law", None);
    }
    for file in index.file_crate.keys() {
        if !law_files.contains(file) {
            add_input(file, "source", None);
        }
    }
    if let Some((manifest, digest)) = manifest_snapshot {
        add_input(&manifest, "config", Some(&digest));
    }
    if unhashed > 0 {
        taints.push(ReceiptTaint {
            code: "unhashed_inputs",
            message: format!(
                "{unhashed} {} could not be hashed",
                if unhashed == 1 { "input file" } else { "input files" }
            ),
        });
    }

    let mut authored_proofs = Vec::new();
    let mut receipt_laws = Vec::with_capacity(summary.laws.len());
    for l in &summary.laws {
        let proof_sha256 = if l.used_authored_proof {
            l.proof_script.as_deref().map(|s| sha256_hex(s.as_bytes()))
        } else {
            None
        };
        let norm_file = l.file.replace('\\', "/");
        if let Some(digest) = &proof_sha256
            && l.status == Status::Proved
        {
            authored_proofs.push(ReceiptAuthoredProof {
                law: l.name.clone(),
                file: norm_file.clone(),
                line: l.line,
                proof_sha256: digest.clone(),
            });
        }
        let proof_mode = match l.status {
            Status::Failed => "failed",
            Status::Skipped | Status::Todo => "skipped",
            Status::Checked | Status::Sampled => "executed",
            Status::Proved => {
                if proof_sha256.is_some() {
                    "authored"
                } else if l.all_finite {
                    "finite"
                } else {
                    "automatic"
                }
            }
        };
        receipt_laws.push(ReceiptLaw {
            name: l.name.clone(),
            file: norm_file,
            line: l.line,
            status: l.status,
            proof_mode,
            obligations: l.theorems,
            cases: l.cases,
            proof_sha256,
        });
    }

    let verdict = if !ok {
        "failed"
    } else if !taints.is_empty() {
        "tainted"
    } else {
        "proved"
    };

    let cached_obligations: usize = summary.laws.iter().map(|l| l.cached_theorems).sum();

    Receipt {
        schema_version: 1,
        verdict,
        ok,
        pudding_version: env!("CARGO_PKG_VERSION"),
        language: "rust",
        backend: "rust",
        compiler: "rustc",
        lean_version: short_lean_version(&summary.lean_version),
        lean_trust_level: 0,
        options: ReceiptOptions {
            strict,
            cross_check,
            cache: use_cache,
            pre_check,
            package: package.map(String::from),
            filters: Vec::new(),
            name_filter: name_filter.map(String::from),
        },
        taints,
        counts: ReceiptCounts {
            proved: summary.proved,
            checked: summary.checked,
            sampled: summary.sampled,
            failed: summary.failed,
            skipped: summary.skipped,
            todo: 0,
        },
        obligations: summary.theorems,
        cached_obligations,
        cases: summary.cases,
        authored_proofs,
        inputs: input_map.into_values().collect(),
        laws: receipt_laws,
    }
}

#[derive(Debug, Serialize)]
struct RunReport {
    #[serde(skip_serializing_if = "Option::is_none")]
    crosscheck_skipped: Option<String>,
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

    if args.first().map(String::as_str) == Some("skill") {
        print!("{BUNDLED_SKILL}");
        return ExitCode::SUCCESS;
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

    if args.first().is_some_and(|s| s == "audit") {
        return match audit::run(&args[1..]) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("audit: {e}");
                ExitCode::from(1)
            }
        };
    }
    let mut regressions = false;
    let mut strict = false;
    let mut use_cache = true;
    let mut cross_check = true;
    let mut pre_check = true;
    let mut emit_path: Option<PathBuf> = None;
    let mut receipt_path: Option<PathBuf> = None;
    let mut scan = 0;
    while scan < args.len() {
        match args[scan].as_str() {
            "--" => break,
            "--receipt" => {
                if scan + 1 < args.len() {
                    let p = PathBuf::from(&args[scan + 1]);
                    let _ = fs::remove_file(&p);
                    receipt_path = Some(p);
                }
                scan += 2;
            }
            other if other.starts_with("--receipt=") => {
                let val = &other["--receipt=".len()..];
                if !val.is_empty() {
                    let p = PathBuf::from(val);
                    let _ = fs::remove_file(&p);
                    receipt_path = Some(p);
                }
                scan += 1;
            }
            "--emit" | "--reporter" | "-t" | "--name" | "-p" | "--package" => {
                scan += 2;
            }
            _ => {
                scan += 1;
            }
        }
    }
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
            "--regressions" => regressions = true,
            "--no-cache" => use_cache = false,
            "--no-cross-check" => cross_check = false,
            "--no-check" => pre_check = false,
            "--emit" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for --emit");
                    return ExitCode::from(2);
                }
                emit_path = Some(PathBuf::from(&args[i]));
            }
            "--receipt" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for --receipt");
                    return ExitCode::from(2);
                }
                let p = PathBuf::from(&args[i]);
                let _ = fs::remove_file(&p);
                receipt_path = Some(p);
            }
            other if other.starts_with("--receipt=") => {
                let val = &other["--receipt=".len()..];
                if val.is_empty() {
                    eprintln!("missing value for --receipt");
                    return ExitCode::from(2);
                }
                let p = PathBuf::from(val);
                let _ = fs::remove_file(&p);
                receipt_path = Some(p);
            }
            "--reporter" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for --reporter");
                    return ExitCode::from(2);
                }
                reporter = match args[i].as_str() {
                    "verbose" => Reporter::Verbose,
                    "json" => Reporter::Json,
                    "github" => Reporter::Github,
                    _ => Reporter::Default,
                };
            }
            "-t" | "--name" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for {}", args[i - 1]);
                    return ExitCode::from(2);
                }
                name_filter = Some(args[i].clone());
            }
            "-p" | "--package" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for {}", args[i - 1]);
                    return ExitCode::from(2);
                }
                package = Some(args[i].clone());
            }
            other if !other.starts_with('-') => {
                target_path = Some(PathBuf::from(other));
            }
            other => {
                if let Some(rp) = &receipt_path {
                    let r = build_failed_receipt(
                        strict,
                        cross_check,
                        use_cache,
                        pre_check,
                        package.as_deref(),
                        name_filter.as_deref(),
                        "none",
                    );
                    write_failed_receipt(rp, &r);
                }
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
                if let Some(rp) = &receipt_path {
                    let r = build_failed_receipt(
                        strict,
                        cross_check,
                        use_cache,
                        pre_check,
                        package.as_deref(),
                        name_filter.as_deref(),
                        "none",
                    );
                    write_failed_receipt(rp, &r);
                }
                eprintln!(
                    "Rust type-check failed; fix compiler errors before proving laws:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                );
                return ExitCode::from(1);
            }
            Err(e) => {
                if let Some(rp) = &receipt_path {
                    let r = build_failed_receipt(
                        strict,
                        cross_check,
                        use_cache,
                        pre_check,
                        package.as_deref(),
                        name_filter.as_deref(),
                        "none",
                    );
                    write_failed_receipt(rp, &r);
                }
                eprintln!(
                    "failed to run `cargo check --tests` (pass --no-check to skip): {e}"
                );
                return ExitCode::from(1);
            }
            Ok(_) => {}
        }
    }
    let manifest_snapshot = cargo_dir_for(&root).and_then(|d| {
        let m = d
            .ancestors()
            .map(|a| a.join("Cargo.toml"))
            .find(|p| p.is_file())?;
        fs::read(&m).ok().map(|b| (m, sha256_hex(&b)))
    });
    let index = match CrateIndex::load(&root) {
        Ok(idx) => idx,
        Err(e) => {
            if let Some(rp) = &receipt_path {
                let r = build_failed_receipt(
                    strict,
                    cross_check,
                    use_cache,
                    pre_check,
                    package.as_deref(),
                    name_filter.as_deref(),
                    "none",
                );
                write_failed_receipt(rp, &r);
            }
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
        let mut receipt_err = false;
        if let Some(rp) = &receipt_path {
            let empty = RunReport {
                crosscheck_skipped: None,
                lean_version: "none".to_string(),
                laws: Vec::new(),
                proved: 0,
                checked: 0,
                sampled: 0,
                skipped: 0,
                failed: 0,
                theorems: 0,
                cases: 0,
                elapsed_ms: started.elapsed().as_millis(),
            };
            let r = build_receipt(
                &index,
                manifest_snapshot,
                &empty,
                !had_parse_errors,
                had_parse_errors,
                None,
                strict,
                cross_check,
                use_cache,
                pre_check,
                package.as_deref(),
                name_filter.as_deref(),
            );
            if let Err(e) = write_receipt_atomic(rp, &r) {
                eprintln!("error: {e}");
                receipt_err = true;
            }
        }
        eprintln!("No #[pudding::law] functions found under {}", root.display());
        return if had_parse_errors || receipt_err {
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
                if let Some(rp) = &receipt_path {
                    let r = build_failed_receipt(
                        strict,
                        cross_check,
                        use_cache,
                        pre_check,
                        package.as_deref(),
                        name_filter.as_deref(),
                        "none",
                    );
                    write_failed_receipt(rp, &r);
                }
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
        for (idx, res) in prove_indices.into_iter().zip(resp.results) {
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
                let all_finite = !res.emitted_statements.is_empty()
                    && res
                        .emitted_statements
                        .iter()
                        .all(|s| pudding_core::lean::proof_kind(s) == pudding_core::lean::ProofKind::Finite);
                let used_authored_proof = res
                    .emitted_statements
                    .iter()
                    .any(|s| pudding_core::lean::proof_kind(s) == pudding_core::lean::ProofKind::Authored);
                reports.push(LawOutcomeReport {
                    name: law.display_name.clone(),
                    fn_name: law.fn_name.clone(),
                    regression: None,
                    test_path,
                    cargo_target,
                    proof_script: law.proof.clone(),
                    used_authored_proof,
                    all_finite,
                    cached_theorems: res.cached_theorems,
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
                    regression: None,
                    test_path,
                    cargo_target,
                    proof_script: law.proof.clone(),
                    used_authored_proof: false,
                    all_finite: false,
                    cached_theorems: 0,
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
    let mut crosscheck_skipped: Option<String> = None;
    if cross_check {
        if let Some(cargo_dir) = cargo_dir_for(&root) {
            if let Some(err) = run_cargo_crosscheck(&cargo_dir, package.as_deref(), &mut reports) {
                crosscheck_skipped = Some(err);
            }
        } else {
            crosscheck_skipped = Some(
                "cross-check did not run because no Cargo.toml was found for the target path"
                    .to_string(),
            );
        }
    }

    if regressions {
        for (law, report) in laws.iter().zip(&mut reports) {
            report.regression = report.findings.iter().find_map(|f| regression::generate(&index, law, f));
        }
    }
    let proved = reports.iter().filter(|r| r.status == Status::Proved).count();
    let checked = reports.iter().filter(|r| r.status == Status::Checked).count();
    let sampled = reports.iter().filter(|r| r.status == Status::Sampled).count();
    let skipped = reports.iter().filter(|r| r.status == Status::Skipped).count();
    let failed = reports.iter().filter(|r| r.status == Status::Failed).count();
    let theorems: usize = reports.iter().map(|r| r.theorems).sum();
    let cases: usize = reports.iter().map(|r| r.cases).sum();

    let summary = RunReport {
        crosscheck_skipped: crosscheck_skipped.clone(),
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

    let ok = summary.failed == 0 && !had_parse_errors && !emit_failed;
    let mut receipt_failed = false;
    if let Some(rp) = &receipt_path {
        let receipt = build_receipt(
            &index,
            manifest_snapshot,
            &summary,
            ok,
            had_parse_errors,
            crosscheck_skipped.as_deref(),
            strict,
            cross_check,
            use_cache,
            pre_check,
            package.as_deref(),
            name_filter.as_deref(),
        );
        if let Err(e) = write_receipt_atomic(rp, &receipt) {
            eprintln!("error: {e}");
            receipt_failed = true;
        }
    }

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

    if !ok || receipt_failed {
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

fn run_cargo_crosscheck(
    root: &Path,
    package: Option<&str>,
    reports: &mut [LawOutcomeReport],
) -> Option<String> {
    let to_check: Vec<usize> = reports
        .iter()
        .enumerate()
        .filter(|(_, r)| r.status != Status::Failed)
        .map(|(i, _)| i)
        .collect();
    if to_check.is_empty() {
        return None;
    }

    let mut skipped_reason: Option<String> = None;

    let Ok(mut verdict_file) = tempfile::NamedTempFile::new() else {
        return Some("cross-check skipped: could not create temporary verdict file".to_string());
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
                    } else if r.status == Status::Proved
                        && !passed_tests.contains(&r.test_path)
                    {
                        let msg = format!(
                            "cross-check skipped: `{}` did not execute under `cargo test`",
                            r.test_path
                        );
                        if skipped_reason.is_none() {
                            skipped_reason = Some(msg.clone());
                        }
                        r.notes.push(msg);
                    } else if matches!(r.status, Status::Checked | Status::Sampled)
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
                let msg = format!("cross-check skipped: could not run `cargo test`: {e}");
                if skipped_reason.is_none() {
                    skipped_reason = Some(msg.clone());
                }
                for idx in idxs {
                    if reports[idx].status == Status::Sampled {
                        reports[idx].status = Status::Skipped;
                    }
                    reports[idx].notes.push(msg.clone());
                }
            }
        }
    }
    skipped_reason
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
            if let Some(code) = &law.regression {
                println!("{code}");
            }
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
  cargo pudding audit [PATH] [--limit N] [--json] [-t NAME] [--regressions]
  cargo pudding install-lean [--full] [--local]
  cargo pudding skill               Print the bundled agent SKILL.md
  cargo-pudding --bridge            Single-shot JSON prover bridge
  cargo-pudding --rpc               Persistent NDJSON RPC bridge for TS/external frontends

OPTIONS:
  -t, --name <pattern>    Only check laws matching this substring
  -p, --package <name>    Cargo package to pass to `cargo check` / `cargo test`
  --regressions           Print runnable tests for concrete counterexamples
  --strict                Fail when a law is only executed, not proved
  --no-cache              Ignore cached theorem proofs
  --no-check              Skip pre-proof `cargo check --tests`
  --no-cross-check        Skip running `cargo test` cross-checks
  --emit <file>           Write the generated Lean 4 theorems to <file>
  --receipt <file>        Write a JSON verification receipt to <file>
  --reporter <kind>       default | verbose | json | github"
    );
}
