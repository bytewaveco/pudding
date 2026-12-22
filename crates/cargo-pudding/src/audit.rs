use crate::{loader::CrateIndex, translate};
use quote::{ToTokens, format_ident, quote};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::rc::Rc;
use std::time::{Duration, Instant};
use syn::{
    Expr, FnArg, ItemFn, Pat, ReturnType,
    spanned::Spanned,
    visit::{self, Visit},
};

struct Edit {
    range: std::ops::Range<usize>,
    replacement: String,
    description: String,
    line: usize,
}

#[derive(Default)]
struct Edits {
    edits: Vec<Edit>,
    calls: bool,
}

impl Edits {
    fn add(&mut self, node: &impl Spanned, replacement: String, description: String) {
        let span = node.span();
        self.edits.push(Edit {
            range: span.byte_range(),
            replacement,
            description,
            line: span.start().line,
        });
    }
}

impl<'a> Visit<'a> for Edits {
    fn visit_expr(&mut self, e: &'a Expr) {
        match e {
            Expr::If(branch) => {
                if let Some((_, otherwise)) = &branch.else_branch
                    && let Expr::Block(other) = otherwise.as_ref()
                    && let [syn::Stmt::Expr(Expr::Unary(negative), None)] =
                        &branch.then_branch.stmts[..]
                    && matches!(negative.op, syn::UnOp::Neg(_))
                    && let [syn::Stmt::Expr(Expr::Lit(lit), None)] = &other.block.stmts[..]
                    && let syn::Lit::Int(n) = &lit.lit
                    && negative.expr.to_token_stream().to_string() == n.to_string()
                    && let Ok(value) = n.base10_parse::<u128>()
                    && value > 0
                {
                    let smaller =
                        syn::LitInt::new(&format!("{}{}", value - 1, n.suffix()), n.span());
                    let cond = &branch.cond;
                    self.add(
                        e,
                        quote!(if #cond { -#smaller } else { #smaller }).to_string(),
                        "move both rounding offsets toward zero".into(),
                    );
                }
                if branch.else_branch.is_none()
                    && matches!(
                        branch.then_branch.stmts.first(),
                        Some(syn::Stmt::Expr(Expr::Return(_), _))
                    )
                {
                    self.add(e, "{}".into(), "remove early return".into());
                }
            }
            Expr::Binary(b) => {
                let op = b.op.to_token_stream().to_string();
                let replacement = match op.as_str() {
                    "<" => "<=",
                    "<=" => "<",
                    ">" => ">=",
                    ">=" => ">",
                    "==" => "!=",
                    "!=" => "==",
                    "&&" => "||",
                    "||" => "&&",
                    "+" => "-",
                    "-" => "+",
                    "*" => "+",
                    "/" => "*",
                    "%" => "/",
                    _ => "",
                };
                if !replacement.is_empty() {
                    self.add(
                        &b.op,
                        replacement.into(),
                        format!("change {op} to {replacement}"),
                    );
                }
                if matches!(op.as_str(), "-" | "/" | "%") {
                    let (l, r, op) = (&b.left, &b.right, &b.op);
                    self.add(
                        e,
                        quote!(((#r) #op (#l))).to_string(),
                        "reverse operands".into(),
                    );
                }
            }
            Expr::Lit(lit) => match &lit.lit {
                syn::Lit::Int(n) => {
                    if let Ok(v) = n.base10_parse::<u128>() {
                        for next in [v.checked_sub(1), v.checked_add(1)].into_iter().flatten() {
                            self.add(
                                e,
                                format!("{next}{}", n.suffix()),
                                format!("change {v} to {next}"),
                            );
                        }
                    }
                }
                syn::Lit::Bool(b) => self.add(e, (!b.value).to_string(), "flip boolean".into()),
                _ => (),
            },
            Expr::Call(_) | Expr::MethodCall(_) | Expr::Macro(_) => self.calls = true,
            _ => (),
        }
        visit::visit_expr(self, e);
    }
}

struct Target {
    path: PathBuf,
    source: Rc<String>,
    function: ItemFn,
    edits: Vec<Edit>,
    comparable: bool,
}

fn scalar(ty: &syn::Type) -> bool {
    let t = ty.to_token_stream().to_string();
    t == "bool" || translate::IntSpec::from_name(&t).is_some()
}

fn discover(root: &Path, filter: Option<&str>) -> Result<Vec<Target>, String> {
    let index = CrateIndex::load(root)?;
    let mut reached = HashSet::new();
    for law in &index.laws {
        if filter.is_some_and(|s| !law.display_name.contains(s) && !law.fn_name.contains(s)) {
            continue;
        }
        translate::translate_tracking(&index, law, Some(&mut reached))
            .map_err(|err| err.to_string())?;
    }
    let mut targets = vec![];
    let mut sources = HashMap::new();
    for entry in index.fns_by_path.values() {
        let f = &entry.item;
        let Ok(path) = entry.file.strip_prefix(&index.root) else {
            continue;
        };
        if !path.starts_with("src")
            || !reached.contains(&(entry.file.clone(), f.sig.ident.span().byte_range().start))
        {
            continue;
        }
        let source = match sources.entry(&entry.file) {
            std::collections::hash_map::Entry::Vacant(e) => e.insert(Rc::new(
                fs::read_to_string(&entry.file).map_err(|e| e.to_string())?,
            )),
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
        }
        .clone();
        if source.get(f.sig.ident.span().byte_range()) != Some(f.sig.ident.to_string().as_str()) {
            return Err(format!("source location mismatch in {}", path.display()));
        }
        let mut visitor = Edits::default();
        let mut comparable = false;
        if let ReturnType::Type(_, ty) = &f.sig.output
            && scalar(ty)
        {
            comparable = !f.sig.inputs.is_empty()
                && f.sig.inputs.len() <= 8
                && f.sig.generics.params.is_empty()
                && f.sig
                    .inputs
                    .iter()
                    .all(|p| matches!(p,FnArg::Typed(t) if scalar(&t.ty)));
            let constants: &[&str] = if ty.to_token_stream().to_string() == "bool" {
                &["false", "true"]
            } else {
                &["0"]
            };
            for c in constants {
                visitor.add(&*f.block, format!("{{ {c} }}"), format!("return {c}"));
            }
            for p in &f.sig.inputs {
                if let FnArg::Typed(t) = p
                    && t.ty == *ty
                    && let Pat::Ident(name) = t.pat.as_ref()
                {
                    let id = &name.ident;
                    visitor.add(&*f.block, format!("{{ {id} }}"), format!("return {id}"));
                }
            }
        }
        visitor.visit_block(&f.block);
        let mut seen = HashSet::new();
        visitor.edits.retain(|edit| {
            source.get(edit.range.clone()).is_some_and(|old| {
                !old.is_empty()
                    && old
                        .split_whitespace()
                        .ne(edit.replacement.split_whitespace())
                    && seen.insert((edit.range.clone(), edit.replacement.clone()))
            })
        });
        visitor
            .edits
            .sort_by_key(|e| !e.description.contains("rounding offsets"));
        targets.push(Target {
            path: path.to_owned(),
            source,
            function: f.clone(),
            edits: visitor.edits,
            comparable: comparable && !visitor.calls,
        });
    }
    targets.sort_by_key(|t| {
        (
            t.path.clone(),
            t.function.sig.ident.span().byte_range().start,
        )
    });
    Ok(targets)
}

fn copy_tree(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let name = entry.file_name();
        let ty = entry.file_type()?;
        let to = dst.join(&name);
        if matches!(
            name.to_str(),
            Some("target" | ".git" | "node_modules" | ".lab" | ".toolchain" | ".pudding")
        ) {
            continue;
        }
        if ty.is_dir() {
            copy_tree(&entry.path(), &to)?
        } else if ty.is_file() {
            fs::copy(entry.path(), to)?;
        } else {
            return Err(io::Error::other(format!(
                "cannot stage {}",
                entry.path().display()
            )));
        }
    }
    Ok(())
}

struct Audit {
    root: PathBuf,
    target: PathBuf,
    package: Option<String>,
    lean: PathBuf,
}

impl Audit {
    fn verify(&self, filter: Option<&str>, seconds: u64) -> Result<Value, String> {
        let mut cmd = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
        cmd.current_dir(&self.root)
            .args(["--strict", "--reporter", "json"])
            .env("CARGO_TARGET_DIR", &self.target)
            .env("PUDDING_LEAN", &self.lean);
        if let Some(pkg) = &self.package {
            cmd.args(["-p", pkg]);
        }
        if let Some(s) = filter {
            cmd.args(["-t", s]);
        }
        let stdout = tempfile::NamedTempFile::new().map_err(|e| e.to_string())?;
        let stderr = tempfile::NamedTempFile::new().map_err(|e| e.to_string())?;
        cmd.stdout(stdout.reopen().map_err(|e| e.to_string())?)
            .stderr(stderr.reopen().map_err(|e| e.to_string())?);
        #[cfg(unix)]
        std::os::unix::process::CommandExt::process_group(&mut cmd, 0);
        let mut child = cmd.spawn().map_err(|e| e.to_string())?;
        let start = Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
                break status;
            }
            if start.elapsed() >= Duration::from_secs(seconds) {
                #[cfg(unix)]
                let _ = Command::new("kill")
                    .args(["-KILL", "--", &format!("-{}", child.id())])
                    .status();
                let _ = child.kill();
                let _ = child.wait();
                return Err("timeout".into());
            }
            std::thread::sleep(Duration::from_millis(15));
        };
        let mut report: Value = serde_json::from_reader(stdout.as_file()).map_err(|_| {
            let msg = fs::read_to_string(stderr.path()).unwrap_or_default();
            format!(
                "verification failed: {}",
                msg.chars().take(400).collect::<String>()
            )
        })?;
        if !report["crosscheck_skipped"].is_null() {
            return Err(report["crosscheck_skipped"].to_string());
        }
        if !status.success() && report["failed"] == 0 {
            return Err("verification error".into());
        }
        if let Some(laws) = report["laws"].as_array_mut() {
            for law in laws {
                if let Some(findings) = law["findings"].as_array_mut() {
                    for finding in findings {
                        if let Some(file) = finding["file"]
                            .as_str()
                            .and_then(|p| Path::new(p).strip_prefix(&self.root).ok())
                        {
                            finding["file"] = json!(file);
                        }
                    }
                }
            }
        }
        Ok(report)
    }
}

fn identities(report: &Value) -> Vec<String> {
    let mut keys = report["laws"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|law| format!("{}:{}:{}", law["file"], law["fn_name"], law["name"]))
        .collect::<Vec<_>>();
    keys.sort();
    keys
}

fn classify(report: &Value, baseline: &[String]) -> (&'static str, Value) {
    if identities(report) != baseline {
        return ("inconclusive", json!("law set changed"));
    }
    let laws = report["laws"].as_array().unwrap();
    if laws.iter().all(|l| l["status"] == "proved") {
        return ("survived", Value::Null);
    }
    let findings = laws
        .iter()
        .flat_map(|l| l["findings"].as_array().into_iter().flatten());
    if let Some(f) = findings.clone().find(|f| f["kind"] == "mismatch") {
        return ("inconclusive", f.clone());
    }
    if let Some(f) = findings.clone().find(|f| {
        matches!(
            f["kind"].as_str(),
            Some("counterexample" | "throws" | "inexact" | "vacuous")
        )
    }) {
        return ("killed", f.clone());
    }
    (
        "inconclusive",
        findings.into_iter().next().cloned().unwrap_or_else(|| {
            let law = laws.iter().find(|l| l["status"] != "proved").unwrap();
            json!(format!(
                "{} was {} instead of proved",
                law["name"].as_str().unwrap_or("law"),
                law["status"].as_str().unwrap_or("unclassified")
            ))
        }),
    )
}

#[test]
fn inconclusive_without_findings_names_the_law_and_status() {
    let report = json!({"laws": [{"name": "nonnegative", "status": "sampled", "findings": []}]});
    let (status, reason) = classify(&report, &identities(&report));
    assert_eq!(status, "inconclusive");
    assert!(reason.as_str().unwrap().contains("nonnegative was sampled"));
}

fn compare(audit: &Audit, t: &Target, edit: &Edit) -> Option<Value> {
    if !t.comparable {
        return None;
    }
    let mut variant = t.function.clone();
    let body = variant.block.span().byte_range();
    let mut text = t.source.get(body.clone())?.to_string();
    text.replace_range(
        edit.range.start.checked_sub(body.start)?..edit.range.end.checked_sub(body.start)?,
        &edit.replacement,
    );
    variant.block = syn::parse_str(&text).ok()?;
    let original = &t.function.sig.ident;
    let changed = format_ident!("__pudding_changed_{}", original);
    let law = format_ident!("__pudding_compare_{}", original);
    variant.sig.ident = changed.clone();
    variant.attrs.clear();
    let args = (0..variant.sig.inputs.len())
        .map(|i| format_ident!("arg{i}"))
        .collect::<Vec<_>>();
    let types = variant.sig.inputs.iter().map(|p| match p {
        FnArg::Typed(t) => &t.ty,
        _ => unreachable!(),
    });
    let domain = types
        .clone()
        .map(|t| t.to_token_stream().to_string())
        .collect::<Vec<_>>();
    let extra = quote! {
        #[cfg(test)]
        #variant
        #[cfg(test)]
        #[pudding::law]
        fn #law(#(#args:#types),*) {
            assert_eq!(#original(#(#args),*), #changed(#(#args),*));
        }
    };
    let path = audit.root.join(&t.path);
    fs::write(&path, format!("{}\n{extra}\n", t.source)).ok()?;
    let report = audit.verify(Some(&law.to_string()), 30).ok()?;
    let [result] = report["laws"].as_array()?.as_slice() else {
        return None;
    };
    if result["fn_name"] != law.to_string() {
        return None;
    }
    if result["status"] == "proved" {
        return Some(json!({"status":"equivalent","domain":domain}));
    }
    let findings = result["findings"].as_array()?;
    if findings.iter().any(|f| f["kind"] == "mismatch") {
        return None;
    }
    let finding = findings.iter().find(|f| f["kind"] == "counterexample")?;
    let inputs = &finding["inputs"];
    let values = args
        .iter()
        .map(|arg| inputs[arg.to_string()].as_str())
        .collect::<Option<Vec<_>>>()?;
    let (before, after) = finding["detail"]
        .as_str()?
        .strip_prefix("actual:")?
        .split_once("\nexpected:")?;
    let (before, after) = (before.trim(), after.trim());
    if before == after
        || !values
            .iter()
            .copied()
            .chain([before, after])
            .all(|v| matches!(v, "true" | "false") || v.parse::<num_bigint::BigInt>().is_ok())
    {
        return None;
    }
    let args = values.join(", ");
    let variant = variant.to_token_stream();
    // Other inputs may overflow. Prove and execute both outputs at this exact witness.
    let confirmation = format!(
        "#[cfg(test)] {variant}
         #[cfg(test)] #[pudding::law] fn {law}() {{
             assert_eq!({original}({args}), {before});
             assert_eq!({changed}({args}), {after});
         }}"
    );
    fs::write(&path, format!("{}\n{confirmation}\n", t.source)).ok()?;
    let confirmed = audit.verify(Some(&law.to_string()), 30).ok()?;
    let [check] = confirmed["laws"].as_array()?.as_slice() else {
        return None;
    };
    if check["fn_name"] != law.to_string() || check["status"] != "proved" {
        return None;
    }
    let regression = format!(
        "#[test]\nfn regression_{original}_{}() {{ assert_eq!({original}({args}), {before}); }}",
        edit.range.start
    );
    Some(
        json!({"status":"different","domain":domain,"inputs":inputs,"original":before,"mutant":after,"regression":regression}),
    )
}

pub fn run(args: &[String]) -> Result<(), String> {
    let (mut limit, mut json, mut regressions) = (24usize, false, false);
    let (mut root, mut filter, mut package) = (None, None, None);
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let mut value = || {
            args.next()
                .ok_or_else(|| format!("missing argument for {arg}"))
        };
        match arg.as_str() {
            "--limit" => {
                limit = value()?
                    .parse()
                    .ok()
                    .filter(|n| *n > 0)
                    .ok_or("expected a positive limit")?
            }
            "--json" => json = true,
            "--reporter" => {
                json = match value()?.as_str() {
                    "json" => true,
                    "default" => false,
                    _ => return Err("expected default or json".into()),
                }
            }
            "--regressions" => regressions = true,
            "-t" | "--name" => filter = Some(value()?.as_str()),
            "-p" | "--package" => package = Some(value()?.clone()),
            p if !p.starts_with('-') && root.is_none() => root = Some(p),
            _ => return Err(format!("unexpected argument {arg}")),
        }
    }
    let root = Path::new(root.unwrap_or("."))
        .canonicalize()
        .map_err(|e| e.to_string())?;
    if !root.join("Cargo.toml").is_file() {
        return Err("expected a crate directory".into());
    }
    let manifest = Command::new("cargo")
        .current_dir(&root)
        .args(["locate-project", "--workspace", "--message-format", "plain"])
        .output()
        .map_err(|e| e.to_string())?;
    if !manifest.status.success() {
        return Err(String::from_utf8_lossy(&manifest.stderr).into_owned());
    }
    let manifest = PathBuf::from(String::from_utf8_lossy(&manifest.stdout).trim());
    let workspace = manifest.parent().ok_or("missing workspace")?;
    let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let temp_root = temp.path().canonicalize().map_err(|e| e.to_string())?;
    if temp_root.starts_with(workspace) {
        return Err("temporary directory must be outside workspace".into());
    }
    let staged = temp_root.join("workspace");
    copy_tree(workspace, &staged).map_err(|e| e.to_string())?;
    let audit = Audit {
        root: staged.join(root.strip_prefix(workspace).map_err(|e| e.to_string())?),
        target: temp.path().join("target"),
        package,
        lean: pudding_core::lean::find_lean(Some(&root)).ok_or("Lean not installed")?,
    };
    let baseline = audit.verify(filter, 180)?;
    let keys = identities(&baseline);
    if keys.is_empty() || baseline["proved"] != keys.len() {
        return Err("baseline must prove all selected laws with runtime cross-checks".into());
    }
    let targets = discover(&audit.root, filter)?;
    let count: usize = targets.iter().map(|t| t.edits.len()).sum();
    let mut mutants = vec![];
    let mut counts = json!({"survived":0,"killed":0,"inconclusive":0});
    let mut round = 0;
    while mutants.len() < count.min(limit) {
        for t in &targets {
            if mutants.len() == limit {
                break;
            }
            let Some(edit) = t.edits.get(round) else {
                continue;
            };
            let mut changed = (*t.source).clone();
            changed.replace_range(edit.range.clone(), &edit.replacement);
            let path = audit.root.join(&t.path);
            fs::write(&path, changed).map_err(|e| e.to_string())?;
            let (status, reason) = match audit.verify(filter, 30) {
                Ok(r) => classify(&r, &keys),
                Err(e) => ("inconclusive", json!(e)),
            };
            let analysis = if status == "survived" {
                compare(&audit, t, edit).unwrap_or_else(|| json!({"status":"unknown"}))
            } else {
                Value::Null
            };
            fs::write(path, t.source.as_str()).map_err(|e| e.to_string())?;
            counts[status] = json!(counts[status].as_u64().unwrap() + 1);
            mutants.push(json!({"function":t.function.sig.ident.to_string(),"file":t.path,"line":edit.line,
                "description":edit.description,"status":status,"reason":reason,"analysis":analysis}));
        }
        round += 1;
    }
    if json {
        println!(
            "{}",
            json!({"advisory":true,"baseline":keys.len(),"counts":counts,"mutantsTested":mutants.len(),"candidatesGenerated":count,"mutants":mutants})
        );
    } else {
        println!("Advisory audit, {} laws proved", keys.len());
        for m in &mutants {
            println!(
                "  {} {}:{} {} — {}",
                m["status"].as_str().unwrap(),
                m["file"].as_str().unwrap(),
                m["line"],
                m["function"].as_str().unwrap(),
                m["description"].as_str().unwrap()
            );
            let a = &m["analysis"];
            if let Some(result) = a["status"].as_str() {
                if result == "different" {
                    println!(
                        "    {} gives {} originally and {} after mutation",
                        a["inputs"], a["original"], a["mutant"]
                    );
                    if regressions {
                        println!("{}", a["regression"].as_str().unwrap());
                    }
                } else {
                    if result == "equivalent" {
                        println!("    proved equivalent on {}", a["domain"])
                    } else {
                        println!("    equivalence unknown")
                    }
                }
            } else if m["status"] == "inconclusive" {
                println!("    {}", m["reason"])
            }
        }
        println!(
            "{} of {count} tested, {} killed, {} survived, {} inconclusive",
            mutants.len(),
            counts["killed"],
            counts["survived"],
            counts["inconclusive"]
        );
    }
    Ok(())
}
