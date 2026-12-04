use crate::domain::{Domain, Rng};
use std::collections::HashMap;
use std::env;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};

const SAMPLE_BUDGET: usize = 1_000;
const CROSS_CHECK_BUDGET: usize = 1_000;

#[derive(Debug, Clone, PartialEq, Eq)]
enum ExternalVerdict {
    Proved,
    Checked,
    Sampled,
    Failed(String),
}

fn unescape_tsv(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('t') => out.push('\t'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn normalize_path(p: &str) -> String {
    let norm = p.replace('\\', "/");
    norm.strip_prefix("./").unwrap_or(&norm).to_string()
}

fn is_path_suffix(longer: &str, shorter: &str) -> bool {
    if longer == shorter {
        return true;
    }
    if let Some(prefix) = longer.strip_suffix(shorter) {
        return prefix.ends_with('/');
    }
    false
}

fn canonical_fn_id(full_fn_path: &str) -> &str {
    // `concat!(module_path!(), "::", stringify!(fn))` starts with the crate name;
    // strip the leading crate segment so it matches `cargo_test_path`.
    full_fn_path
        .split_once("::")
        .map(|(_, rest)| rest)
        .unwrap_or(full_fn_path)
}

fn load_verdict(file: &str, fn_path: &str) -> Option<ExternalVerdict> {
    let path = env::var("PUDDING_VERDICTS_FILE").ok()?;
    let text = fs::read_to_string(path).ok()?;
    let mut map: HashMap<(String, String), ExternalVerdict> = HashMap::new();
    for line in text.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let mut parts = line.splitn(4, '\t');
        let Some(status) = parts.next() else {
            continue;
        };
        let Some(f) = parts.next() else {
            continue;
        };
        let Some(id) = parts.next() else {
            continue;
        };
        let detail = unescape_tsv(parts.next().unwrap_or(""));
        let v = match status {
            "proved" => ExternalVerdict::Proved,
            "checked" => ExternalVerdict::Checked,
            "sampled" => ExternalVerdict::Sampled,
            "failed" => ExternalVerdict::Failed(detail),
            _ => continue,
        };
        map.insert((normalize_path(&unescape_tsv(f)), unescape_tsv(id)), v);
    }
    let norm_file = normalize_path(file);
    let key_id = canonical_fn_id(fn_path);
    if let Some(v) = map.get(&(norm_file.clone(), key_id.to_string())) {
        return Some(v.clone());
    }
    // Component-boundary suffix match for relative vs absolute paths, preferring longest match.
    let mut best: Option<(usize, &ExternalVerdict)> = None;
    for ((f, id), v) in &map {
        if id == key_id && (is_path_suffix(f, &norm_file) || is_path_suffix(&norm_file, f)) {
            let score = f.len().min(norm_file.len());
            if best.is_none_or(|(b, _)| score > b) {
                best = Some((score, v));
            }
        }
    }
    best.map(|(_, v)| v.clone())
}

fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "assertion failed".to_string()
    }
}

fn is_strict(attr_strict: bool) -> bool {
    attr_strict
        || env::var("PUDDING_STRICT")
            .ok()
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

pub fn run_unit_law<F>(
    name: &str,
    fn_path: &str,
    file: &str,
    line: u32,
    strict: bool,
    _proof: Option<&str>,
    f: F,
) where
    F: Fn() + std::panic::RefUnwindSafe,
{
    let verdict = load_verdict(file, fn_path);
    if let Some(ExternalVerdict::Failed(msg)) = &verdict {
        panic!("Pudding law `{name}` failed proof ({file}:{line}):\n{msg}");
    }
    if let Err(payload) = catch_unwind(AssertUnwindSafe(f)) {
        let msg = panic_message(payload);
        if matches!(verdict, Some(ExternalVerdict::Proved)) {
            panic!(
                "Pudding cross-check mismatch for `{name}` ({file}:{line}): law was proved by Lean but panicked at runtime: {msg}"
            );
        }
        panic!("LawFailed: `{name}` ({file}:{line})\n  {msg}");
    }
    if is_strict(strict) && !matches!(verdict, Some(ExternalVerdict::Proved)) {
        panic!(
            "Pudding strict mode: law `{name}` ({file}:{line}) was executed only, not proved by Lean 4 (run via `cargo pudding`)"
        );
    }
}

pub fn run_law<T, F>(
    name: &str,
    fn_path: &str,
    file: &str,
    line: u32,
    strict: bool,
    _proof: Option<&str>,
    param_names: &[&str],
    f: F,
) where
    T: Domain,
    F: Fn(T),
{
    let verdict = load_verdict(file, fn_path);
    if let Some(ExternalVerdict::Failed(msg)) = &verdict {
        panic!("Pudding law `{name}` failed proof ({file}:{line}):\n{msg}");
    }

    let was_proved = matches!(verdict, Some(ExternalVerdict::Proved));
    let budget = if was_proved {
        CROSS_CHECK_BUDGET
    } else {
        SAMPLE_BUDGET
    };

    if let Some(all) = T::finite_values() {
        for input in all {
            if let Err(payload) = catch_unwind(AssertUnwindSafe(|| f(input.clone()))) {
                let msg = panic_message(payload);
                let shown = input.format_named(param_names);
                if was_proved {
                    panic!(
                        "Pudding cross-check mismatch for `{name}` ({file}:{line}):\n  Lean proved this law, but Rust panicked with {shown}\n  {msg}"
                    );
                }
                panic!(
                    "LawFailed: `{name}` ({file}:{line})\n  with {shown}\n  {msg}"
                );
            }
        }
        if is_strict(strict) && !was_proved {
            panic!(
                "Pudding strict mode: law `{name}` ({file}:{line}) was checked exhaustively at runtime, not proved by Lean 4 (run via `cargo pudding`)"
            );
        }
        return;
    }

    let mut rng = Rng::new(0x9e3779b9);
    for i in 0..budget {
        let input = T::sample(&mut rng, i);
        if let Err(payload) = catch_unwind(AssertUnwindSafe(|| f(input.clone()))) {
            let mut best = input;
            let mut best_msg = panic_message(payload);
            // Shrink toward a minimal counterexample
            for _pass in 0..32 {
                let mut improved = false;
                for cand in best.shrink() {
                    if let Err(p) = catch_unwind(AssertUnwindSafe(|| f(cand.clone()))) {
                        best = cand;
                        best_msg = panic_message(p);
                        improved = true;
                        break;
                    }
                }
                if !improved {
                    break;
                }
            }
            let shown = best.format_named(param_names);
            if was_proved {
                panic!(
                    "Pudding cross-check mismatch for `{name}` ({file}:{line}):\n  Lean proved this law, but Rust panicked with {shown}\n  {best_msg}"
                );
            }
            panic!(
                "LawFailed: `{name}` ({file}:{line})\n  with {shown}\n  {best_msg}"
            );
        }
    }

    if is_strict(strict) && !was_proved {
        panic!(
            "Pudding strict mode: law `{name}` ({file}:{line}) was sampled only, not proved by Lean 4 (run via `cargo pudding`)"
        );
    }
}
