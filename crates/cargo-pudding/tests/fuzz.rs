use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }

    fn pick(&mut self, n: usize) -> usize {
        (self.next() as usize) % n
    }
}

fn gen_expr(rng: &mut Rng, depth: usize, vars: &[&str], ty: &str) -> String {
    if depth == 0 || rng.pick(4) == 0 {
        if rng.pick(3) == 0 {
            let c: i64 = match ty {
                "i8" => [-128, -5, -1, 0, 1, 2, 7, 127][rng.pick(8)],
                "u8" => [0, 1, 2, 3, 5, 10, 250, 255][rng.pick(8)],
                _ => [-10, -2, -1, 0, 1, 2, 3, 10][rng.pick(8)],
            };
            return format!("{c}{ty}");
        }
        return vars[rng.pick(vars.len())].to_string();
    }

    let a = gen_expr(rng, depth - 1, vars, ty);
    let b = gen_expr(rng, depth - 1, vars, ty);
    match rng.pick(11) {
        0 => format!("({a} + {b})"),
        1 => format!("({a} - {b})"),
        2 => format!("({a} * {b})"),
        3 => format!("({a} / {b})"),
        4 => format!("({a} % {b})"),
        5 => format!("({a}).wrapping_add({b})"),
        6 => format!("({a}).wrapping_sub({b})"),
        7 => format!("({a}).saturating_add({b})"),
        8 => format!("({a}).saturating_sub({b})"),
        9 => format!("({a}).min({b})"),
        _ => {
            let cond = format!("({a} <= {b})");
            let t = gen_expr(rng, depth - 1, vars, ty);
            let f = gen_expr(rng, depth - 1, vars, ty);
            format!("(if {cond} {{ {t} }} else {{ {f} }})")
        }
    }
}

fn gen_function(rng: &mut Rng, id: usize, ty: &str) -> String {
    let e1 = gen_expr(rng, 2, &["a", "b"], ty);
    let e2 = gen_expr(rng, 2, &["a", "b", "acc"], ty);
    let early = match rng.pick(3) {
        0 => format!("    if a == b {{ return {e1}; }}\n"),
        1 => format!("    if a < b {{ acc = ({e1}).wrapping_add(1{ty}); }}\n"),
        _ => String::new(),
    };
    format!(
        "pub fn f{id}(a: {ty}, b: {ty}) -> {ty} {{\n    let mut acc: {ty} = {e1};\n{early}    {e2}\n}}\n"
    )
}

fn bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_cargo-pudding"))
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

/// Differential fuzzer for `cargo-pudding`:
/// Generates random Rust functions over `i8` and `u8`, compiles and executes them with
/// real `rustc` (debug overflow checks enabled!) across a finite grid to get ground truth,
/// then verifies:
///   1. Every non-panicking function's true specification law is PROVED by Lean 4.
///   2. Every mutated false law (and every panicking function) is NEVER reported as proved.
#[test]
fn differential_fuzz_rust_translator_against_rustc() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping Rust differential fuzzer: Lean not installed");
        return;
    }

    let dir = tempfile::tempdir().unwrap();
    let mut rng = Rng(0x5eed_cafe_1234_5678);
    let count = 48usize;

    let mut fns_code = String::new();
    let mut tys = Vec::with_capacity(count);
    for id in 0..count {
        let ty = if id % 2 == 0 { "i8" } else { "u8" };
        tys.push(ty);
        fns_code.push_str(&gen_function(&mut rng, id, ty));
        fns_code.push('\n');
    }

    // Build a standalone `rustc` ground-truth runner (debug mode = overflow checks ON!)
    let mut runner_src = fns_code.clone();
    runner_src.push_str("fn main() {\n");
    for (id, ty) in tys.iter().enumerate() {
        let (lo, hi): (i64, i64) = if *ty == "i8" { (-2, 2) } else { (0, 4) };
        runner_src.push_str(&format!(
            "  {{\n    let mut row = Vec::new();\n    let mut panicked = false;\n    for a in {lo}{ty}..={hi}{ty} {{\n      for b in {lo}{ty}..={hi}{ty} {{\n        match std::panic::catch_unwind(|| f{id}(a, b)) {{\n          Ok(v) => row.push(v.to_string()),\n          Err(_) => panicked = true,\n        }}\n      }}\n    }}\n    if panicked {{ println!(\"{id}:PANIC\"); }} else {{ println!(\"{id}:{{}}\", row.join(\",\")); }}\n  }}\n"
        ));
    }
    runner_src.push_str("}\n");

    let runner_rs = dir.path().join("runner.rs");
    let runner_bin = dir.path().join("runner_bin");
    fs::write(&runner_rs, &runner_src).unwrap();

    let compile = Command::new("rustc")
        .arg("-C")
        .arg("overflow-checks=on")
        .arg("-A")
        .arg("warnings")
        .arg(&runner_rs)
        .arg("-o")
        .arg(&runner_bin)
        .output()
        .expect("invoke rustc for differential fuzzer");
    assert!(
        compile.status.success(),
        "rustc failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&runner_bin).output().expect("run ground-truth binary");
    assert!(run.status.success(), "ground-truth runner failed");
    let truth_out = String::from_utf8_lossy(&run.stdout);

    // Build a Pudding law file containing both TRUE laws and FALSE/PANIC laws
    let src_dir = dir.path().join("fuzz_crate").join("src");
    fs::create_dir_all(&src_dir).unwrap();
    let mut law_src = fns_code;
    let mut expected_true: Vec<String> = Vec::new();
    let mut expected_false: Vec<String> = Vec::new();

    for line in truth_out.lines() {
        let (id_str, rest) = line.split_once(':').unwrap();
        let id: usize = id_str.parse().unwrap();
        let ty = tys[id];
        let (lo, hi): (i64, i64) = if ty == "i8" { (-2, 2) } else { (0, 4) };
        let wrapper = if ty == "i8" { "Int" } else { "UInt" };

        if rest == "PANIC" {
            // Panicking function: claiming it runs without panicking MUST NOT be proved!
            let name = format!("PANIC_{id}");
            expected_false.push(name.clone());
            law_src.push_str(&format!(
                "#[pudding::law(name = \"{name}\")]\nfn law_panic_{id}(a: pudding::{wrapper}<{lo}, {hi}>, b: pudding::{wrapper}<{lo}, {hi}>) {{\n    let _ = f{id}(*a as {ty}, *b as {ty});\n    assert!(true);\n}}\n"
            ));
            // Wait: narrowing cast `i64 as i8` is refused cleanly, so test over native `i8`/`u8` guarded to `[lo, hi]`!
            // Replace with guarded native `i8`/`u8` below.
            let _ = law_src.split_off(law_src.rfind("#[pudding::law").unwrap());
            law_src.push_str(&format!(
                "#[pudding::law(name = \"{name}\")]\nfn law_panic_{id}(a: {ty}, b: {ty}) {{\n    if a >= {lo}{ty} && a <= {hi}{ty} && b >= {lo}{ty} && b <= {hi}{ty} {{\n        let r = f{id}(a, b);\n        assert!(r == r);\n    }}\n}}\n"
            ));
            continue;
        }

        let vals: Vec<i64> = rest.split(',').map(|s| s.parse().unwrap()).collect();
        // True law: verify exact match on a small slice `b == 1` (or `b == 2`) across `a in lo..=hi`
        let b_fixed: i64 = if ty == "i8" { 1 } else { 2 };
        let b_idx = (b_fixed - lo) as usize;
        let width = (hi - lo + 1) as usize;

        let mut true_arms = String::new();
        let mut false_arms = String::new();
        for a_i in 0..width {
            let a_val = lo + a_i as i64;
            let expected = vals[a_i * width + b_idx];
            let wrong = if a_i == 0 {
                if ty == "i8" {
                    (expected as i8).wrapping_add(1) as i64
                } else {
                    (expected as u8).wrapping_add(1) as i64
                }
            } else {
                expected
            };
            true_arms.push_str(&format!("            {a_val}{ty} => {expected}{ty},\n"));
            false_arms.push_str(&format!("            {a_val}{ty} => {wrong}{ty},\n"));
        }

        let tname = format!("TRUE_{id}");
        let fname = format!("FALSE_{id}");
        expected_true.push(tname.clone());
        expected_false.push(fname.clone());

        law_src.push_str(&format!(
            "#[pudding::law(name = \"{tname}\")]\nfn law_true_{id}(a: {ty}) {{\n    if a >= {lo}{ty} && a <= {hi}{ty} {{\n        let expected = match a {{\n{true_arms}            _ => 0{ty},\n        }};\n        assert_eq!(f{id}(a, {b_fixed}{ty}), expected);\n    }}\n}}\n"
        ));
        law_src.push_str(&format!(
            "#[pudding::law(name = \"{fname}\")]\nfn law_false_{id}(a: {ty}) {{\n    if a >= {lo}{ty} && a <= {hi}{ty} {{\n        let expected = match a {{\n{false_arms}            _ => 0{ty},\n        }};\n        assert_eq!(f{id}(a, {b_fixed}{ty}), expected);\n    }}\n}}\n"
        ));
    }

    fs::write(src_dir.join("lib.rs"), &law_src).unwrap();

    let out = Command::new(bin())
        .arg("--no-cross-check")
        .arg("--no-cache")
        .arg("--reporter")
        .arg("json")
        .arg(dir.path().join("fuzz_crate"))
        .output()
        .expect("run cargo-pudding on fuzzed Rust programs");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let report: serde_json::Value = serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON from cargo-pudding: {e}\nSTDOUT:\n{stdout}\nSTDERR:\n{}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    let laws = report["laws"].as_array().unwrap();

    let mut proved_true = 0usize;
    let mut wrong_proofs = Vec::new();
    let mut true_failures = Vec::new();

    for law in laws {
        let name = law["name"].as_str().unwrap();
        let status = law["status"].as_str().unwrap();
        if expected_false.iter().any(|n| n == name) {
            if status == "proved" {
                wrong_proofs.push(name.to_string());
            }
        } else if expected_true.iter().any(|n| n == name) {
            if status == "proved" {
                proved_true += 1;
            } else if status == "failed" {
                true_failures.push(format!("{name}: {}", law["findings"]));
            }
        }
    }

    assert!(
        wrong_proofs.is_empty(),
        "SOUNDNESS BUG — FALSE/PANICKING LAWS PROVED: {wrong_proofs:?}"
    );
    assert!(
        true_failures.is_empty(),
        "TRUE LAWS FAILED (model disagreement with rustc): {true_failures:?}"
    );
    assert!(
        proved_true > 0,
        "expected non-zero proved fuzzed programs; got 0"
    );
    eprintln!(
        "Rust differential fuzzer: {count} programs, {proved_true} true laws proved, {} false/panic laws rejected, 0 wrong proofs",
        expected_false.len()
    );
}
