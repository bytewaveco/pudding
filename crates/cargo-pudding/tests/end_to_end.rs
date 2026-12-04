use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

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

#[test]
fn proves_examples_rs_with_lean_and_cross_check() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping end-to-end test: Lean not installed");
        return;
    }

    let examples_dir = workspace_root().join("examples-rs");
    let out = Command::new(bin())
        .arg("--reporter")
        .arg("json")
        .arg("--no-cache")
        .arg("-p")
        .arg("examples-rs")
        .arg(&examples_dir)
        .output()
        .expect("run cargo-pudding on examples-rs");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "cargo-pudding failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );

    let report: serde_json::Value = serde_json::from_str(&stdout).expect("valid JSON report");
    let proved = report["proved"].as_u64().unwrap();
    let sampled = report["sampled"].as_u64().unwrap();
    let failed = report["failed"].as_u64().unwrap();

    assert_eq!(failed, 0, "unexpected failures: {stdout}");
    assert_eq!(proved, 28, "expected 28 proved laws, got: {stdout}");
    assert_eq!(sampled, 1, "expected 1 sampled fallback law, got: {stdout}");

    // Under --strict, the fallback law must fail.
    let strict_out = Command::new(bin())
        .arg("--strict")
        .arg("--no-cross-check")
        .arg("--reporter")
        .arg("json")
        .arg(&examples_dir)
        .output()
        .expect("run cargo-pudding --strict");
    assert!(!strict_out.status.success(), "--strict must fail when a law falls back");
}

#[test]
fn catches_false_overflow_vacuous_and_refuses_unsafe() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping fixture test: Lean not installed");
        return;
    }

    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();

    fs::write(
        src_dir.join("lib.rs"),
        r#"
pub fn buggy_page_count(items: u64, per_page: u64) -> u64 {
    (items / per_page) + 1
}

pub fn naive_abs(x: i8) -> i8 {
    if x < 0 { -x } else { x }
}

pub fn unsafe_id(x: i64) -> i64 {
    unsafe { x }
}

pub fn non_terminating(n: i64) -> i64 {
    non_terminating(n)
}

#[pudding::law(name = "FALSE: last page never empty")]
fn false_page_count(items: pudding::UInt<1, 1_000_000>, per_page: pudding::UInt<1, 100>) {
    assert!((buggy_page_count(*items, *per_page) - 1) * *per_page < *items);
}

#[pudding::law(name = "OVERFLOW: i8::MIN negation panics")]
fn overflow_i8_abs(x: i8) {
    assert!(naive_abs(x) >= 0);
}

#[pudding::law(name = "VACUOUS: impossible guard")]
fn vacuous_guard(x: i64) {
    if x > 10 && x < 5 {
        assert!(x == 7);
    }
}

#[pudding::law(name = "SAMPLED: unsafe refused")]
fn unsafe_refused(x: i64) {
    assert_eq!(unsafe_id(x), x);
}

#[pudding::law(name = "UNPROVED: non-terminating recursion rejected")]
fn non_terminating_rejected(n: i64) {
    assert_eq!(non_terminating(n), 0);
}
"#,
    )
    .unwrap();

    let out = Command::new(bin())
        .arg("--no-cross-check")
        .arg("--no-cache")
        .arg("--reporter")
        .arg("json")
        .arg(dir.path())
        .output()
        .expect("run cargo-pudding on fixtures");

    assert!(!out.status.success(), "fixtures contain failing laws");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let report: serde_json::Value = serde_json::from_str(&stdout).expect("valid JSON");
    let laws = report["laws"].as_array().unwrap();

    let find = |prefix: &str| {
        laws.iter()
            .find(|l| l["name"].as_str().unwrap().starts_with(prefix))
            .unwrap_or_else(|| panic!("missing law {prefix} in {stdout}"))
    };

    let false_law = find("FALSE:");
    assert_eq!(false_law["status"], "failed");
    assert_eq!(false_law["findings"][0]["kind"], "counterexample");
    assert_eq!(false_law["findings"][0]["inputs"]["items"], "1");
    assert_eq!(false_law["findings"][0]["inputs"]["per_page"], "1");

    let overflow_law = find("OVERFLOW:");
    assert_eq!(overflow_law["status"], "failed");
    assert_eq!(overflow_law["findings"][0]["kind"], "inexact");
    assert_eq!(overflow_law["findings"][0]["inputs"]["x"], "-128");

    let vacuous_law = find("VACUOUS:");
    assert_eq!(vacuous_law["status"], "failed");
    assert_eq!(vacuous_law["findings"][0]["kind"], "vacuous");

    let sampled_law = find("SAMPLED:");
    assert_eq!(sampled_law["status"], "sampled");

    let non_term = find("UNPROVED:");
    assert_eq!(non_term["status"], "failed");
    assert_eq!(non_term["findings"][0]["kind"], "unproved");
}

#[test]
fn bridge_proves_serialized_ts_style_ir_request() {
    let Some(lean_bin) = pudding_core::lean::find_lean(Some(&workspace_root())) else {
        eprintln!("skipping bridge test: Lean not installed");
        return;
    };

    // Exact JSON wire format a TypeScript frontend sends to `cargo-pudding --bridge`
    let req_json = serde_json::json!({
        "use_cache": false,
        "lean_path": lean_bin.to_string_lossy(),
        "emit_lean": true,
        "laws": [
            {
                "name": "TS crossover: abs(x) >= 0n",
                "file": "examples/money.law.ts",
                "line": 20,
                "binders": [
                    { "name": "x0", "label": "x", "ty": "int", "num": false }
                ],
                "obligations": [
                    {
                        "kind": "expect",
                        "guard": { "t": "lit", "ty": "bool", "value": { "k": "bool", "v": true } },
                        "claim": {
                            "t": "op",
                            "ty": "bool",
                            "op": "le",
                            "args": [
                                { "t": "lit", "ty": "int", "value": { "k": "int", "v": "0" } },
                                {
                                    "t": "op",
                                    "ty": "int",
                                    "op": "ite",
                                    "args": [
                                        {
                                            "t": "op",
                                            "ty": "bool",
                                            "op": "lt",
                                            "args": [
                                                { "t": "var", "ty": "int", "name": "x0" },
                                                { "t": "lit", "ty": "int", "value": { "k": "int", "v": "0" } }
                                            ]
                                        },
                                        {
                                            "t": "op",
                                            "ty": "int",
                                            "op": "neg",
                                            "args": [{ "t": "var", "ty": "int", "name": "x0" }]
                                        },
                                        { "t": "var", "ty": "int", "name": "x0" }
                                    ]
                                }
                            ]
                        },
                        "file": "examples/money.law.ts",
                        "line": 21,
                        "column": 3,
                        "text": "expect(abs(x) >= 0n).toBe(true)"
                    }
                ]
            }
        ]
    });

    let mut child = Command::new(bin())
        .arg("--bridge")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn cargo-pudding --bridge");

    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(req_json.to_string().as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "bridge failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );

    let resp: serde_json::Value = serde_json::from_str(&stdout).expect("valid JSON response");
    assert_eq!(resp["results"][0]["status"], "proved");
    assert_eq!(resp["results"][0]["theorems"], 1);
    assert!(resp["emitted_lean"].as_str().unwrap().contains("theorem c0"));
}

#[test]
fn proves_workspace_from_generics_and_disambiguated_types() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping workspace test: Lean not installed");
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let pudding_path = workspace_root().join("crates/pudding");

    // Virtual Cargo workspace with two crates: `domain_lib` (production) and `app_laws` (laws).
    fs::write(
        tmp.path().join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"domain-lib\", \"app-laws\"]\n",
    )
    .unwrap();

    // Crate 1: `domain-lib` (unannotated production code)
    let dom = tmp.path().join("domain-lib");
    fs::create_dir_all(dom.join("src")).unwrap();
    fs::write(
        dom.join("Cargo.toml"),
        "[package]\nname = \"domain-lib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        dom.join("src/lib.rs"),
        r#"
pub mod auth {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Error {
        Denied,
    }

    pub fn check_positive(n: i64) -> Result<i64, Error> {
        if n > 0 { Ok(n) } else { Err(Error::Denied) }
    }
}

pub mod billing {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Error {
        AuthFailed,
        TooLarge,
    }

    impl From<crate::auth::Error> for Error {
        fn from(_: crate::auth::Error) -> Self {
            Error::AuthFailed
        }
    }

    pub fn authorize_charge(cents: i64) -> Result<i64, Error> {
        let valid = crate::auth::check_positive(cents)?;
        if valid > 1000 {
            Err(Error::TooLarge)
        } else {
            Ok(valid)
        }
    }
}

pub fn swap_pair<A, B>(a: A, b: B) -> (B, A) {
    (b, a)
}
"#,
    )
    .unwrap();

    // Crate 2: `app-laws` (depends on `domain-lib` + `pudding`)
    let app = tmp.path().join("app-laws");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::create_dir_all(app.join("tests")).unwrap();
    fs::write(
        app.join("Cargo.toml"),
        format!(
            "[package]\nname = \"app-laws\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ndomain-lib = {{ path = \"../domain-lib\" }}\n\n[dev-dependencies]\npudding = {{ path = \"{}\" }}\n",
            pudding_path.display()
        ),
    )
    .unwrap();
    fs::write(app.join("src/lib.rs"), "").unwrap();
    fs::write(
        app.join("tests/workspace_law.rs"),
        r#"
use domain_lib::billing::{self, authorize_charge};
use domain_lib::swap_pair;
use pudding::{Int, law};

#[law(name = "cross-crate From/? and disambiguated Error enums prove cleanly")]
fn charge_error_conversion(cents: Int<-100, 2000>) {
    let c = cents.value();
    let res = authorize_charge(c);
    if c <= 0 {
        assert_eq!(res, Err(billing::Error::AuthFailed));
    } else if c > 1000 {
        assert_eq!(res, Err(billing::Error::TooLarge));
    } else {
        assert_eq!(res, Ok(c));
    }
}

#[law(name = "generic swap_pair is an involution across crates")]
fn swap_pair_involution(a: Int<-50, 50>, b: bool) {
    let (x, y) = swap_pair(a.value(), b);
    let (a2, b2) = swap_pair(x, y);
    assert_eq!(a2, a.value());
    assert_eq!(b2, b);
}
"#,
    )
    .unwrap();

    let out = Command::new(bin())
        .arg("--reporter")
        .arg("json")
        .arg("--no-cache")
        .arg("--strict")
        .arg(&app)
        .output()
        .expect("run cargo-pudding on multi-crate workspace");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "workspace proof failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    let report: serde_json::Value = serde_json::from_str(&stdout).expect("valid JSON report");
    assert_eq!(report["proved"].as_u64(), Some(2), "report: {stdout}");
    assert_eq!(report["failed"].as_u64(), Some(0), "report: {stdout}");
}

#[test]
fn soundness_regressions_refused_or_caught() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping soundness regression test: Lean not installed");
        return;
    }

    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();

    fs::write(
        src_dir.join("lib.rs"),
        r#"
#[derive(Debug, Clone, Copy)]
pub struct CustomEq(pub i64);

impl PartialEq for CustomEq {
    fn eq(&self, _other: &Self) -> bool {
        false
    }
}

pub fn mutate_if_true(flag: bool, x: &mut i64) -> bool {
    *x = 99;
    flag
}

pub fn shadow_param(mut x: i64) -> i64 {
    {
        let x = x + 1;
        let _ = x;
    }
    x
}

#[pudding::law(name = "VACUOUS: empty law body")]
fn vacuous_empty(x: i64) {
    let _ = x;
}

#[pudding::law(name = "VACUOUS: dead branch assert")]
fn vacuous_dead_branch() {
    if false {
        assert!(1 == 2);
    }
}

#[pudding::law(name = "FALSE: short-circuit && does not execute RHS when LHS is false")]
fn false_short_circuit_mutation(flag: bool) {
    let mut x: i64 = 0;
    let _ = flag && mutate_if_true(true, &mut x);
    assert_eq!(x, 99);
}

#[pudding::law(name = "PROVED: lexical shadowing does not overwrite outer binding")]
fn proved_lexical_shadowing(x: pudding::Int<-100, 100>) {
    assert_eq!(shadow_param(x.value()), x.value());
}

#[pudding::law(name = "SAMPLED: custom PartialEq refused")]
fn sampled_custom_eq(a: pudding::Int<-10, 10>) {
    let v = CustomEq(a.value());
    assert!(v == v);
}

#[pudding::law(name = "FALSE: fold does not inherit narrowed bounds from accumulator init")]
fn false_fold_unwrapped_acc(xs: Vec<i64>) {
    let sum = xs.iter().fold(0i64, |acc, x| acc.saturating_add(*x));
    assert!(sum == 0);
}
"#,
    )
    .unwrap();

    let out = Command::new(bin())
        .arg("--no-cross-check")
        .arg("--no-cache")
        .arg("--reporter")
        .arg("json")
        .arg(dir.path())
        .output()
        .expect("run cargo-pudding on soundness regressions");

    assert!(!out.status.success(), "fixtures contain failing laws");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let report: serde_json::Value = serde_json::from_str(&stdout).expect("valid JSON");
    let laws = report["laws"].as_array().unwrap();

    let find = |name: &str| {
        laws.iter()
            .find(|l| l["name"].as_str().unwrap() == name)
            .unwrap_or_else(|| panic!("missing law {name} in {stdout}"))
    };

    let empty = find("VACUOUS: empty law body");
    assert_eq!(empty["status"], "failed");
    assert_eq!(empty["findings"][0]["kind"], "vacuous");

    let dead = find("VACUOUS: dead branch assert");
    assert_eq!(dead["status"], "failed");
    assert_eq!(dead["findings"][0]["kind"], "vacuous");

    let sc = find("FALSE: short-circuit && does not execute RHS when LHS is false");
    assert_eq!(sc["status"], "failed");
    assert_eq!(sc["findings"][0]["kind"], "counterexample");

    let shadow = find("PROVED: lexical shadowing does not overwrite outer binding");
    assert_eq!(shadow["status"], "proved", "shadow law: {shadow}");

    let custom_eq = find("SAMPLED: custom PartialEq refused");
    assert_eq!(custom_eq["status"], "sampled", "custom_eq law: {custom_eq}");

    let fold_acc = find("FALSE: fold does not inherit narrowed bounds from accumulator init");
    assert_eq!(fold_acc["status"], "failed", "fold_acc law: {fold_acc}");
}
