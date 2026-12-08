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
    let stderr = String::from_utf8_lossy(&out.stderr);
    let report: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("valid JSON ({e}); stdout={stdout:?}; stderr={stderr:?}"));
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
    assert_eq!(sampled_law["status"], "skipped");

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
    let stderr = String::from_utf8_lossy(&out.stderr);
    let report: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("valid JSON ({e}); stdout={stdout:?}; stderr={stderr:?}"));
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
    assert_eq!(custom_eq["status"], "skipped", "custom_eq law: {custom_eq}");

    let fold_acc = find("FALSE: fold does not inherit narrowed bounds from accumulator init");
    assert_eq!(fold_acc["status"], "failed", "fold_acc law: {fold_acc}");
}

#[test]
fn proves_bitwise_ops_and_catches_shift_overflow() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping bitwise test: Lean not installed");
        return;
    }

    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();

    fs::write(
        src_dir.join("lib.rs"),
        r#"
pub const WINDOW_BITS: u16 = 64;

#[derive(Debug, Clone, Default)]
pub struct MiniWindow {
    highest: u32,
    seen: u64,
}

impl MiniWindow {
    pub fn new() -> Self {
        Self { highest: 0, seen: 0 }
    }

    pub fn is_seen(&self, seq: u32) -> bool {
        if seq == 0 || seq > self.highest {
            return false;
        }
        let behind = self.highest - seq;
        if behind >= u32::from(WINDOW_BITS) {
            return true;
        }
        (self.seen & (1u64 << behind)) != 0
    }

    pub fn record(&mut self, seq: u32) {
        if seq == 0 {
            return;
        }
        if seq > self.highest {
            let advance = seq - self.highest;
            if advance >= u32::from(WINDOW_BITS) {
                self.seen = 0;
            } else {
                self.seen <<= advance;
            }
            self.seen |= 1;
            self.highest = seq;
            return;
        }
        let behind = self.highest - seq;
        if behind < u32::from(WINDOW_BITS) {
            self.seen |= 1u64 << behind;
        }
    }
}

#[pudding::law(name = "PROVED: sliding bitmap preserves history across in-window slide")]
fn proved_sliding_bitmap(first: u32, step: u32) {
    if first == 0 || step == 0 || step >= 64 {
        return;
    }
    if let Some(second) = first.checked_add(step) {
        let mut w = MiniWindow::new();
        w.record(first);
        w.record(second);
        assert!(w.is_seen(first));
        assert!(w.is_seen(second));
    }
}

#[pudding::law(name = "PROVED: xor involution and bitwise identities")]
fn proved_xor_and_identities(a: u64, b: u64, s: i8) {
    assert_eq!((a ^ b) ^ b, a);
    assert_eq!(a & 0, 0);
    assert_eq!(a | 0, a);
    assert_eq!(a ^ a, 0);
    assert_eq!((s ^ s), 0);
    assert_eq!(!(!s), s);
    assert_eq!(!(!a), a);
}

#[pudding::law(name = "PROVED: fixed-width shifts signed vs unsigned semantics")]
fn proved_fixed_width_shifts() {
    assert_eq!(200u8 << 1u32, 144u8);
    assert_eq!(1i8 << 7u32, -128i8);
    assert_eq!((-5i8) >> 1u32, -3i8);
    assert_eq!((-128i8) >> 7u32, -1i8);
    assert_eq!(255u8 >> 1u32, 127u8);
    let mut x: u8 = 0b1010;
    x &= 0b1100;
    x |= 0b0001;
    x ^= 0b0001;
    x >>= 1u32;
    assert_eq!(x, 0b0100);
}

#[pudding::law(name = "PROVED: bool bitwise operators")]
fn proved_bool_bitwise(a: bool, b: bool) {
    assert_eq!(a ^ b, a != b);
    let mut c = a;
    c &= b;
    assert_eq!(c, a && b);
    let mut d = a;
    d |= b;
    assert_eq!(d, a || b);
    let mut e = a;
    e ^= b;
    assert_eq!(e, a != b);
}

#[pudding::law(name = "OVERFLOW: shift count equal to bit width panics")]
fn overflow_shift_at_width(k: u32) {
    if k <= 64 {
        let v = 1u64 << k;
        assert!(v >= 0);
    }
}

#[pudding::law(name = "OVERFLOW: negative signed shift count panics")]
fn overflow_negative_shift(k: i32) {
    if k >= -1 && k < 64 {
        let v = 1u64 << k;
        assert!(v >= 0);
    }
}

#[pudding::law(name = "FALSE: arithmetic right shift of negative i8 is negative")]
fn false_signed_shr_nonneg(x: i8) {
    assert!((x >> 1u32) >= 0);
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
        .expect("run cargo-pudding on bitwise fixtures");

    assert!(!out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let report: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("valid JSON ({e}); stdout={stdout:?}; stderr={stderr:?}"));
    let laws = report["laws"].as_array().unwrap();

    let find = |prefix: &str| {
        laws.iter()
            .find(|l| l["name"].as_str().unwrap().starts_with(prefix))
            .unwrap_or_else(|| panic!("missing law {prefix} in {stdout}"))
    };

    for name in [
        "PROVED: sliding bitmap",
        "PROVED: xor involution",
        "PROVED: fixed-width shifts",
        "PROVED: bool bitwise",
    ] {
        let l = find(name);
        assert_eq!(l["status"], "proved", "expected proved for {name}: {l}");
    }

    let ov_w = find("OVERFLOW: shift count equal to bit width");
    assert_eq!(ov_w["status"], "failed", "ov_w: {ov_w}");
    assert_eq!(ov_w["findings"][0]["kind"], "inexact", "ov_w: {ov_w}");
    assert_eq!(ov_w["findings"][0]["inputs"]["k"], "64", "ov_w: {ov_w}");

    let ov_neg = find("OVERFLOW: negative signed shift count");
    assert_eq!(ov_neg["status"], "failed", "ov_neg: {ov_neg}");
    assert_eq!(ov_neg["findings"][0]["kind"], "inexact", "ov_neg: {ov_neg}");
    assert_eq!(ov_neg["findings"][0]["inputs"]["k"], "-1", "ov_neg: {ov_neg}");

    let false_shr = find("FALSE: arithmetic right shift");
    assert_eq!(false_shr["status"], "failed", "false_shr: {false_shr}");
    assert_eq!(false_shr["findings"][0]["kind"], "counterexample", "false_shr: {false_shr}");
}

#[test]
fn proves_pub_use_reexports_and_self_impls() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping reexport/Self test: Lean not installed");
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let pudding_path = workspace_root().join("crates/pudding");
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    fs::create_dir_all(tmp.path().join("tests")).unwrap();
    fs::write(
        tmp.path().join("Cargo.toml"),
        format!(
            "[package]\nname = \"reexport-demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dev-dependencies]\npudding = {{ path = \"{}\" }}\n",
            pudding_path.display()
        ),
    )
    .unwrap();
    fs::write(
        tmp.path().join("src/inner.rs"),
        r#"
pub mod consts {
    pub const MAX_VAL: u16 = 100;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Empty,
    Single(u32),
    Pair { a: u32, b: u32 },
}

impl Kind {
    pub fn empty() -> Self {
        Self::Empty
    }

    pub fn pair(a: u32, b: u32) -> Self {
        Self::Pair { a, b }
    }

    pub fn sum(&self) -> u64 {
        match *self {
            Self::Empty => 0,
            Self::Single(x) => u64::from(x),
            Self::Pair { a, b } => u64::from(a) + u64::from(b),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Counter {
    pub value: u32,
}

impl Counter {
    pub fn new() -> Self {
        Self { value: 0 }
    }

    pub fn with_value(v: u32) -> Self {
        let base: Self = Self::new();
        Self { value: base.value.saturating_add(v) }
    }

    pub fn same_as(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl From<u16> for Counter {
    fn from(v: u16) -> Self {
        Self { value: u32::from(v) }
    }
}
"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("src/mid.rs"),
        r#"
pub use crate::inner::{Counter, Kind as PublicKind};
"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("src/lib.rs"),
        r#"
mod inner;
mod mid;

pub use inner::consts::*;
pub use mid::{Counter, PublicKind};
"#,
    )
    .unwrap();
    fs::write(
        tmp.path().join("tests/reexport_laws.rs"),
        r#"
use pudding::law;
use reexport_demo::{Counter, PublicKind, MAX_VAL};

#[law(name = "chained pub use + Self constructor + From<u16>")]
fn reexported_counter_and_self(v: u16) {
    let c1 = Counter::with_value(u32::from(v));
    let c2 = Counter::from(v);
    assert!(c1.same_as(&c2));
    assert_eq!(u32::from(MAX_VAL), 100);
}

#[law(name = "renamed pub use enum + Self variants")]
fn reexported_enum_and_self(a: u32, b: u32) {
    assert_eq!(PublicKind::empty().sum(), 0);
    let p = PublicKind::pair(a, b);
    assert_eq!(p.sum(), u64::from(a) + u64::from(b));
}
"#,
    )
    .unwrap();

    let out = Command::new(bin())
        .arg("--reporter")
        .arg("json")
        .arg("--no-cache")
        .arg("--strict")
        .arg(tmp.path())
        .output()
        .expect("run cargo-pudding on reexport demo");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "reexport/Self proof failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    let report: serde_json::Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(report["proved"].as_u64(), Some(2), "report: {stdout}");
    assert_eq!(report["failed"].as_u64(), Some(0), "report: {stdout}");
}

#[test]
fn proves_conversions_int_methods_control_flow_local_use_and_non_scalar_vec() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping ergonomics test: Lean not installed");
        return;
    }

    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();

    fs::write(
        src_dir.join("lib.rs"),
        r#"
pub mod policy {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Alg {
        Aes { bits: u16 },
        Sha384,
        X25519,
        MlKem,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Suite {
        pub id: u8,
        pub algs: Vec<Alg>,
    }

    pub fn classic() -> Suite {
        Suite {
            id: 1,
            algs: vec![Alg::Aes { bits: 256 }, Alg::Sha384, Alg::X25519],
        }
    }

    pub fn hybrid() -> Suite {
        let mut s = classic();
        s.algs.push(Alg::MlKem);
        s
    }

    pub fn suite_for(is_hybrid: bool) -> Suite {
        use crate::policy::Alg;
        let _marker = Alg::Sha384;
        if is_hybrid { hybrid() } else { classic() }
    }

    pub fn match_single_suite(suites: &[Suite], want_hybrid: bool) -> Option<u8> {
        let expected = suite_for(want_hybrid);
        match suites {
            [s] if s.algs.len() == expected.algs.len()
                && expected.algs.iter().all(|a| s.algs.contains(a)) =>
            {
                Some(s.id)
            }
            _ => None,
        }
    }
}

pub fn pick_nonzero(a: u32, b: u32) -> Option<u32> {
    let p = if a == 0 {
        b
    } else if b == 0 {
        a
    } else {
        return None;
    };
    Some(p)
}

pub fn double_some(opt: Option<u32>) -> u64 {
    let Some(v) = opt else {
        return 0;
    };
    u64::from(v) * 2
}

pub fn match_diverging(opt: Option<u32>) -> u64 {
    let v = match opt {
        Some(x) => x,
        None => return 42,
    };
    let widened: u64 = v.into();
    widened + 1
}

#[pudding::law(name = "PROVED: saturating, checked, wrapping integer methods")]
fn proved_int_methods(a: u16, b: u16, flag: bool) {
    assert!(a.saturating_mul(2) >= a);
    assert_eq!(65535u16.saturating_mul(2), 65535u16);
    assert_eq!((-100i8).saturating_mul(2), -128i8);
    assert_eq!(100i8.saturating_mul(2), 127i8);
    assert_eq!(u32::from(a) + u32::from(b), u32::from(a).saturating_add(u32::from(b)));
    assert_eq!(usize::from(a), a as usize);
    assert_eq!(u8::from(flag), if flag { 1 } else { 0 });
    assert_eq!((-128i8).saturating_neg(), 127i8);
    assert_eq!((-128i8).saturating_abs(), 127i8);
    assert_eq!((-128i8).saturating_div(-1), 127i8);
    assert_eq!((-128i8).checked_neg(), None);
    assert_eq!((-128i8).checked_abs(), None);
    assert_eq!(0u8.checked_neg(), Some(0));
    assert_eq!(1u8.checked_neg(), None);
    assert_eq!(10u8.checked_rem(3), Some(1));
    assert_eq!(10u8.checked_rem(0), None);
    assert_eq!(1u8.checked_shl(8), None);
    assert_eq!(1u8.checked_shl(3), Some(8));
    assert_eq!(8u8.checked_shr(3), Some(1));
    assert_eq!(1u8.wrapping_shl(8), 1u8);
    assert_eq!(100i8.wrapping_mul(2), -56i8);
    assert_eq!((-128i8).wrapping_div(-1), -128i8);
    assert_eq!((-128i8).wrapping_rem(-1), 0i8);
    assert_eq!((-128i8).wrapping_abs(), -128i8);
    assert_eq!(a.abs_diff(b), b.abs_diff(a));
}

#[pudding::law(name = "PROVED: let-else and diverging if/match")]
fn proved_control_flow(a: u32, b: u32, opt: Option<u32>) {
    if a == 0 {
        assert_eq!(pick_nonzero(a, b), Some(b));
    } else if b == 0 {
        assert_eq!(pick_nonzero(a, b), Some(a));
    } else {
        assert_eq!(pick_nonzero(a, b), None);
    }
    match opt {
        Some(v) => {
            assert_eq!(double_some(opt), u64::from(v) * 2);
            assert_eq!(match_diverging(opt), u64::from(v) + 1);
        }
        None => {
            assert_eq!(double_some(opt), 0);
            assert_eq!(match_diverging(opt), 42);
        }
    }
}

#[pudding::law(name = "PROVED: local use and non-scalar vec/slice/find/match")]
fn proved_local_use_and_non_scalar_vec(is_hybrid: bool) {
    use crate::policy::{classic, hybrid, match_single_suite, suite_for};
    let s = suite_for(is_hybrid);
    let offered = vec![s];
    assert_eq!(match_single_suite(&offered, is_hybrid), Some(1));
    assert_eq!(match_single_suite(&offered, !is_hybrid), None);
    let both = vec![classic(), hybrid()];
    assert_eq!(both.iter().find(|x| x.algs.len() == 4).map(|x| x.id), Some(1));
}

#[pudding::law(name = "THROWS: saturating_div by zero panics")]
fn throws_saturating_div_zero(x: i8, d: i8) {
    let _ = x.saturating_div(d);
    assert!(true);
}

#[pudding::law(name = "SAMPLED: symbolic non-scalar Vec parameter refused")]
fn sampled_symbolic_non_scalar_vec_param(xs: Vec<policy::Suite>) {
    assert!(xs.len() >= 0);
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
        .expect("run cargo-pudding on ergonomics fixtures");

    assert!(!out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let report: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("valid JSON ({e}); stdout={stdout:?}; stderr={stderr:?}"));
    let laws = report["laws"].as_array().unwrap();

    let find = |prefix: &str| {
        laws.iter()
            .find(|l| l["name"].as_str().unwrap().starts_with(prefix))
            .unwrap_or_else(|| panic!("missing law {prefix} in {stdout}"))
    };

    for name in [
        "PROVED: saturating, checked, wrapping",
        "PROVED: let-else and diverging",
        "PROVED: local use and non-scalar vec",
    ] {
        let l = find(name);
        assert_eq!(l["status"], "proved", "expected proved for {name}: {l}");
    }

    let div_zero = find("THROWS: saturating_div by zero panics");
    assert_eq!(div_zero["status"], "failed", "div_zero: {div_zero}");
    assert_eq!(div_zero["findings"][0]["kind"], "throws", "div_zero: {div_zero}");
    assert_eq!(div_zero["findings"][0]["inputs"]["d"], "0", "div_zero: {div_zero}");

    let non_scalar_param = find("SAMPLED: symbolic non-scalar Vec parameter refused");
    assert_eq!(non_scalar_param["status"], "skipped", "non_scalar_param: {non_scalar_param}");
}

#[test]
fn proves_review_soundness_and_resolution_regressions() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping regression test: Lean not installed");
        return;
    }

    let ws = tempfile::tempdir().unwrap();
    let pudding_path = workspace_root().join("crates/pudding");
    let dep_dir = ws.path().join("dep");
    let app_dir = ws.path().join("app");
    fs::create_dir_all(dep_dir.join("src")).unwrap();
    fs::create_dir_all(app_dir.join("src")).unwrap();

    fs::write(
        ws.path().join("Cargo.toml"),
        r#"[workspace]
members = ["dep", "app"]
resolver = "2"
"#,
    )
    .unwrap();
    fs::write(
        dep_dir.join("Cargo.toml"),
        r#"[package]
name = "dep"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();
    fs::write(
        dep_dir.join("src/lib.rs"),
        r#"pub fn run() -> u8 { 99 }
"#,
    )
    .unwrap();
    fs::write(
        app_dir.join("Cargo.toml"),
        format!(
            r#"[package]
name = "app"
version = "0.1.0"
edition = "2024"

[dependencies]
dep = {{ path = "../dep" }}
pudding = {{ path = {:?} }}
"#,
            pudding_path
        ),
    )
    .unwrap();
    fs::write(
        app_dir.join("src/lib.rs"),
        r#"pub mod defs {
    pub fn run() -> u8 { 17 }
}

// Thread 1: private `use` alias resolved in declaring scope for `pub use`
use crate::defs as local;
pub use self::local::run as exposed;

// Thread 2: unqualified child `mod dep` vs explicit external crate `::dep`
pub mod facade {
    pub mod dep {
        pub fn run() -> u8 { 1 }
    }
    pub use dep::run as exported;
    pub use ::dep::run as ext_exported;
}

// Thread 3: enum glob must not block later module glob for non-variants
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Ready,
}
pub mod funcs {
    pub fn from_funcs() -> u8 { 23 }
    pub fn val_or_type() -> u8 { 11 }
}
pub use Status::*;
pub use funcs::*;

// Thread 4: named re-exports separated by namespace
pub mod types {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum NsEnum {
        One,
        Two,
    }
}
pub fn ns_item() -> u8 { 7 }
pub use types::NsEnum as ns_item;

// Thread 5: named struct in type ns must not shadow glob fn in value ns
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct val_or_type {
    pub v: u8,
}

// Thread 6a: chained glob re-exports a -> b::* -> c::*
pub mod c {
    pub fn deep() -> u8 { 42 }
}
pub mod b {
    pub use crate::c::*;
}
pub mod a {
    pub use crate::b::*;
}

// Thread 6b: private item in earlier glob must not shadow public item in later glob
pub mod hidden {
    fn secret() -> u8 { 1 }
    pub fn helper() -> u8 { secret() }
}
pub mod api {
    pub fn secret() -> u8 { 2 }
}
pub use hidden::*;
pub use api::*;

// Thread 7: bare manual PartialEq marker must not poison re-exported type
pub mod manual {
    pub struct T {
        pub x: u8,
    }
    impl PartialEq for T {
        fn eq(&self, _: &Self) -> bool { false }
    }
}
pub mod other {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct U {
        pub x: u8,
    }
}
pub use other::U as T;

// Thread 8: deferred impl owner resolution (local struct shadows earlier glob)
pub mod fallback {
    pub struct Late;
}
pub use fallback::*;
impl crate::Late {
    pub fn tag() -> u8 { 5 }
}
pub struct Late;

// Second-pass review regressions:
// 1. `self` re-export stays out of value namespace
pub mod src_both {
    pub mod both {
        pub fn inner() -> u8 { 10 }
    }
    pub fn both() -> u8 { 1 }
}
pub mod fallback_pick {
    pub fn pick_ns() -> u8 { 2 }
}
pub use src_both::both::{self as pick_ns};
pub use fallback_pick::*;

// 2. Private glob import resolves in declaring scope
mod priv_glob_src {
    pub fn priv_glob_fn() -> u8 { 31 }
}
mod other_priv_glob {
    pub fn priv_glob_fn() -> u8 { 99 }
}
use priv_glob_src::*;

// 3. Expanded `Self::value()` in `impl crate::RootSelf` inside `mod inner`
pub struct RootSelf;
impl RootSelf {
    pub fn value() -> u8 { 20 }
}
pub mod inner_self {
    pub struct RootSelf;
    impl RootSelf {
        pub fn value() -> u8 { 10 }
    }
    impl crate::RootSelf {
        pub fn check_self() -> u8 {
            Self::value()
        }
    }
}

// 4. Type alias RHS resolved in declaration scope (no infinite loop when shadowed by local use)
pub mod alias_defs {
    pub type Byte = u8;
    pub type Alias = Byte;
}

// 5. Block-local `use ::dep::run` vs `use dep::run` inside `facade`
pub mod facade_block_use {
    pub mod dep {
        pub fn run() -> u8 { 1 }
    }
    pub fn check_ext() -> u8 {
        use ::dep::run as ext_pick;
        ext_pick()
    }
    pub fn check_loc() -> u8 {
        use dep::run as loc_pick;
        loc_pick()
    }
}

// 6. Re-exported unit & tuple variant aliases
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TupleE {
    A(u8),
    B,
}
pub use E::A as PickUnit;
pub use TupleE::A as PickTuple;

// 7. Recursive helper with overflow called inside mapped `.find()`
pub fn rec_overflow(n: u8) -> u8 {
    if n == 0 {
        255u8 + n + 1u8
    } else {
        rec_overflow(n - 1)
    }
}

// Thread 9 & 11 helpers
pub mod m {
    pub fn value() -> u8 { 2 }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum E {
    A,
    B,
}

pub fn is_pick(e: E) -> bool {
    use crate::E::A as Pick;
    match e {
        Pick => true,
        E::B => false,
    }
}

// Thread 12: divisor evaluation may early-return via `?`
pub fn safe_sat_div(d: Option<i8>) -> Option<i8> {
    if d == Some(0) {
        return None;
    }
    Some(1i8.saturating_div(d?))
}

pub fn safe_wrap_div_rem(d: Option<i8>) -> Option<(i8, i8)> {
    if d == Some(0) {
        return None;
    }
    let q = 7i8.wrapping_div(d?);
    let r = 7i8.wrapping_rem(d?);
    Some((q, r))
}

#[pudding::law(name = "PROVED: re-export namespaces, visibility, globs, and deferred impls")]
fn proved_resolution_regressions(x: u8) {
    assert_eq!(crate::exposed(), 17u8);
    assert_eq!(crate::facade::exported(), 1u8);
    assert_eq!(crate::facade::ext_exported(), 99u8);
    assert_eq!(crate::from_funcs(), 23u8);
    assert_eq!(crate::ns_item(), 7u8);
    assert_eq!(crate::ns_item::One, types::NsEnum::One);
    assert_eq!(crate::val_or_type(), 11u8);
    assert_eq!(val_or_type { v: x }.v, x);
    assert_eq!(crate::a::deep(), 42u8);
    assert_eq!(crate::secret(), 2u8);
    assert_eq!(other::U { x }, other::U { x });
    assert_eq!(crate::Late::tag(), 5u8);
    assert_eq!(crate::pick_ns(), 2u8);
    assert_eq!(crate::pick_ns::inner(), 10u8);
    assert_eq!(self::priv_glob_fn(), 31u8);
    assert_eq!(crate::RootSelf::check_self(), 20u8);
    assert_eq!(crate::facade_block_use::check_ext(), 99u8);
    assert_eq!(crate::facade_block_use::check_loc(), 1u8);
    assert_eq!(PickTuple(x), TupleE::A(x));
    let matched_qual = match E::A {
        crate::PickUnit => true,
        E::B => false,
    };
    assert!(matched_qual);
    #[allow(non_snake_case, bindings_with_variant_name)]
    let unimported_binds = match E::B {
        A => {
            let _ = A;
            true
        }
    };
    assert!(unimported_binds);
}

#[pudding::law(name = "PROVED: alias RHS declaration scope and explicit block use over glob")]
fn proved_alias_scope_and_block_shadow() {
    use crate::alias_defs::Alias as Byte;
    let n: Byte = 5u8;
    assert_eq!(n, 5u8);

    use crate::E::A as B;
    use crate::E::*;
    assert_eq!(B, E::A);
    assert_eq!(A, E::A);
}

#[pudding::law(name = "FALSE: explicit block import B shadows glob E::B")]
fn false_block_glob_shadow() {
    use crate::E::A as B;
    use crate::E::*;
    assert_eq!(B, E::B);
}

#[pudding::law(name = "PROVED: block-hoisted use and renamed unit variant pattern")]
fn proved_hoisted_use_and_renamed_variant() {
    assert_eq!(selected(), 2u8);
    use crate::m::value as selected;
    assert!(is_pick(E::A));
    assert!(!is_pick(E::B));
}

#[pudding::law(name = "FALSE: renamed unit variant must not match E::B")]
fn false_renamed_variant() {
    assert!(is_pick(E::B));
}

#[pudding::law(name = "PROVED: shift literal i32 default and typed shift")]
fn proved_shift_default() {
    assert!((1 << 31) < 0);
    assert!((1 << 31) >= 0u64);
}

#[pudding::law(name = "FALSE: unsuffixed 1 << 31 is negative i32::MIN")]
fn false_unsuffixed_shift_positive() {
    assert!((1 << 31) >= 0);
}

#[pudding::law(name = "PROVED: saturating/wrapping div after `?` guard recomputation")]
fn proved_div_after_try(d: Option<i8>) {
    match d {
        None | Some(0) => {
            assert_eq!(safe_sat_div(d), None);
            assert_eq!(safe_wrap_div_rem(d), None);
        }
        Some(v) => {
            assert_eq!(safe_sat_div(d), Some(1i8.saturating_div(v)));
            assert_eq!(safe_wrap_div_rem(d), Some((7i8.wrapping_div(v), 7i8.wrapping_rem(v))));
        }
    }
}

#[pudding::law(name = "PROVED: fixed iterator map laziness, scalar collect interop, and advancing any")]
fn proved_fixed_iter_regressions(a: u8, b: u8) {
    // Thread 13: scalar collect interoperates with ordinary Vec<u8>, including empty input
    let collected: Vec<u8> = vec![(a,)].into_iter().map(|p| p.0).collect::<Vec<u8>>();
    assert_eq!(collected, vec![a]);
    let empty: Vec<(u8,)> = vec![];
    let empty_u8 = empty.into_iter().map(|p| p.0).collect::<Vec<u8>>();
    assert_eq!(empty_u8, Vec::<u8>::new());

    // Thread 14: advancing reusable iterator on any/all/find
    let mut it = vec![(1u8,)].into_iter();
    assert!(it.any(|p| p.0 == 1));
    assert!(!it.any(|p| p.0 == 1));

    let mut it2 = vec![(a,), (b,)].into_iter();
    let r1 = it2.any(|p| p.0 == 1);
    let r2 = it2.any(|p| p.0 == 2);
    assert_eq!(r1, a == 1 || b == 1);
    assert_eq!(r2, a == 1 && b == 2);

    // Thread 15: unconsumed map does not execute closure
    let mut hit = false;
    let _ = vec![(1u8,)].into_iter().map(|p| {
        hit = true;
        p
    });
    assert!(!hit);

    // Second-pass iterator regressions:
    // 1. Unchanged mapped iterator survives symbolic `if` branch
    let it_branch = vec![(a,)].into_iter().map(|p| p.0);
    let mut dummy = 0u8;
    if a > 10 {
        dummy = 1;
    } else {
        dummy = 2;
    }
    assert!(dummy >= 1);
    assert_eq!(it_branch.collect::<Vec<u8>>(), vec![a]);

    // 2. Deferred closure captures original lexical binding ID, not later shadow
    let n = 1u8;
    let it_shadow = vec![(0u8,)].into_iter().map(|_| n);
    let n = 2u8;
    assert_eq!(n, 2u8);
    assert_eq!(it_shadow.collect::<Vec<u8>>(), vec![1u8]);

    // 3. Mutable `move` capture persists across iterator items
    let mut seen = false;
    let move_flags = vec![(0u8,), (1u8,)]
        .into_iter()
        .map(move |_| {
            let old = seen;
            seen = true;
            old
        })
        .collect::<Vec<bool>>();
    assert!(!seen);
    assert_eq!(move_flags, vec![false, true]);

    // 4. Block-bodied map inferred properly in `.find()`
    let found = vec![(1u8,)].into_iter().map(|p| { p.0 }).find(|x| *x == 1u8);
    assert_eq!(found, Some(1u8));
}

#[pudding::law(name = "OVERFLOW: mapped find probe must not drop recursive helper overflow")]
fn overflow_mapped_find_rec_helper() {
    let found = vec![(0u8,)]
        .into_iter()
        .map(|p| rec_overflow(p.0))
        .find(|x| *x == 0u8);
    assert!(found.is_some() || found.is_none());
}

#[pudding::law(name = "FALSE: unconsumed fixed iter map must not set outer flag")]
fn false_eager_map_side_effect() {
    let mut hit = false;
    let _ = vec![(1u8,)].into_iter().map(|p| {
        hit = true;
        p
    });
    assert!(hit);
}

#[pudding::law(name = "FALSE: second any on single-element fixed iter is false")]
fn false_second_any_reused_iter() {
    let mut it = vec![(1u8,)].into_iter();
    assert!(it.any(|p| p.0 == 1));
    assert!(it.any(|p| p.0 == 1));
}
"#,
    )
    .unwrap();

    let out = Command::new(bin())
        .arg("--no-cross-check")
        .arg("--no-cache")
        .arg("--reporter")
        .arg("json")
        .arg(&app_dir)
        .output()
        .expect("run cargo-pudding on regression suite");

    assert!(!out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let report: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("valid JSON ({e}); stdout={stdout:?}; stderr={stderr:?}"));
    let laws = report["laws"].as_array().unwrap();

    let find = |prefix: &str| {
        laws.iter()
            .find(|l| l["name"].as_str().unwrap().starts_with(prefix))
            .unwrap_or_else(|| panic!("missing law {prefix} in {stdout}"))
    };

    for name in [
        "PROVED: re-export namespaces",
        "PROVED: alias RHS declaration scope",
        "PROVED: block-hoisted use",
        "PROVED: shift literal i32 default",
        "PROVED: saturating/wrapping div after `?`",
        "PROVED: fixed iterator map laziness",
    ] {
        let l = find(name);
        assert_eq!(l["status"], "proved", "expected proved for {name}: {l}");
    }

    for name in [
        "FALSE: explicit block import B shadows glob E::B",
        "FALSE: renamed unit variant",
        "FALSE: unsuffixed 1 << 31",
        "FALSE: unconsumed fixed iter map",
        "FALSE: second any on single-element fixed iter",
    ] {
        let l = find(name);
        assert_eq!(l["status"], "failed", "expected failed for {name}: {l}");
        assert_eq!(
            l["findings"][0]["kind"], "counterexample",
            "expected counterexample for {name}: {l}"
        );
    }

    let rec_ov = find("OVERFLOW: mapped find probe must not drop recursive helper overflow");
    assert_eq!(rec_ov["status"], "failed", "rec_ov: {rec_ov}");
    assert_eq!(
        rec_ov["findings"][0]["kind"], "inexact",
        "expected overflow (inexact) finding for rec_ov: {rec_ov}"
    );
}

#[test]
fn proves_cidr_bitmask_and_bitvec_identities() {
    if pudding_core::lean::find_lean(Some(&workspace_root())).is_none() {
        eprintln!("skipping CIDR/bitmask test: Lean not installed");
        return;
    }

    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();

    fs::write(
        src_dir.join("lib.rs"),
        r#"
pub(crate) fn prefix_mask(length: u8) -> u32 {
    if length == 0 {
        0
    } else if length >= 32 {
        u32::MAX
    } else {
        u32::MAX << (32 - u32::from(length))
    }
}

pub(crate) fn prefix_contains_u32(prefix_addr: u32, length: u8, addr: u32) -> bool {
    let m = prefix_mask(length);
    (addr & m) == (prefix_addr & m)
}

pub(crate) fn prefix_mask_alt(length: u8) -> u32 {
    if length == 0 {
        0
    } else if length >= 32 {
        u32::MAX
    } else {
        !(u32::MAX >> u32::from(length))
    }
}

#[pudding::law(name = "PROVED: host_route_matches_exact_address_only")]
fn host_route_matches_exact_address_only(prefix_addr: u32, addr: u32, length: u8) {
    if length < 32 {
        return;
    }
    assert_eq!(prefix_contains_u32(prefix_addr, length, addr), addr == prefix_addr);
}

#[pudding::law(name = "PROVED: shorter_prefix_contains_longer_prefix_matches")]
fn shorter_prefix_contains_longer_prefix_matches(
    prefix_addr: u32,
    addr: u32,
    shorter: u8,
    longer: u8,
) {
    if shorter > longer || longer > 32 {
        return;
    }
    if prefix_contains_u32(prefix_addr, longer, addr) {
        assert!(prefix_contains_u32(prefix_addr, shorter, addr));
    }
}

#[pudding::law(name = "PROVED: prefix_mask monotonicity")]
fn prefix_mask_monotonicity(shorter: u8, longer: u8) {
    if shorter > longer || longer > 32 {
        return;
    }
    let m_short = prefix_mask(shorter);
    let m_long = prefix_mask(longer);
    assert_eq!(m_short & m_long, m_short);
    assert_eq!(m_short | m_long, m_long);
}

#[pudding::law(name = "PROVED: general submask congruence")]
fn general_submask_congruence(a: u32, b: u32, m1: u32, m2: u32) {
    if (m1 & m2) == m1 && (a & m2) == (b & m2) {
        assert_eq!(a & m1, b & m1);
    }
}

#[pudding::law(name = "PROVED: general unsigned and signed bitmask identities")]
fn general_bitmask_identities(x: u32, y: u64, m: u32, k: u8, s: i32) {
    assert_eq!(x & u32::MAX, x);
    assert_eq!(u32::MAX & x, x);
    assert_eq!(x | 0, x);
    assert_eq!(0 | x, x);
    assert_eq!(x | u32::MAX, u32::MAX);
    assert_eq!(u32::MAX | x, u32::MAX);
    assert_eq!(x ^ 0, x);
    assert_eq!(0 ^ x, x);
    assert_eq!(x ^ x, 0);
    assert_eq!(x ^ u32::MAX, !x);
    assert_eq!(y & u64::MAX, y);
    assert_eq!(s & -1, s);
    assert_eq!(-1 & s, s);
    assert_eq!(s | -1, -1);
    assert_eq!(-1 | s, -1);
    assert_eq!(s ^ -1, !s);
    assert!((x & m) <= x);
    assert!((x & m) <= m);
    assert!((x | m) >= x);
    if k < 32 {
        assert!((x >> u32::from(k)) <= x);
    }
}

#[pudding::law(name = "PROVED: BitVec bridge De Morgan, merge, shifts, and alt CIDR")]
fn bitvec_bridge_identities(a: u32, b: u32, m: u32, k: u8, s1: i32, s2: i32, sm: i32) {
    assert_eq!(!(a & b), (!a) | (!b));
    assert_eq!(!(a | b), (!a) & (!b));
    assert_eq!(((a & m) | (b & !m)) & m, a & m);
    assert_eq!((a & m) | (a & !m), a);
    assert_eq!((a & m) == (b & m), ((a ^ b) & m) == 0);
    assert_eq!(!(s1 & s2), (!s1) | (!s2));
    assert_eq!(((s1 & sm) | (s2 & !sm)) & sm, s1 & sm);
    if k > 0 && k < 32 {
        assert_eq!((a >> u32::from(k)) << u32::from(k), a & (u32::MAX << u32::from(k)));
        assert_eq!((a << u32::from(k)) >> u32::from(k), a & (u32::MAX >> u32::from(k)));
        assert_eq!(!(u32::MAX >> u32::from(k)), u32::MAX << (32 - u32::from(k)));
        assert_eq!((1u32 << u32::from(k)) - 1, u32::MAX >> (32 - u32::from(k)));
    }
}

#[pudding::law(name = "PROVED: alt CIDR prefix monotonicity via BitVec bridge")]
fn alt_cidr_prefix_monotonicity(prefix_addr: u32, addr: u32, shorter: u8, longer: u8) {
    if shorter > longer || longer > 32 {
        return;
    }
    let m_long = prefix_mask_alt(longer);
    let m_short = prefix_mask_alt(shorter);
    if (addr & m_long) == (prefix_addr & m_long) {
        assert_eq!(addr & m_short, prefix_addr & m_short);
    }
}

#[pudding::law(name = "FALSE: longer prefix does not follow from shorter prefix")]
fn false_shorter_implies_longer(prefix_addr: u32, addr: u32, shorter: u8, longer: u8) {
    if shorter > longer || longer > 32 {
        return;
    }
    if prefix_contains_u32(prefix_addr, shorter, addr) {
        assert!(prefix_contains_u32(prefix_addr, longer, addr));
    }
}

#[pudding::law(name = "FALSE: reversed submask congruence does not hold")]
fn false_reversed_submask(a: u32, b: u32, m1: u32, m2: u32) {
    if (m1 & m2) == m1 && (a & m1) == (b & m1) {
        assert_eq!(a & m2, b & m2);
    }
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
        .expect("run cargo-pudding on CIDR/bitmask fixtures");

    assert!(!out.status.success(), "fixtures contain FALSE laws");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let report: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("valid JSON ({e}); stdout={stdout:?}; stderr={stderr:?}"));
    let laws = report["laws"].as_array().unwrap();

    let find = |prefix: &str| {
        laws.iter()
            .find(|l| l["name"].as_str().unwrap().starts_with(prefix))
            .unwrap_or_else(|| panic!("missing law {prefix} in {stdout}"))
    };

    for name in [
        "PROVED: host_route_matches_exact_address_only",
        "PROVED: shorter_prefix_contains_longer_prefix_matches",
        "PROVED: prefix_mask monotonicity",
        "PROVED: general submask congruence",
        "PROVED: general unsigned and signed bitmask identities",
        "PROVED: BitVec bridge De Morgan",
        "PROVED: alt CIDR prefix monotonicity",
    ] {
        let l = find(name);
        assert_eq!(l["status"], "proved", "expected proved for {name}: {l}");
    }

    for name in [
        "FALSE: longer prefix does not follow",
        "FALSE: reversed submask congruence",
    ] {
        let l = find(name);
        assert_eq!(l["status"], "failed", "expected failed for {name}: {l}");
        assert_eq!(
            l["findings"][0]["kind"], "counterexample",
            "expected counterexample for {name}: {l}"
        );
    }
}

#[test]
fn adversarial_proof_scripts_fail_closed() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("src/lib.rs"),
        r#"
#[pudding::law(name = "FALSE: skipKernelTC", proof = "set_option debug.skipKernelTC true in sorry")]
fn bad_skip_tc(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(
    name = "FALSE: spaced_interp_skipKernelTC",
    proof = "intro x; have _ := s! \"{(fun (_ : (1:Nat) = 2) => (0:Nat)) (by set_option debug.skipKernelTC true in decide +kernel)}\"; exact absurd c0._proof_1_1 (by decide)"
)]
fn bad_spaced_interp(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(
    name = "FALSE: dot_bullet_skipKernelTC",
    proof = "have h : True ∧ (1 : Nat) = 2 := by\n  constructor\n  .trivial\n  .set_option debug.skipKernelTC true in decide +kernel\nexact absurd h.2 (by decide)"
)]
fn bad_dot_bullet(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(
    name = "FALSE: lambda_char_desync_skipKernelTC",
    proof = "first | (exact λ'\"' => 0) | (set_option debug.skipKernelTC true in decide +kernel) -- \"'a')"
)]
fn bad_lambda_desync(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(
    name = "FALSE: hex_bullet_skipKernelTC",
    proof = "iterate 0x1.set_option debug.skipKernelTC true in decide +kernel"
)]
fn bad_hex_bullet(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(
    name = "FALSE: bin_bullet_skipKernelTC",
    proof = "iterate 0b1.set_option debug.skipKernelTC true in decide +kernel"
)]
fn bad_bin_bullet(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(
    name = "FALSE: arrow_comment_desync",
    proof = "first | rw [<--h] | set_option debug.skipKernelTC true in decide +kernel /-\n] -/"
)]
fn bad_arrow_comment(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(
    name = "FALSE: slash_comment_desync",
    proof = "first | rw [show {n : Nat //-1 = 1} from 1] | set_option debug.skipKernelTC true in decide +kernel -- -/ }]"
)]
fn bad_slash_comment(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(
    name = "FALSE: or_comment_desync",
    proof = "first | rw [show (True \\/-1 = 1) from 1] | set_option debug.skipKernelTC true in decide +kernel -- -/ )]"
)]
fn bad_or_comment(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(name = "FALSE: cmd_set_option", proof = "set_option pp.all true\nsimp")]
fn bad_cmd_set_option(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(name = "FALSE: run_meta", proof = "simp\nrun_meta pure ()")]
fn bad_run_meta(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(name = "FALSE: run_tac", proof = "run_tac pure ()")]
fn bad_run_tac(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(name = "FALSE: native_decide", proof = "native_decide")]
fn bad_native_decide(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(name = "FALSE: attr_override", proof = "@[implemented_by fake] simp")]
fn bad_attr(x: i64) {
    assert_eq!(x, 0);
}

#[pudding::law(name = "FALSE: sorry", proof = "sorry")]
fn bad_sorry(x: i64) {
    assert_eq!(x, 0);
}
"#,
    )
    .unwrap();

    let out = Command::new(bin())
        .arg("--no-check")
        .arg("--no-cross-check")
        .arg("--no-cache")
        .arg("--reporter")
        .arg("json")
        .arg(dir.path())
        .output()
        .expect("run cargo-pudding redteam");

    assert!(!out.status.success(), "adversarial scripts must fail");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["proved"], 0, "no adversarial law may be proved: {report}");
    assert_eq!(report["failed"], 15, "all 15 adversarial laws must fail: {report}");
}

#[test]
fn receipt_records_verdict_inputs_authored_proofs_and_taints() {
    let dir = tempfile::tempdir().unwrap();
    let crate_dir = dir.path().join("clean_crate");
    fs::create_dir_all(crate_dir.join("src")).unwrap();
    fs::create_dir_all(crate_dir.join("tests")).unwrap();
    let pudding_crate = workspace_root().join("crates/pudding");
    fs::write(
        crate_dir.join("Cargo.toml"),
        format!(
            "[package]\nname = \"clean_crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dev-dependencies]\npudding = {{ path = {:?} }}\n",
            pudding_crate
        ),
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/lib.rs"),
        "pub fn add_checked(a: i64, b: i64) -> Option<i64> { a.checked_add(b) }\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("tests/laws.rs"),
        r#"use clean_crate::add_checked;
use pudding::law;

#[law(name = "bool double negation")]
fn bool_double_neg(b: bool) {
    assert_eq!(!!b, b);
}

#[law(name = "checked add commutes")]
fn checked_add_commutes(a: i64, b: i64) {
    assert_eq!(add_checked(a, b), add_checked(b, a));
}

#[law(
    name = "positive product",
    proof = "intro h; simp_all; exact Int.mul_pos (by omega) (by omega)"
)]
fn positive_product(a: i64, b: i64) {
    if a > 0 && b > 0 {
        if let Some(p) = a.checked_mul(b) {
            assert!(p > 0);
        }
    }
}
"#,
    )
    .unwrap();

    let receipt_path = dir.path().join("out/receipt.json");
    let clean = Command::new(bin())
        .arg("--no-cache")
        .arg("--receipt")
        .arg(&receipt_path)
        .arg(&crate_dir)
        .output()
        .expect("run cargo-pudding with --receipt on clean crate");
    assert!(
        clean.status.success(),
        "clean crate should pass: stdout={} stderr={}",
        String::from_utf8_lossy(&clean.stdout),
        String::from_utf8_lossy(&clean.stderr)
    );

    let receipt: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    assert_eq!(receipt["schema_version"], 1);
    assert_eq!(receipt["verdict"], "proved");
    assert_eq!(receipt["ok"], true);
    assert_eq!(receipt["language"], "rust");
    assert_eq!(receipt["lean_trust_level"], 0);
    assert_eq!(receipt["taints"].as_array().unwrap().len(), 0);
    assert_eq!(receipt["authored_proofs"].as_array().unwrap().len(), 1);
    assert_eq!(receipt["authored_proofs"][0]["law"], "positive product");
    assert_eq!(
        receipt["authored_proofs"][0]["proof_sha256"]
            .as_str()
            .unwrap()
            .len(),
        64
    );
    let inputs = receipt["inputs"].as_array().unwrap();
    let input_paths: Vec<(&str, &str)> = inputs
        .iter()
        .map(|i| (i["path"].as_str().unwrap(), i["role"].as_str().unwrap()))
        .collect();
    assert!(input_paths.contains(&("Cargo.toml", "config")), "inputs={input_paths:?}");
    assert!(input_paths.contains(&("src/lib.rs", "source")), "inputs={input_paths:?}");
    assert!(input_paths.contains(&("tests/laws.rs", "law")), "inputs={input_paths:?}");
    assert!(inputs.iter().all(|i| i["sha256"].as_str().unwrap().len() == 64));

    let standalone_dir = dir.path().join("no_cargo");
    fs::create_dir_all(standalone_dir.join("src")).unwrap();
    fs::write(
        standalone_dir.join("src/lib.rs"),
        "#[pudding::law(name = \"triv\")]\nfn triv(b: bool) { assert_eq!(!!b, b); }\n",
    )
    .unwrap();
    let standalone_out = Command::new(bin())
        .arg("--no-cache")
        .arg("--receipt")
        .arg(&receipt_path)
        .arg(&standalone_dir)
        .output()
        .expect("run cargo-pudding without Cargo.toml");
    assert!(standalone_out.status.success());
    let standalone_receipt: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    assert_eq!(standalone_receipt["verdict"], "tainted");
    assert!(
        standalone_receipt["taints"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["code"] == "cross_check_skipped"),
        "expected cross_check_skipped taint: {standalone_receipt}"
    );

    fs::write(&receipt_path, r#"{"verdict":"proved","ok":true}"#).unwrap();
    let bad_opt = Command::new(bin())
        .arg("--bogus-flag")
        .arg("--receipt")
        .arg(&receipt_path)
        .output()
        .expect("run cargo-pudding with unknown option before --receipt");
    assert!(!bad_opt.status.success());
    let bad_opt_receipt: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    assert_eq!(bad_opt_receipt["verdict"], "failed");
    assert_eq!(bad_opt_receipt["ok"], false);

    let ignored_dir = dir.path().join("ignored_crate");
    fs::create_dir_all(ignored_dir.join("src")).unwrap();
    fs::create_dir_all(ignored_dir.join("tests")).unwrap();
    fs::write(
        ignored_dir.join("Cargo.toml"),
        format!(
            "[package]\nname = \"ignored_crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dev-dependencies]\npudding = {{ path = {:?} }}\n",
            pudding_crate
        ),
    )
    .unwrap();
    fs::write(ignored_dir.join("src/lib.rs"), "pub fn id(b: bool) -> bool { b }\n").unwrap();
    fs::write(
        ignored_dir.join("tests/laws.rs"),
        "use ignored_crate::id;\nuse pudding::law;\n\n#[ignore]\n#[law(name = \"ignored proved law\")]\nfn ignored_law(b: bool) { assert_eq!(id(b), b); }\n",
    )
    .unwrap();
    let ignored_out = Command::new(bin())
        .arg("--no-cache")
        .arg("--receipt")
        .arg(&receipt_path)
        .arg(&ignored_dir)
        .output()
        .expect("run cargo-pudding on ignored proved law");
    assert!(
        ignored_out.status.success(),
        "ignored_crate stdout={} stderr={}",
        String::from_utf8_lossy(&ignored_out.stdout),
        String::from_utf8_lossy(&ignored_out.stderr)
    );
    let ignored_receipt: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    assert_eq!(ignored_receipt["verdict"], "tainted");
    assert!(
        ignored_receipt["taints"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["code"] == "cross_check_skipped"),
        "expected cross_check_skipped when proved law test was ignored: {ignored_receipt}"
    );

    let missing_val = Command::new(bin())
        .arg("--receipt")
        .output()
        .expect("run cargo-pudding with missing --receipt value");
    assert_eq!(missing_val.status.code(), Some(2));
    let law_modes: std::collections::BTreeMap<&str, &str> = receipt["laws"]
        .as_array()
        .unwrap()
        .iter()
        .map(|l| (l["name"].as_str().unwrap(), l["proof_mode"].as_str().unwrap()))
        .collect();
    assert_eq!(law_modes.get("bool double negation"), Some(&"finite"));
    assert_eq!(law_modes.get("checked add commutes"), Some(&"automatic"));
    assert_eq!(law_modes.get("positive product"), Some(&"authored"));

    let examples = workspace_root().join("examples-rs");
    let sampled_run = Command::new(bin())
        .arg("--no-check")
        .arg("--no-cross-check")
        .arg("--receipt")
        .arg(&receipt_path)
        .arg(&examples)
        .output()
        .expect("run cargo-pudding with --receipt on examples-rs");
    assert!(sampled_run.status.success());
    let sampled_receipt: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    assert_eq!(sampled_receipt["verdict"], "tainted");
    let codes: Vec<&str> = sampled_receipt["taints"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["code"].as_str().unwrap())
        .collect();
    assert!(codes.contains(&"cross_check_disabled"));
    assert!(codes.contains(&"pre_check_disabled"));
    assert!(codes.contains(&"skipped_laws"));

    let filtered_run = Command::new(bin())
        .arg("--no-check")
        .arg("--no-cross-check")
        .arg("-t")
        .arg("page")
        .arg("--receipt")
        .arg(&receipt_path)
        .arg(&examples)
        .output()
        .expect("run filtered cargo-pudding with --receipt");
    assert!(filtered_run.status.success());
    let filtered_receipt: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    assert_eq!(filtered_receipt["verdict"], "tainted");
    assert!(
        filtered_receipt["taints"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["code"] == "filtered_run")
    );
}

#[test]
fn skill_subcommand_prints_bundled_skill() {
    let out = Command::new(bin())
        .arg("skill")
        .output()
        .expect("run cargo-pudding skill");
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let normalized = stdout.replace("\r\n", "\n");
    assert!(normalized.starts_with("---\nname: pudding\n"));
    assert!(normalized.contains("--receipt"));
}
