use std::{fs, path::Path, process::Command};

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
}

fn cli(dir: &Path, args: &[&str], ok: bool) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_cargo-pudding"))
        .current_dir(dir)
        .env("CARGO_NET_OFFLINE", "true")
        .args(args)
        .args(["--reporter", "json"])
        .output()
        .unwrap();
    assert_eq!(
        output.status.success(),
        ok,
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn rust_specs_replay_and_mutations() {
    if pudding_core::lean::find_lean(Some(root())).is_none() {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        format!(
            r#"[package]
name = "audit_fixture"
version = "0.0.0"
edition = "2024"
[dev-dependencies]
pudding = {{ path = {:?} }}
"#,
            root().join("crates/pudding")
        ),
    )
    .unwrap();
    let file = dir.join("src/lib.rs");
    let source = r#"
pub fn round(cents:i64)->i64 {
    let half=if cents < 0 { -50 } else { 50 };
    (cents + half) / 100
}
#[cfg(test)]
#[pudding::law]
fn weak_round(x:pudding::Int<-1000,1000>) { assert_eq!(round(-*x),-round(*x)); }
pub fn positive(x:i8)->i8 { if x < 0 {return 0;} x }
#[cfg(test)]
#[pudding::law]
fn weak(x:i8) { pudding::contract!(x >= 0, positive(x), |y| y >= 0); }
#[cfg(test)]
#[pudding::law]
fn dead_branch(x:i8) {
    assert_eq!(x,x);
    if false { let _r = pudding::using!(x >= 0, positive(x), |r| r >= 0); }
}
#[cfg(test)]
#[pudding::law]
fn dead_return(x:i8) {
    assert_eq!(x,x);
    return;
    let _r = pudding::using!(x >= 0, positive(x), |r| r >= 0);
}
#[cfg(test)]
#[pudding::law]
fn dead_match(x:i8) {
    assert_eq!(x,x);
    return;
    match x { _ => assert!(x > 100) }
}
#[cfg(test)]
#[pudding::law]
fn bad_pre(x:i8) { let _v = pudding::using!(x >= 0, positive(x), |r| r >= 0); }
#[cfg(test)]
#[pudding::law]
fn bad_post(x:i8) { pudding::contract!(x >= 0, positive(x), |r| r < 0); }
#[cfg(test)]
#[pudding::law]
fn empty(x:i8) { pudding::contract!(x < x, positive(x), |r| r == x); }
#[cfg(test)]
fn buggy(x:i64) -> i64 { x.max(0) }
#[cfg(test)]
#[pudding::law]
fn bad(x:pudding::Int<-5,5>) { pudding::reference!(buggy(*x), *x); }
"#;
    fs::write(&file, source).unwrap();
    let report = cli(dir, &["--regressions", "--strict"], false);
    for (name, kind) in [
        ("bad_pre", "counterexample"),
        ("bad_post", "counterexample"),
        ("empty", "vacuous"),
        ("dead_branch", "vacuous"),
        ("dead_return", "vacuous"),
        ("dead_match", "vacuous"),
    ] {
        let entry = report["laws"]
            .as_array()
            .unwrap()
            .iter()
            .find(|l| l["name"] == name)
            .unwrap();
        assert_eq!(entry["findings"][0]["kind"], kind, "{entry}");
    }
    let bad = report["laws"]
        .as_array()
        .unwrap()
        .iter()
        .find(|l| l["name"] == "bad")
        .unwrap();
    let test = bad["regression"].as_str().expect("bounded counterexample");
    let check = |source: &str| {
        fs::write(&file, source).unwrap();
        Command::new("cargo")
            .current_dir(dir)
            .args(["test", "--offline", "--lib", "regression_"])
            .output()
            .unwrap()
    };
    let failing = check(&format!("{source}\n{test}"));
    assert!(!failing.status.success());
    assert!(String::from_utf8_lossy(&failing.stdout).contains("FAILED"));
    assert!(
        check(&format!("{source}\n{test}").replace("x.max(0)", "x"))
            .status
            .success(),
        "{test}"
    );
    fs::write(&file, source).unwrap();
    let audit = cli(dir, &["audit", "-t", "weak", "--limit", "12"], true);
    let mutations = audit["mutants"].as_array().unwrap();
    assert!(
        mutations
            .iter()
            .any(|m| m["analysis"]["status"] == "equivalent"),
        "{audit}"
    );
    let rounding = mutations
        .iter()
        .find(|m| {
            m["function"] == "round" && m["description"] == "move both rounding offsets toward zero"
        })
        .unwrap();
    assert_eq!(rounding["analysis"]["status"], "different", "{rounding}");
    assert_eq!(rounding["analysis"]["mutant"], "0");
    let difference = mutations
        .iter()
        .find(|m| m["analysis"]["status"] == "different")
        .unwrap();
    assert_eq!(difference["status"], "survived");
    assert_eq!(fs::read_to_string(&file).unwrap(), source);
    assert!(
        check(&format!(
            "{source}\n{}",
            difference["analysis"]["regression"].as_str().unwrap()
        ))
        .status
        .success()
    );
}
