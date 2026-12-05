pub mod cache;
pub mod install;
pub mod ir;
pub mod lean;
pub mod protocol;
pub mod search;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Binder, Obligation, ObligationKind, ObligationSides, Scalar, Ty};
    use crate::protocol::{FindingKind, ProveLawRequest, Status};
    use num_bigint::BigInt;

    #[test]
    fn ir_simplifies_and_evaluates() {
        let x = ir::variable("x", Ty::Int);
        assert!(ir::same(&ir::add(x.clone(), ir::lit_int(0)), &x));
        assert!(ir::same(&ir::sub(x.clone(), x.clone()), &ir::lit_int(0)));
        assert!(ir::eq(x.clone(), x.clone()).is_true());
        assert!(ir::or(ir::lt(x.clone(), ir::lit_int(5)), ir::le(ir::lit_int(5), x.clone())).is_true());

        let s = ir::concat(ir::lit_str("hello "), ir::lit_str("world"));
        assert_eq!(ir::str_len_utf8(s.clone()).as_lit(), Some(&Scalar::Int(BigInt::from(11))));
        assert_eq!(
            ir::str_len(ir::lit_str("😀")).as_lit(),
            Some(&Scalar::Int(BigInt::from(2)))
        );
        assert_eq!(
            ir::str_len_utf8(ir::lit_str("😀")).as_lit(),
            Some(&Scalar::Int(BigInt::from(4)))
        );

        // Bitwise IR folding & evaluation matches Rust two's-complement semantics
        assert_eq!(
            ir::bit_shl(8, false, ir::lit_int(200), ir::lit_int(1)).as_lit(),
            Some(&Scalar::Int(BigInt::from(144)))
        );
        assert_eq!(
            ir::bit_shl(8, true, ir::lit_int(1), ir::lit_int(7)).as_lit(),
            Some(&Scalar::Int(BigInt::from(-128)))
        );
        assert_eq!(
            ir::bit_shr(8, true, ir::lit_int(-5), ir::lit_int(1)).as_lit(),
            Some(&Scalar::Int(BigInt::from(-3)))
        );
        assert_eq!(
            ir::bit_shr(8, false, ir::lit_int(255), ir::lit_int(1)).as_lit(),
            Some(&Scalar::Int(BigInt::from(127)))
        );
        assert_eq!(
            ir::bit_and(64, false, ir::lit_int(0b1010), ir::lit_int(0b1100)).as_lit(),
            Some(&Scalar::Int(BigInt::from(0b1000)))
        );
        assert_eq!(
            ir::bit_or(64, false, ir::lit_int(0b1010), ir::lit_int(0b0101)).as_lit(),
            Some(&Scalar::Int(BigInt::from(0b1111)))
        );
        assert_eq!(
            ir::bit_xor(8, true, ir::lit_int(-1), ir::lit_int(5)).as_lit(),
            Some(&Scalar::Int(BigInt::from(-6)))
        );
        assert!(ir::bit_xor(64, false, x.clone(), x.clone()).as_lit() == Some(&Scalar::Int(BigInt::from(0))));
        assert!(ir::bit_and(64, false, ir::lit_int(0), x.clone()).as_lit() == Some(&Scalar::Int(BigInt::from(0))));
        assert!(ir::bit_shl(64, false, ir::lit_int(0), x.clone()).as_lit() == Some(&Scalar::Int(BigInt::from(0))));
    }

    #[test]
    fn bitwise_rebuild_preserves_wide_width() {
        let x = ir::variable("x0", Ty::Int);
        let wide_or = std::sync::Arc::new(ir::ExprNode::Op {
            op: ir::Op::BitOr,
            ty: Ty::Int,
            args: vec![
                ir::lit_int(256u32),
                ir::lit_bool(false),
                x,
                ir::lit_int(0),
            ],
            param: None,
            acc: None,
            fn_name: None,
        });
        let two_pow_64: BigInt = BigInt::from(1u8) << 64u32;
        let mut subst = std::collections::HashMap::new();
        subst.insert("x0".to_string(), ir::lit_int(two_pow_64.clone()));
        let rebuilt = ir::substitute(&wide_or, &subst);
        assert_eq!(rebuilt.as_lit(), Some(&Scalar::Int(two_pow_64)));
    }

    #[test]
    fn missing_lean_message_mentions_cargo_install_and_env() {
        let msg = lean::missing_lean_message();
        assert!(msg.contains("cargo pudding install-lean"), "msg: {msg}");
        assert!(msg.contains("PUDDING_LEAN"), "msg: {msg}");
    }

    #[test]
    fn script_validator_matches_ts_rules() {
        assert!(lean::script_problem("intro h; simp_all; exact Int.mul_pos h.1 h.2").is_none());
        assert!(lean::script_problem("axiom bad : False").is_some());
        assert!(lean::script_problem("#eval 1").is_some());
        assert!(lean::script_problem("   ").is_some());
        assert!(lean::script_problem("(intro h").is_some());
        assert!(lean::script_problem("exact Int.axiom_foo").is_none());
    }

    #[test]
    fn proves_and_refutes_real_laws_with_lean() {
        let Some(lean_bin) = lean::find_lean(None) else {
            eprintln!("skipping Lean integration test: Lean not installed");
            return;
        };

        // 1. Proved law: abs(x) >= 0 for all Int
        let x = ir::variable("x0", Ty::Int);
        let abs_x = ir::ite(ir::lt(x.clone(), ir::lit_int(0)), ir::neg(x.clone()), x.clone());
        let claim = ir::le(ir::lit_int(0), abs_x);

        let req = ProveLawRequest {
            name: "abs is non-negative".into(),
            file: "money.rs".into(),
            line: 10,
            binders: vec![Binder {
                name: "x0".into(),
                label: "x".into(),
                ty: Ty::Int,
                domain: None,
                num: true,
                range: None,
            }],
            obligations: vec![Obligation {
                kind: ObligationKind::Expect,
                guard: ir::true_expr(),
                claim,
                file: "money.rs".into(),
                line: 11,
                column: 5,
                text: "assert!(abs(x) >= 0)".into(),
                sides: None,
                extra_binders: Vec::new(),
            }],
            fn_defs: Vec::new(),
            proof: None,
            use_cache: false,
            lean_path: Some(lean_bin.to_string_lossy().into_owned()),
            cwd: None,
        };
        let res = protocol::prove_law(&req).expect("prove_law should succeed");
        assert_eq!(res.status, Status::Proved, "findings: {:?}", res.findings);
        assert_eq!(res.theorems, 1);

        // 2. False law: buggy page_count((items / per_page) + 1) -> last page never empty fails at (1, 1)
        let items = ir::variable("x0", Ty::Int);
        let per_page = ir::variable("x1", Ty::Int);
        let buggy_pages = ir::add(ir::div(items.clone(), per_page.clone()), ir::lit_int(1));
        let lhs = ir::mul(ir::sub(buggy_pages, ir::lit_int(1)), per_page.clone());
        let claim2 = ir::lt(lhs.clone(), items.clone());
        let range_guard = ir::and(
            ir::in_int_range(items.clone(), BigInt::from(1), BigInt::from(1_000_000)),
            ir::in_int_range(per_page.clone(), BigInt::from(1), BigInt::from(100)),
        );

        let req2 = ProveLawRequest {
            name: "FALSE: last page never empty".into(),
            file: "pages.rs".into(),
            line: 20,
            binders: vec![
                Binder {
                    name: "x0".into(),
                    label: "items".into(),
                    ty: Ty::Int,
                    domain: None,
                    num: true,
                    range: Some((BigInt::from(1), BigInt::from(1_000_000))),
                },
                Binder {
                    name: "x1".into(),
                    label: "per_page".into(),
                    ty: Ty::Int,
                    domain: None,
                    num: true,
                    range: Some((BigInt::from(1), BigInt::from(100))),
                },
            ],
            obligations: vec![Obligation {
                kind: ObligationKind::Expect,
                guard: range_guard,
                claim: claim2,
                file: "pages.rs".into(),
                line: 21,
                column: 5,
                text: "assert!((page_count(items, per_page) - 1) * per_page < items)".into(),
                sides: Some(ObligationSides {
                    actual: lhs,
                    expected: items,
                    negated: false,
                    num: true,
                    relation: Some(ir::Relation::Lt),
                }),
                extra_binders: Vec::new(),
            }],
            fn_defs: Vec::new(),
            proof: None,
            use_cache: false,
            lean_path: Some(lean_bin.to_string_lossy().into_owned()),
            cwd: None,
        };
        let res2 = protocol::prove_law(&req2).expect("prove_law should succeed");
        assert_eq!(res2.status, Status::Failed);
        assert_eq!(res2.findings[0].kind, FindingKind::Counterexample);
        let inputs = res2.findings[0].inputs.as_ref().expect("counterexample inputs");
        assert_eq!(inputs.get("items").map(String::as_str), Some("1"));
        assert_eq!(inputs.get("per_page").map(String::as_str), Some("1"));

        // 3. UTF-8 string length theorem (Rust `.len()` semantics)
        let a = ir::variable("s0", Ty::Str);
        let b = ir::variable("s1", Ty::Str);
        let utf8_claim = ir::eq(
            ir::str_len_utf8(ir::concat(a.clone(), b.clone())),
            ir::add(ir::str_len_utf8(a), ir::str_len_utf8(b)),
        );
        let req3 = ProveLawRequest {
            name: "utf8 len distributes over concat".into(),
            file: "str.rs".into(),
            line: 1,
            binders: vec![
                Binder {
                    name: "s0".into(),
                    label: "a".into(),
                    ty: Ty::Str,
                    domain: None,
                    num: false,
                    range: None,
                },
                Binder {
                    name: "s1".into(),
                    label: "b".into(),
                    ty: Ty::Str,
                    domain: None,
                    num: false,
                    range: None,
                },
            ],
            obligations: vec![Obligation {
                kind: ObligationKind::Expect,
                guard: ir::true_expr(),
                claim: utf8_claim,
                file: "str.rs".into(),
                line: 2,
                column: 5,
                text: "assert_eq!((a + b).len(), a.len() + b.len())".into(),
                sides: None,
                extra_binders: Vec::new(),
            }],
            fn_defs: Vec::new(),
            proof: None,
            use_cache: false,
            lean_path: Some(lean_bin.to_string_lossy().into_owned()),
            cwd: None,
        };
        let res3 = protocol::prove_law(&req3).expect("prove_law should succeed");
        assert_eq!(res3.status, Status::Proved, "findings: {:?}", res3.findings);
    }

    #[test]
    fn with_bitwise_triggers_only_for_bitwise_automatic_statements() {
        let x = ir::variable("x0", Ty::Int);
        let y = ir::variable("x1", Ty::Int);

        // Non-bitwise obligation -> None
        let plain_claim = ir::eq(ir::add(x.clone(), y.clone()), ir::add(y.clone(), x.clone()));
        let stmt = " (x0 : Int) (x1 : Int) : true = true := by grind";
        assert!(lean::with_bitwise(stmt, &ir::true_expr(), &plain_claim).is_none());

        // Bitwise obligation with automatic tactic -> Some(...) containing BitVec bridge
        let bit_claim = ir::eq(
            ir::bit_and(32, false, x.clone(), ir::lit_int(u32::MAX)),
            x.clone(),
        );
        let bw = lean::with_bitwise(stmt, &ir::true_expr(), &bit_claim)
            .expect("expected bitwise fallback");
        assert!(bw.contains("_p_bv_eq_iff_getLsbD"), "bw: {bw}");
        assert!(bw.contains("4294967295"), "bw: {bw}");

        // Authored tactic script -> None
        let authored = " (x0 : Int) : true = true := by (omega)";
        assert!(lean::with_bitwise(authored, &ir::true_expr(), &bit_claim).is_none());
    }

    #[test]
    fn proves_bitmask_identities_and_refutes_false_bitmask_law_with_lean() {
        let Some(lean_bin) = lean::find_lean(None) else {
            eprintln!("skipping Lean bitmask integration test: Lean not installed");
            return;
        };

        let u32_max = BigInt::from(u32::MAX);
        let i32_min = BigInt::from(i32::MIN);
        let i32_max = BigInt::from(i32::MAX);
        let u32_binder = |name: &str, label: &str| Binder {
            name: name.into(),
            label: label.into(),
            ty: Ty::Int,
            domain: None,
            num: true,
            range: Some((BigInt::from(0), u32_max.clone())),
        };
        let i32_binder = |name: &str, label: &str| Binder {
            name: name.into(),
            label: label.into(),
            ty: Ty::Int,
            domain: None,
            num: true,
            range: Some((i32_min.clone(), i32_max.clone())),
        };

        // 1. Unsigned all-ones identity: x & u32::MAX == x
        let x0 = ir::variable("x0", Ty::Int);
        let u32_guard = ir::in_int_range(x0.clone(), BigInt::from(0), u32_max.clone());
        let req_ones_u = ProveLawRequest {
            name: "u32 all-ones identity".into(),
            file: "bitmask.rs".into(),
            line: 1,
            binders: vec![u32_binder("x0", "x")],
            obligations: vec![Obligation {
                kind: ObligationKind::Expect,
                guard: u32_guard.clone(),
                claim: ir::eq(ir::bit_and(32, false, x0.clone(), ir::lit_int(u32::MAX)), x0.clone()),
                file: "bitmask.rs".into(),
                line: 2,
                column: 5,
                text: "assert_eq!(x & u32::MAX, x)".into(),
                sides: None,
                extra_binders: Vec::new(),
            }],
            fn_defs: Vec::new(),
            proof: None,
            use_cache: false,
            lean_path: Some(lean_bin.to_string_lossy().into_owned()),
            cwd: None,
        };
        let res = protocol::prove_law(&req_ones_u).expect("prove_law should succeed");
        assert_eq!(res.status, Status::Proved, "findings: {:?}", res.findings);

        // 2. Signed all-ones identity: s & -1 == s
        let i32_guard = ir::in_int_range(x0.clone(), i32_min.clone(), i32_max.clone());
        let req_ones_s = ProveLawRequest {
            name: "i32 all-ones identity".into(),
            file: "bitmask.rs".into(),
            line: 10,
            binders: vec![i32_binder("x0", "s")],
            obligations: vec![Obligation {
                kind: ObligationKind::Expect,
                guard: i32_guard,
                claim: ir::eq(ir::bit_and(32, true, x0.clone(), ir::lit_int(-1)), x0.clone()),
                file: "bitmask.rs".into(),
                line: 11,
                column: 5,
                text: "assert_eq!(s & -1, s)".into(),
                sides: None,
                extra_binders: Vec::new(),
            }],
            fn_defs: Vec::new(),
            proof: None,
            use_cache: false,
            lean_path: Some(lean_bin.to_string_lossy().into_owned()),
            cwd: None,
        };
        let res_s = protocol::prove_law(&req_ones_s).expect("prove_law should succeed");
        assert_eq!(res_s.status, Status::Proved, "findings: {:?}", res_s.findings);

        // 3. De Morgan via BitVec bridge fallback: !(a & b) == (!a) | (!b)
        let x1 = ir::variable("x1", Ty::Int);
        let ab_guard = ir::and(
            u32_guard.clone(),
            ir::in_int_range(x1.clone(), BigInt::from(0), u32_max.clone()),
        );
        let not_u32 = |e: ir::Expr| ir::sub(ir::lit_int(u32::MAX), e);
        let demorgan_claim = ir::eq(
            not_u32(ir::bit_and(32, false, x0.clone(), x1.clone())),
            ir::bit_or(32, false, not_u32(x0.clone()), not_u32(x1.clone())),
        );
        let req_dm = ProveLawRequest {
            name: "u32 De Morgan via BitVec bridge".into(),
            file: "bitmask.rs".into(),
            line: 20,
            binders: vec![u32_binder("x0", "a"), u32_binder("x1", "b")],
            obligations: vec![Obligation {
                kind: ObligationKind::Expect,
                guard: ab_guard,
                claim: demorgan_claim,
                file: "bitmask.rs".into(),
                line: 21,
                column: 5,
                text: "assert_eq!(!(a & b), (!a) | (!b))".into(),
                sides: None,
                extra_binders: Vec::new(),
            }],
            fn_defs: Vec::new(),
            proof: None,
            use_cache: false,
            lean_path: Some(lean_bin.to_string_lossy().into_owned()),
            cwd: None,
        };
        let res_dm = protocol::prove_law(&req_dm).expect("prove_law should succeed");
        assert_eq!(res_dm.status, Status::Proved, "findings: {:?}", res_dm.findings);
        assert!(
            res_dm
                .emitted_statements
                .iter()
                .any(|s| s.contains("_p_bv_eq_iff_getLsbD")),
            "expected emitted statement to record accepted BitVec retry tactic: {:?}",
            res_dm.emitted_statements
        );

        // 4. False bitmask law must be refuted with a counterexample (soundness)
        let m1 = ir::variable("x2", Ty::Int);
        let m2 = ir::variable("x3", Ty::Int);
        let false_guard = ir::all([
            ir::in_int_range(x0.clone(), BigInt::from(0), u32_max.clone()),
            ir::in_int_range(x1.clone(), BigInt::from(0), u32_max.clone()),
            ir::in_int_range(m1.clone(), BigInt::from(0), u32_max.clone()),
            ir::in_int_range(m2.clone(), BigInt::from(0), u32_max.clone()),
            ir::eq(ir::bit_and(32, false, m1.clone(), m2.clone()), m1.clone()),
            ir::eq(
                ir::bit_and(32, false, x0.clone(), m1.clone()),
                ir::bit_and(32, false, x1.clone(), m1.clone()),
            ),
        ]);
        let false_claim = ir::eq(
            ir::bit_and(32, false, x0.clone(), m2.clone()),
            ir::bit_and(32, false, x1.clone(), m2.clone()),
        );
        let req_false = ProveLawRequest {
            name: "FALSE: submask congruence reversed".into(),
            file: "bitmask.rs".into(),
            line: 30,
            binders: vec![
                u32_binder("x0", "a"),
                u32_binder("x1", "b"),
                u32_binder("x2", "m1"),
                u32_binder("x3", "m2"),
            ],
            obligations: vec![Obligation {
                kind: ObligationKind::Expect,
                guard: false_guard,
                claim: false_claim,
                file: "bitmask.rs".into(),
                line: 31,
                column: 5,
                text: "assert_eq!(a & m2, b & m2)".into(),
                sides: None,
                extra_binders: Vec::new(),
            }],
            fn_defs: Vec::new(),
            proof: None,
            use_cache: false,
            lean_path: Some(lean_bin.to_string_lossy().into_owned()),
            cwd: None,
        };
        let res_false = protocol::prove_law(&req_false).expect("prove_law should succeed");
        assert_eq!(res_false.status, Status::Failed);
        assert_eq!(res_false.findings[0].kind, FindingKind::Counterexample);
    }
}
