use crate::cache::ProofCache;
use crate::ir::{self, Binder, Expr, ExprNode, FnDef, FnParam, Obligation, ObligationKind, Op, Scalar, Ty};
use crate::lean::{self, Check, LeanOutcome, ProofKind};
use crate::search;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Proved,
    Checked,
    Sampled,
    Failed,
    Skipped,
    Todo,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FindingKind {
    Counterexample,
    Unproved,
    Vacuous,
    Throws,
    Inexact,
    Mismatch,
    Unsupported,
    Invalid,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Finding {
    pub kind: FindingKind,
    pub message: String,
    pub file: String,
    pub line: usize,
    pub column: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inputs: Option<BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Request sent to `pudding-core` from either a Rust frontend (`cargo-pudding`)
/// or the TypeScript frontend (`@bytewaveco/pudding` over stdio/N-API).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProveLawRequest {
    pub name: String,
    pub file: String,
    pub line: usize,
    pub binders: Vec<Binder>,
    pub obligations: Vec<Obligation>,
    #[serde(default)]
    pub fn_defs: Vec<FnDef>,
    #[serde(default)]
    pub proof: Option<String>,
    #[serde(default = "default_true")]
    pub use_cache: bool,
    #[serde(default)]
    pub lean_path: Option<String>,
    #[serde(default)]
    pub cwd: Option<String>,
}

fn default_true() -> bool {
    true
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProveLawResponse {
    pub status: Status,
    pub findings: Vec<Finding>,
    #[serde(default)]
    pub notes: Vec<String>,
    pub theorems: usize,
    #[serde(default)]
    pub cached_theorems: usize,
    pub cases: usize,
    pub lean_version: String,
    #[serde(default)]
    pub emitted_statements: Vec<String>,
    #[serde(default)]
    pub emitted_defs: Vec<Option<String>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProveBatchRequest {
    pub laws: Vec<ProveLawRequest>,
    #[serde(default = "default_true")]
    pub use_cache: bool,
    #[serde(default)]
    pub lean_path: Option<String>,
    #[serde(default)]
    pub cwd: Option<String>,
    #[serde(default)]
    pub emit_lean: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProveBatchResponse {
    pub lean_version: String,
    pub results: Vec<ProveLawResponse>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub emitted_lean: Option<String>,
}

pub fn prove_law(req: &ProveLawRequest) -> Result<ProveLawResponse, String> {
    let batch = prove_batch(&ProveBatchRequest {
        laws: vec![req.clone()],
        use_cache: req.use_cache,
        lean_path: req.lean_path.clone(),
        cwd: req.cwd.clone(),
        emit_lean: false,
    })?;
    Ok(batch.results.into_iter().next().unwrap())
}

pub fn prove_batch(req: &ProveBatchRequest) -> Result<ProveBatchResponse, String> {
    let lean_bin = if let Some(p) = &req.lean_path {
        PathBuf::from(p)
    } else {
        lean::find_lean(req.cwd.as_deref().map(Path::new))
            .ok_or_else(lean::missing_lean_message)?
    };
    let lean_ver = lean::lean_version(&lean_bin)?;
    let mut cache = if req.use_cache && !req.emit_lean {
        Some(ProofCache::load())
    } else {
        None
    };

    let mut results = Vec::with_capacity(req.laws.len());
    let mut all_emitted_stmts = Vec::new();
    let mut all_emitted_defs = Vec::new();
    let mut all_comments: HashMap<usize, String> = HashMap::new();

    for law in &req.laws {
        let res = prove_single_law(&lean_bin, &lean_ver, cache.as_mut(), law)?;
        for (idx, stmt) in res.emitted_statements.iter().enumerate() {
            let global_idx = all_emitted_stmts.len();
            if idx == 0 {
                all_comments.insert(
                    global_idx,
                    format!("{} ({}:{})", law.name, law.file, law.line),
                );
            }
            all_emitted_stmts.push(stmt.clone());
            all_emitted_defs.push(res.emitted_defs.get(idx).cloned().flatten());
        }
        results.push(res);
    }

    let emitted_lean = if req.emit_lean && !all_emitted_stmts.is_empty() {
        Some(lean::render(
            &lean::fast_header(),
            &all_emitted_stmts,
            &all_comments,
            &all_emitted_defs,
        ))
    } else {
        None
    };

    Ok(ProveBatchResponse {
        lean_version: lean_ver,
        results,
        emitted_lean,
    })
}

fn prove_single_law(
    lean_bin: &Path,
    lean_ver: &str,
    cache: Option<&mut ProofCache>,
    law: &ProveLawRequest,
) -> Result<ProveLawResponse, String> {
    if let Some(script) = &law.proof
        && let Some(problem) = lean::script_problem(script)
    {
        return Ok(ProveLawResponse {
            status: Status::Failed,
            findings: vec![Finding {
                kind: FindingKind::Invalid,
                message: problem,
                file: law.file.clone(),
                line: law.line,
                column: 1,
                text: None,
                inputs: None,
                detail: None,
            }],
            notes: Vec::new(),
            theorems: 0,
            cached_theorems: 0,
            cases: 0,
            lean_version: lean_ver.to_string(),
            emitted_statements: Vec::new(),
            emitted_defs: Vec::new(),
        });
    }

    let defs_map: HashMap<String, FnDef> = law
        .fn_defs
        .iter()
        .map(|d| (d.name.clone(), d.clone()))
        .collect();

    struct PendingCheck {
        ob_idx: usize,
        statement: String,
        defs: Option<String>,
        cache_key: String,
        cached_ok: bool,
    }

    let mut pending: Vec<PendingCheck> = Vec::new();
    let mut findings: Vec<Finding> = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    let mut total_cases = 0usize;

    for (ob_idx, ob) in law.obligations.iter().enumerate() {
        let mut all_binders = ob.extra_binders.clone();
        all_binders.extend(law.binders.iter().cloned());
        let ob_tactic = if ob.extra_binders.is_empty() && ob.kind == ObligationKind::Expect {
            law.proof.as_deref()
        } else {
            None
        };

        match lean::checks_for(
            &all_binders,
            ob.guard.clone(),
            ob.claim.clone(),
            ob_tactic,
            &law.fn_defs,
        ) {
            Ok(checks) => {
                for chk in checks {
                    total_cases += chk.cases;
                    let key = ProofCache::key(lean_ver, chk.defs.as_deref(), &chk.statement);
                    let cached_ok = cache.as_ref().is_some_and(|c| c.contains(&key));
                    pending.push(PendingCheck {
                        ob_idx,
                        statement: chk.statement,
                        defs: chk.defs,
                        cache_key: key,
                        cached_ok,
                    });
                }
            }
            Err(too_large) => {
                findings.push(Finding {
                    kind: FindingKind::Unsupported,
                    message: too_large.0,
                    file: ob.file.clone(),
                    line: ob.line,
                    column: ob.column,
                    text: Some(ob.text.clone()),
                    inputs: None,
                    detail: None,
                });
            }
        }
    }

    if !findings.is_empty() {
        return Ok(ProveLawResponse {
            status: Status::Failed,
            findings,
            notes,
            theorems: 0,
            cached_theorems: 0,
            cases: total_cases,
            lean_version: lean_ver.to_string(),
            emitted_statements: Vec::new(),
            emitted_defs: Vec::new(),
        });
    }

    let mut emitted_statements: Vec<String> = pending.iter().map(|p| p.statement.clone()).collect();
    let emitted_defs: Vec<Option<String>> = pending.iter().map(|p| p.defs.clone()).collect();
    let theorems = pending.len();
    let cached_theorems = pending.iter().filter(|p| p.cached_ok).count();

    // Group uncached checks by (defs, authored)
    let mut outcomes: Vec<Option<lean::LeanOutcome>> = pending
        .iter()
        .map(|p| {
            if p.cached_ok {
                Some(lean::LeanOutcome {
                    ok: true,
                    message: String::new(),
                })
            } else {
                None
            }
        })
        .collect();

    let mut groups: HashMap<(Option<String>, bool), Vec<usize>> = HashMap::new();
    for (idx, p) in pending.iter().enumerate() {
        if !p.cached_ok {
            let authored = lean::proof_kind(&p.statement) == ProofKind::Authored;
            groups.entry((p.defs.clone(), authored)).or_default().push(idx);
        }
    }

    let mut newly_proved: Vec<String> = Vec::new();
    let fast_hdr = lean::fast_header();
    let fallback_hdr = lean::fallback_header();

    for ((defs, authored), indices) in groups {
        let stmts: Vec<String> = indices
            .iter()
            .map(|&i| pending[i].statement.clone())
            .collect();
        let (mut res, _) = lean::prove(lean_bin, &fast_hdr, &stmts, authored, defs.as_deref())?;
        if authored {
            for (pos, out) in res.iter_mut().enumerate() {
                if !out.ok
                    && let Ok((full_res, _)) = lean::prove(
                        lean_bin,
                        lean::FULL_HEADER,
                        std::slice::from_ref(&stmts[pos]),
                        true,
                        defs.as_deref(),
                    )
                    && let Some(first) = full_res.into_iter().next()
                    && first.ok
                {
                    *out = first;
                }
            }
        }
        for (&idx, out) in indices.iter().zip(res) {
            if out.ok {
                newly_proved.push(pending[idx].cache_key.clone());
            }
            outcomes[idx] = Some(out);
        }
    }

    // Retry automatic failures with fallback, nonlinear, and BitVec extensionality tactics.
    // Optional retries ignore Lean infrastructure errors so earlier proofs stay cached
    // and failed obligations still reach counterexample search.
    for (idx, p) in pending.iter().enumerate() {
        let failed = outcomes[idx].as_ref().is_some_and(|o| !o.ok);
        if !failed || lean::proof_kind(&p.statement) != ProofKind::Automatic {
            continue;
        }
        let fb_stmt = lean::with_fallback(&p.statement);
        if let Ok((fb_res, _)) = lean::prove(
            lean_bin,
            &fallback_hdr,
            std::slice::from_ref(&fb_stmt),
            false,
            p.defs.as_deref(),
        ) && let Some(first) = fb_res.into_iter().next()
            && first.ok
        {
            newly_proved.push(p.cache_key.clone());
            emitted_statements[idx] = fb_stmt;
            outcomes[idx] = Some(first);
            continue;
        }
        let ob = &law.obligations[p.ob_idx];
        if let Some(nl_stmt) = lean::with_non_linear(&p.statement, &ob.guard, &ob.claim)
            && let Ok((nl_res, _)) = lean::prove(
                lean_bin,
                &fallback_hdr,
                std::slice::from_ref(&nl_stmt),
                false,
                p.defs.as_deref(),
            )
            && let Some(first) = nl_res.into_iter().next()
            && first.ok
        {
            newly_proved.push(p.cache_key.clone());
            emitted_statements[idx] = nl_stmt;
            outcomes[idx] = Some(first);
            continue;
        }
        if let Some(bw_stmt) = lean::with_bitwise(&p.statement, &ob.guard, &ob.claim)
            && let Ok((bw_res, _)) = lean::prove(
                lean_bin,
                &fallback_hdr,
                std::slice::from_ref(&bw_stmt),
                false,
                p.defs.as_deref(),
            )
            && let Some(first) = bw_res.into_iter().next()
            && first.ok
        {
            newly_proved.push(p.cache_key.clone());
            emitted_statements[idx] = bw_stmt;
            outcomes[idx] = Some(first);
        }
    }

    if let Some(c) = cache {
        c.save_added(&newly_proved);
    }

    // Collect failed obligations and explain with shrunk counterexamples
    let mut failed_obs: BTreeMap<usize, String> = BTreeMap::new();
    for (idx, p) in pending.iter().enumerate() {
        if let Some(out) = &outcomes[idx]
            && !out.ok
        {
            failed_obs
                .entry(p.ob_idx)
                .or_insert_with(|| out.message.clone());
        }
    }

    for (ob_idx, lean_msg) in failed_obs {
        let ob = &law.obligations[ob_idx];
        let mut all_binders = ob.extra_binders.clone();
        all_binders.extend(law.binders.iter().cloned());

        if lean_msg.starts_with("termination:") {
            findings.push(Finding {
                kind: FindingKind::Unproved,
                message: "Lean could not prove that this recursive function terminates".to_string(),
                file: ob.file.clone(),
                line: ob.line,
                column: ob.column,
                text: Some(ob.text.clone()),
                inputs: None,
                detail: Some(lean_msg),
            });
            continue;
        }

        let falsifier = ir::and(ob.guard.clone(), ir::not(ob.claim.clone()));
        let found = search::find_input(&all_binders, &falsifier, Some(&defs_map));

        if let Some(env) = found.found {
            let inputs = search::show_inputs(&all_binders, &env);
            let (kind, message, detail) = match ob.kind {
                ObligationKind::Expect => {
                    let detail = ob.sides.as_ref().map(|sides| {
                        let actual = search::show_value(&sides.actual, &env, sides.num, Some(&defs_map));
                        let expected =
                            search::show_value(&sides.expected, &env, sides.num, Some(&defs_map));
                        format!("actual:   {actual}\nexpected: {expected}")
                    });
                    (
                        FindingKind::Counterexample,
                        "the expectation does not hold".to_string(),
                        detail,
                    )
                }
                ObligationKind::Overflow => (
                    FindingKind::Inexact,
                    "integer overflow or out-of-range result can be reached".to_string(),
                    None,
                ),
                ObligationKind::Nothrow | ObligationKind::Unreachable => (
                    FindingKind::Throws,
                    "a panic or throw can be reached".to_string(),
                    None,
                ),
                _ => (
                    FindingKind::Counterexample,
                    format!("obligation `{:?}` failed", ob.kind),
                    None,
                ),
            };
            findings.push(Finding {
                kind,
                message,
                file: ob.file.clone(),
                line: ob.line,
                column: ob.column,
                text: Some(ob.text.clone()),
                inputs: Some(inputs),
                detail,
            });
        } else {
            let hint = lean::describe_non_linear_ops(&ob.guard, &ob.claim, &all_binders);
            let detail = match hint {
                Some(h) => format!("involves {h}\n{lean_msg}"),
                None => lean_msg,
            };
            findings.push(Finding {
                kind: FindingKind::Unproved,
                message: "Lean could not prove this obligation, and no counterexample was found"
                    .to_string(),
                file: ob.file.clone(),
                line: ob.line,
                column: ob.column,
                text: Some(ob.text.clone()),
                inputs: None,
                detail: Some(detail),
            });
        }
    }

    // Vacuity checks on guarded `Expect` obligations when everything else passed
    if findings.is_empty() {
        let has_expect = law.obligations.iter().any(|ob| ob.kind == ObligationKind::Expect);
        if !has_expect {
            findings.push(Finding {
                kind: FindingKind::Vacuous,
                message: "this law has no reachable assertions (`assert!`/`assert_eq!`)"
                    .to_string(),
                file: String::new(),
                line: 0,
                column: 0,
                text: None,
                inputs: None,
                detail: None,
            });
        }
        for ob in &law.obligations {
            if ob.kind != ObligationKind::Expect || ob.guard.is_true() {
                continue;
            }
            if ob.guard.is_false() {
                findings.push(Finding {
                    kind: FindingKind::Vacuous,
                    message: "this expectation is never reached (its guard is always false)"
                        .to_string(),
                    file: ob.file.clone(),
                    line: ob.line,
                    column: ob.column,
                    text: Some(ob.text.clone()),
                    inputs: None,
                    detail: None,
                });
                continue;
            }
            let mut all_binders = law.binders.clone();
            all_binders.extend(ob.extra_binders.iter().cloned());

            let witness = search::find_input(&all_binders, &ob.guard, Some(&defs_map));
            if witness.found.is_some() {
                continue;
            }
            // Try proving `!guard` to confirm vacuity definitively
            if let Ok(vac_checks) = lean::checks_for(
                &all_binders,
                ir::true_expr(),
                ir::not(ob.guard.clone()),
                None,
                &law.fn_defs,
            ) {
                let stmts: Vec<String> = vac_checks.iter().map(|c| c.statement.clone()).collect();
                let vac_defs = vac_checks.first().and_then(|c| c.defs.as_deref());
                if !stmts.is_empty()
                    && let Ok((res, _)) = lean::prove(lean_bin, &fast_hdr, &stmts, false, vac_defs)
                    && res.iter().all(|o| o.ok)
                {
                    findings.push(Finding {
                        kind: FindingKind::Vacuous,
                        message: "this expectation is never reached (its guard is always false)"
                            .to_string(),
                        file: ob.file.clone(),
                        line: ob.line,
                        column: ob.column,
                        text: Some(ob.text.clone()),
                        inputs: None,
                        detail: None,
                    });
                    continue;
                }
            }
            if witness.exhaustive {
                findings.push(Finding {
                    kind: FindingKind::Vacuous,
                    message: "this expectation is never reached (its guard is always false)"
                        .to_string(),
                    file: ob.file.clone(),
                    line: ob.line,
                    column: ob.column,
                    text: Some(ob.text.clone()),
                    inputs: None,
                    detail: None,
                });
            } else {
                notes.push(format!(
                    "could not find an input reaching `{}` at {}:{}",
                    ob.text, ob.file, ob.line
                ));
            }
        }
    }

    let status = if findings.is_empty() {
        Status::Proved
    } else {
        Status::Failed
    };

    Ok(ProveLawResponse {
        status,
        findings,
        notes,
        theorems,
        cached_theorems,
        cases: total_cases,
        lean_version: lean_ver.to_string(),
        emitted_statements,
        emitted_defs,
    })
}

/// Compact indexed-DAG node for O(DAG size) serialization across the TS <-> Rust boundary.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "t", rename_all = "snake_case")]
pub enum WireNode {
    Var {
        ty: Ty,
        name: String,
    },
    Lit {
        ty: Ty,
        value: Scalar,
    },
    Op {
        ty: Ty,
        op: Op,
        args: Vec<usize>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        param: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        acc: Option<String>,
        #[serde(default, rename = "fn", skip_serializing_if = "Option::is_none")]
        fn_name: Option<String>,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireFnDef {
    pub name: String,
    pub params: Vec<FnParam>,
    pub ret_ty: Ty,
    #[serde(default)]
    pub ret_num: bool,
    pub body: usize,
    pub measure: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireGraph {
    pub nodes: Vec<WireNode>,
}

impl WireGraph {
    pub fn decode_all(&self) -> Result<Vec<Expr>, String> {
        let mut out: Vec<Expr> = Vec::with_capacity(self.nodes.len());
        for (i, node) in self.nodes.iter().enumerate() {
            let expr = match node {
                WireNode::Var { ty, name } => Arc::new(ExprNode::Var {
                    ty: *ty,
                    name: name.clone(),
                }),
                WireNode::Lit { ty, value } => Arc::new(ExprNode::Lit {
                    ty: *ty,
                    value: value.clone(),
                }),
                WireNode::Op {
                    ty,
                    op,
                    args,
                    param,
                    acc,
                    fn_name,
                } => {
                    let mut decoded_args = Vec::with_capacity(args.len());
                    for &idx in args {
                        if idx >= i {
                            return Err(format!(
                                "wire graph node {i} references non-preceding node {idx}"
                            ));
                        }
                        decoded_args.push(out[idx].clone());
                    }
                    Arc::new(ExprNode::Op {
                        ty: *ty,
                        op: *op,
                        args: decoded_args,
                        param: param.clone(),
                        acc: acc.clone(),
                        fn_name: fn_name.clone(),
                    })
                }
            };
            out.push(expr);
        }
        Ok(out)
    }

    pub fn decode_defs(&self, exprs: &[Expr], wire_defs: &[WireFnDef]) -> Result<Vec<FnDef>, String> {
        let mut out = Vec::with_capacity(wire_defs.len());
        for d in wire_defs {
            let body = exprs
                .get(d.body)
                .cloned()
                .ok_or_else(|| format!("invalid fn def body index {}", d.body))?;
            out.push(FnDef {
                name: d.name.clone(),
                params: d.params.clone(),
                ret_ty: d.ret_ty,
                ret_num: d.ret_num,
                body,
                measure: d.measure.clone(),
            });
        }
        Ok(out)
    }
}

/// NDJSON RPC request for the persistent TS <-> Rust `pudding-core` bridge (`cargo-pudding --rpc`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "method", rename_all = "snake_case")]
pub enum RpcRequest {
    Prove {
        lean: String,
        header: String,
        statements: Vec<String>,
        #[serde(default)]
        alone: bool,
        #[serde(default)]
        defs: Option<String>,
    },
    ChecksFor {
        graph: WireGraph,
        binders: Vec<Binder>,
        guard: usize,
        claim: usize,
        #[serde(default)]
        tactic: Option<String>,
        #[serde(default)]
        defs: Vec<WireFnDef>,
    },
    FindInput {
        graph: WireGraph,
        binders: Vec<Binder>,
        condition: usize,
        #[serde(default)]
        defs: Vec<WireFnDef>,
    },
    ScriptProblem {
        script: String,
    },
    ProveBatch(ProveBatchRequest),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RpcResponse {
    Prove {
        outcomes: Vec<LeanOutcome>,
    },
    ChecksFor {
        checks: Vec<Check>,
    },
    FindInput {
        found: Option<HashMap<String, Scalar>>,
        exhaustive: bool,
    },
    ScriptProblem {
        problem: Option<String>,
    },
    ProveBatch(ProveBatchResponse),
    TooLarge {
        message: String,
    },
    Error {
        message: String,
    },
}

pub fn handle_rpc(req: RpcRequest) -> RpcResponse {
    match req {
        RpcRequest::Prove {
            lean,
            header,
            statements,
            alone,
            defs,
        } => match lean::prove(Path::new(&lean), &header, &statements, alone, defs.as_deref()) {
            Ok((outcomes, _)) => RpcResponse::Prove { outcomes },
            Err(message) => RpcResponse::Error { message },
        },
        RpcRequest::ChecksFor {
            graph,
            binders,
            guard,
            claim,
            tactic,
            defs,
        } => {
            let exprs = match graph.decode_all() {
                Ok(e) => e,
                Err(message) => return RpcResponse::Error { message },
            };
            let (Some(g), Some(c)) = (exprs.get(guard), exprs.get(claim)) else {
                return RpcResponse::Error {
                    message: "guard or claim node index out of bounds".into(),
                };
            };
            let fn_defs = match graph.decode_defs(&exprs, &defs) {
                Ok(d) => d,
                Err(message) => return RpcResponse::Error { message },
            };
            match lean::checks_for(&binders, g.clone(), c.clone(), tactic.as_deref(), &fn_defs) {
                Ok(checks) => RpcResponse::ChecksFor { checks },
                Err(too_large) => RpcResponse::TooLarge {
                    message: too_large.0,
                },
            }
        }
        RpcRequest::FindInput {
            graph,
            binders,
            condition,
            defs,
        } => {
            let exprs = match graph.decode_all() {
                Ok(e) => e,
                Err(message) => return RpcResponse::Error { message },
            };
            let Some(cond) = exprs.get(condition) else {
                return RpcResponse::Error {
                    message: "condition node index out of bounds".into(),
                };
            };
            let fn_defs = match graph.decode_defs(&exprs, &defs) {
                Ok(d) => d,
                Err(message) => return RpcResponse::Error { message },
            };
            let defs_map: HashMap<String, FnDef> = fn_defs
                .into_iter()
                .map(|d| (d.name.clone(), d))
                .collect();
            let res = search::find_input(&binders, cond, Some(&defs_map));
            RpcResponse::FindInput {
                found: res.found,
                exhaustive: res.exhaustive,
            }
        }
        RpcRequest::ScriptProblem { script } => RpcResponse::ScriptProblem {
            problem: lean::script_problem(&script),
        },
        RpcRequest::ProveBatch(batch) => match prove_batch(&batch) {
            Ok(resp) => RpcResponse::ProveBatch(resp),
            Err(message) => RpcResponse::Error { message },
        },
    }
}
