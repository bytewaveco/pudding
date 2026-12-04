use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Debug;
use std::hash::Hash;

/// Exploration completeness status, mirroring `@bytewaveco/pudding/model`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Coverage {
    Exhaustive,
    Bounded,
}

#[derive(Debug, Clone)]
pub struct ModelViolation {
    pub property: String,
    pub kind: &'static str,
    pub trace: Vec<String>,
    pub detail: String,
}

#[derive(Debug, Clone)]
pub struct ModelReport {
    pub coverage: Coverage,
    pub states_explored: usize,
    pub transitions_explored: usize,
    pub unused_actions: Vec<String>,
    pub violations: Vec<ModelViolation>,
}

impl ModelReport {
    pub fn ok(&self) -> bool {
        self.violations.is_empty()
    }
}

type ActionFn<S> = Box<dyn Fn(&S) -> Vec<(String, S)>>;
type PredFn<S> = Box<dyn Fn(&S) -> bool>;
type TransFn<S> = Box<dyn Fn(&S, &S) -> bool>;
type ViewFn<S> = Box<dyn Fn(&S) -> String>;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum StateKey<S> {
    Raw(S),
    Viewed(String),
}

#[derive(Debug, Clone)]
struct Edge {
    action: String,
    label: String,
    to: usize,
}

/// Explicit-state transition-system model checker (BFS + Tarjan SCC),
/// mirroring `@bytewaveco/pudding/model`.
pub struct Model<S> {
    name: String,
    init: Vec<S>,
    actions: Vec<(String, ActionFn<S>)>,
    constraint: Option<PredFn<S>>,
    view: Option<ViewFn<S>>,
    invariants: Vec<(String, PredFn<S>)>,
    transitions: Vec<(String, TransFn<S>)>,
    reachable: Vec<(String, PredFn<S>)>,
    can_reach: Vec<(String, PredFn<S>, PredFn<S>)>,
    terminal: Option<PredFn<S>>,
    eventually: Vec<(String, PredFn<S>)>,
    leads_to: Vec<(String, PredFn<S>, PredFn<S>)>,
    weak_fair: HashSet<String>,
    weak_fair_all: bool,
    strong_fair: HashSet<String>,
    strong_fair_all: bool,
    max_states: usize,
    max_depth: usize,
    strict: bool,
}

impl<S: Clone + Eq + Hash + Debug> Model<S> {
    pub fn new(name: impl Into<String>, init: S) -> Self {
        Self::new_many(name, vec![init])
    }

    pub fn new_many(name: impl Into<String>, init: Vec<S>) -> Self {
        Self {
            name: name.into(),
            init,
            actions: Vec::new(),
            constraint: None,
            view: None,
            invariants: Vec::new(),
            transitions: Vec::new(),
            reachable: Vec::new(),
            can_reach: Vec::new(),
            terminal: None,
            eventually: Vec::new(),
            leads_to: Vec::new(),
            weak_fair: HashSet::new(),
            weak_fair_all: false,
            strong_fair: HashSet::new(),
            strong_fair_all: false,
            max_states: 50_000,
            max_depth: 500,
            strict: false,
        }
    }

    pub fn action<F>(mut self, name: impl Into<String>, f: F) -> Self
    where
        F: Fn(&S) -> Option<S> + 'static,
    {
        let label = name.into();
        let label_clone = label.clone();
        self.actions.push((
            label,
            Box::new(move |s| f(s).into_iter().map(|next| (label_clone.clone(), next)).collect()),
        ));
        self
    }

    pub fn branch_action<F>(mut self, name: impl Into<String>, f: F) -> Self
    where
        F: Fn(&S) -> Vec<S> + 'static,
    {
        let label = name.into();
        let label_clone = label.clone();
        self.actions.push((
            label,
            Box::new(move |s| {
                f(s).into_iter()
                    .enumerate()
                    .map(|(i, next)| (format!("{label_clone}#{i}"), next))
                    .collect()
            }),
        ));
        self
    }

    /// Prune states outside `pred`. Pruning marks exploration `Bounded` so liveness
    /// properties are not falsely assumed on truncated state spaces.
    pub fn constraint<F>(mut self, pred: F) -> Self
    where
        F: Fn(&S) -> bool + 'static,
    {
        self.constraint = Some(Box::new(pred));
        self
    }

    /// Symmetry projection: deduplicate states that project to the same view value.
    /// The view must preserve equivalence for all checked properties and transitions.
    pub fn view<K, F>(mut self, f: F) -> Self
    where
        K: Debug + 'static,
        F: Fn(&S) -> K + 'static,
    {
        self.view = Some(Box::new(move |s| format!("{:?}", f(s))));
        self
    }

    pub fn invariant<F>(mut self, name: impl Into<String>, pred: F) -> Self
    where
        F: Fn(&S) -> bool + 'static,
    {
        self.invariants.push((name.into(), Box::new(pred)));
        self
    }

    pub fn transition<F>(mut self, name: impl Into<String>, pred: F) -> Self
    where
        F: Fn(&S, &S) -> bool + 'static,
    {
        self.transitions.push((name.into(), Box::new(pred)));
        self
    }

    /// Assert that at least one reachable state satisfies `pred`.
    pub fn reachable<F>(mut self, name: impl Into<String>, pred: F) -> Self
    where
        F: Fn(&S) -> bool + 'static,
    {
        self.reachable.push((name.into(), Box::new(pred)));
        self
    }

    /// Assert that from every reachable state satisfying `from`, some path reaches a state
    /// satisfying `to`.
    pub fn can_reach<F, G>(mut self, name: impl Into<String>, from: F, to: G) -> Self
    where
        F: Fn(&S) -> bool + 'static,
        G: Fn(&S) -> bool + 'static,
    {
        self.can_reach.push((name.into(), Box::new(from), Box::new(to)));
        self
    }

    pub fn terminal<F>(mut self, pred: F) -> Self
    where
        F: Fn(&S) -> bool + 'static,
    {
        self.terminal = Some(Box::new(pred));
        self
    }

    pub fn eventually<F>(mut self, name: impl Into<String>, pred: F) -> Self
    where
        F: Fn(&S) -> bool + 'static,
    {
        self.eventually.push((name.into(), Box::new(pred)));
        self
    }

    /// Assert `from ~> to`: from every reachable state satisfying `from`, every (fair)
    /// execution eventually reaches a state satisfying `to`.
    pub fn leads_to<F, G>(mut self, name: impl Into<String>, from: F, to: G) -> Self
    where
        F: Fn(&S) -> bool + 'static,
        G: Fn(&S) -> bool + 'static,
    {
        self.leads_to.push((name.into(), Box::new(from), Box::new(to)));
        self
    }

    /// Assume weak fairness (`WF(a)`) for the named actions: an action that remains
    /// continuously enabled on a cycle must eventually be taken.
    pub fn weak_fair<I, T>(mut self, actions: I) -> Self
    where
        I: IntoIterator<Item = T>,
        T: Into<String>,
    {
        for a in actions {
            self.weak_fair.insert(a.into());
        }
        self
    }

    /// Assume weak fairness for every registered action.
    pub fn weak_fair_all(mut self) -> Self {
        self.weak_fair_all = true;
        self
    }

    /// Assume strong fairness (`SF(a)`) for the named actions: an action that is
    /// enabled infinitely often on a cycle must eventually be taken.
    pub fn strong_fair<I, T>(mut self, actions: I) -> Self
    where
        I: IntoIterator<Item = T>,
        T: Into<String>,
    {
        for a in actions {
            self.strong_fair.insert(a.into());
        }
        self
    }

    /// Assume strong fairness for every registered action.
    pub fn strong_fair_all(mut self) -> Self {
        self.strong_fair_all = true;
        self
    }

    pub fn max_states(mut self, n: usize) -> Self {
        self.max_states = n;
        self
    }

    pub fn max_depth(mut self, n: usize) -> Self {
        self.max_depth = n;
        self
    }

    pub fn strict(mut self, strict: bool) -> Self {
        self.strict = strict;
        self
    }

    fn key_of(&self, state: &S) -> StateKey<S> {
        match &self.view {
            Some(vf) => StateKey::Viewed(vf(state)),
            None => StateKey::Raw(state.clone()),
        }
    }

    pub fn check(&self) -> ModelReport {
        let mut states: Vec<S> = Vec::new();
        let mut init_ids: Vec<usize> = Vec::new();
        let mut id_of: HashMap<StateKey<S>, usize> = HashMap::new();
        let mut parent: Vec<Option<(usize, String)>> = Vec::new();
        let mut depth_of: Vec<usize> = Vec::new();
        let mut edges: Vec<Vec<Edge>> = Vec::new();
        let mut queue: VecDeque<usize> = VecDeque::new();
        let mut bounded = false;
        let mut any_valid_init = false;

        for init_state in &self.init {
            if let Some(c) = &self.constraint
                && !c(init_state)
            {
                bounded = true;
                continue;
            }
            any_valid_init = true;
            let key = self.key_of(init_state);
            if let Some(&existing) = id_of.get(&key) {
                if !init_ids.contains(&existing) {
                    init_ids.push(existing);
                }
            } else {
                if states.len() >= self.max_states {
                    bounded = true;
                    break;
                }
                let id = states.len();
                states.push(init_state.clone());
                init_ids.push(id);
                id_of.insert(key, id);
                parent.push(None);
                depth_of.push(0);
                edges.push(Vec::new());
                queue.push_back(id);
            }
        }

        let mut violations = Vec::new();
        if !any_valid_init {
            violations.push(ModelViolation {
                property: self.name.clone(),
                kind: "config-error",
                trace: Vec::new(),
                detail: if self.init.is_empty() {
                    "model has no initial states".to_string()
                } else {
                    "model constraint rejected every initial state".to_string()
                },
            });
        }
        let registered_actions: HashSet<&str> =
            self.actions.iter().map(|(n, _)| n.as_str()).collect();
        for name in &self.weak_fair {
            if !registered_actions.contains(name.as_str()) {
                violations.push(ModelViolation {
                    property: name.clone(),
                    kind: "config-error",
                    trace: Vec::new(),
                    detail: format!("weak_fair references unknown action `{name}`"),
                });
            }
        }
        for name in &self.strong_fair {
            if !registered_actions.contains(name.as_str()) {
                violations.push(ModelViolation {
                    property: name.clone(),
                    kind: "config-error",
                    trace: Vec::new(),
                    detail: format!("strong_fair references unknown action `{name}`"),
                });
            }
        }
        let mut seen_inv_fail: HashSet<String> = HashSet::new();
        let mut seen_trans_fail: HashSet<String> = HashSet::new();
        let mut used_actions: HashSet<String> = HashSet::new();
        let mut transitions_explored = 0usize;

        let trace_to =
            |mut id: usize, parent: &[Option<(usize, String)>], states: &[S]| -> Vec<String> {
                let mut steps = Vec::new();
                while let Some((prev, act)) = &parent[id] {
                    steps.push(format!("{act} -> {:?}", states[id]));
                    id = *prev;
                }
                steps.push(format!("init -> {:?}", states[id]));
                steps.reverse();
                steps
            };

        while let Some(u) = queue.pop_front() {
            let cur = states[u].clone();
            let d = depth_of[u];

            for (name, pred) in &self.invariants {
                if !seen_inv_fail.contains(name) && !pred(&cur) {
                    seen_inv_fail.insert(name.clone());
                    violations.push(ModelViolation {
                        property: name.clone(),
                        kind: "invariant",
                        trace: trace_to(u, &parent, &states),
                        detail: format!("state violated invariant: {cur:?}"),
                    });
                }
            }

            if d >= self.max_depth {
                bounded = true;
                continue;
            }

            let mut outgoing = Vec::new();
            let mut pruned_here = false;
            for (act_name, act_fn) in &self.actions {
                for (label, next) in act_fn(&cur) {
                    used_actions.insert(act_name.clone());
                    if let Some(c) = &self.constraint
                        && !c(&next)
                    {
                        bounded = true;
                        pruned_here = true;
                        continue;
                    }
                    transitions_explored += 1;
                    for (tname, tpred) in &self.transitions {
                        if !seen_trans_fail.contains(tname) && !tpred(&cur, &next) {
                            seen_trans_fail.insert(tname.clone());
                            let mut tr = trace_to(u, &parent, &states);
                            tr.push(format!("{label} -> {next:?}"));
                            violations.push(ModelViolation {
                                property: tname.clone(),
                                kind: "transition",
                                trace: tr,
                                detail: format!("transition `{label}` violated `{tname}`"),
                            });
                        }
                    }

                    let next_key = self.key_of(&next);
                    let v = if let Some(&existing) = id_of.get(&next_key) {
                        existing
                    } else if states.len() >= self.max_states {
                        bounded = true;
                        pruned_here = true;
                        continue;
                    } else {
                        let id = states.len();
                        states.push(next);
                        id_of.insert(next_key, id);
                        parent.push(Some((u, label.clone())));
                        depth_of.push(d + 1);
                        edges.push(Vec::new());
                        queue.push_back(id);
                        id
                    };
                    outgoing.push(Edge {
                        action: act_name.clone(),
                        label,
                        to: v,
                    });
                }
            }

            if outgoing.is_empty()
                && !pruned_here
                && let Some(term) = &self.terminal
                && !term(&cur)
            {
                violations.push(ModelViolation {
                    property: "deadlockFree".into(),
                    kind: "deadlock",
                    trace: trace_to(u, &parent, &states),
                    detail: format!("non-terminal deadlock state: {cur:?}"),
                });
            }
            edges[u] = outgoing;
        }

        let coverage = if bounded {
            Coverage::Bounded
        } else {
            Coverage::Exhaustive
        };

        let weak_fair_actions: Vec<String> = if self.weak_fair_all {
            self.actions.iter().map(|(n, _)| n.clone()).collect()
        } else {
            self.weak_fair.iter().cloned().collect()
        };
        let strong_fair_actions: Vec<String> = if self.strong_fair_all {
            self.actions.iter().map(|(n, _)| n.clone()).collect()
        } else {
            self.strong_fair.iter().cloned().collect()
        };

        if coverage == Coverage::Exhaustive {
            for (rname, pred) in &self.reachable {
                if !states.iter().any(|s| pred(s)) {
                    violations.push(ModelViolation {
                        property: rname.clone(),
                        kind: "reachable",
                        trace: Vec::new(),
                        detail: format!(
                            "no reachable state satisfied `{rname}` across {} explored states",
                            states.len()
                        ),
                    });
                }
            }

            // `can_reach`: from every state matching `from`, some path reaches `to`.
            if !self.can_reach.is_empty() {
                let mut rev: Vec<Vec<usize>> = vec![Vec::new(); states.len()];
                for (u, outs) in edges.iter().enumerate() {
                    for e in outs {
                        rev[e.to].push(u);
                    }
                }
                for (cname, from_pred, to_pred) in &self.can_reach {
                    let mut good = vec![false; states.len()];
                    let mut rq = VecDeque::new();
                    for (i, s) in states.iter().enumerate() {
                        if to_pred(s) {
                            good[i] = true;
                            rq.push_back(i);
                        }
                    }
                    while let Some(v) = rq.pop_front() {
                        for &p in &rev[v] {
                            if !good[p] {
                                good[p] = true;
                                rq.push_back(p);
                            }
                        }
                    }
                    let mut matched_from = false;
                    for (u, s) in states.iter().enumerate() {
                        if from_pred(s) {
                            matched_from = true;
                            if !good[u] {
                                violations.push(ModelViolation {
                                    property: cname.clone(),
                                    kind: "can-reach",
                                    trace: trace_to(u, &parent, &states),
                                    detail: format!(
                                        "state matched `from` of `{cname}` but cannot reach `to`: {s:?}"
                                    ),
                                });
                                break;
                            }
                        }
                    }
                    if !matched_from {
                        violations.push(ModelViolation {
                            property: cname.clone(),
                            kind: "vacuous",
                            trace: Vec::new(),
                            detail: format!(
                                "can_reach `{cname}` is vacuous: no reachable state matched `from`"
                            ),
                        });
                    }
                }
            }

            // Liveness (`eventually`): forward BFS from `init` staying inside `!pred`,
            // so states only reachable after satisfying `pred` cannot cause false counterexamples.
            for (ename, pred) in &self.eventually {
                let not_q: Vec<bool> = states.iter().map(|s| !pred(s)).collect();
                let mut active = vec![false; states.len()];
                let mut avoid_parent: Vec<Option<(usize, String)>> = vec![None; states.len()];
                let mut eq = VecDeque::new();
                for &init_id in &init_ids {
                    if not_q[init_id] && !active[init_id] {
                        active[init_id] = true;
                        eq.push_back(init_id);
                    }
                }
                while let Some(u) = eq.pop_front() {
                    for e in &edges[u] {
                        if not_q[e.to] && !active[e.to] {
                            active[e.to] = true;
                            avoid_parent[e.to] = Some((u, e.label.clone()));
                            eq.push_back(e.to);
                        }
                    }
                }
                if let Some(cex) = find_liveness_counterexample(
                    states.len(),
                    &edges,
                    &active,
                    &weak_fair_actions,
                    &strong_fair_actions,
                ) {
                    let mut tr = trace_to(cex.witness, &avoid_parent, &states);
                    if let Some(cycle_scc) = cex.cycle_scc {
                        append_lasso_cycle(
                            &mut tr,
                            cex.witness,
                            &cycle_scc,
                            &edges,
                            &states,
                            &weak_fair_actions,
                            &strong_fair_actions,
                        );
                    } else {
                        tr.push(format!("(halts without satisfying `{ename}`)"));
                    }
                    violations.push(ModelViolation {
                        property: ename.clone(),
                        kind: "eventually",
                        trace: tr,
                        detail: format!("liveness property `{ename}` failed"),
                    });
                }
            }

            // Liveness (`leads_to`: P ~> Q) via forward BFS from `P && !Q` inside `!Q`, then SCCs
            for (lname, from_pred, to_pred) in &self.leads_to {
                let mut matched_from = false;
                let not_q: Vec<bool> = states.iter().map(|s| !to_pred(s)).collect();
                let mut active = vec![false; states.len()];
                let mut lq = VecDeque::new();
                let mut trigger_parent: Vec<Option<(usize, String)>> = vec![None; states.len()];
                let mut trigger_root: Vec<Option<usize>> = vec![None; states.len()];

                for (i, s) in states.iter().enumerate() {
                    if from_pred(s) {
                        matched_from = true;
                        if not_q[i] {
                            active[i] = true;
                            trigger_root[i] = Some(i);
                            lq.push_back(i);
                        }
                    }
                }
                if !matched_from {
                    violations.push(ModelViolation {
                        property: lname.clone(),
                        kind: "vacuous",
                        trace: Vec::new(),
                        detail: format!(
                            "leads_to `{lname}` is vacuous: no reachable state matched `from`"
                        ),
                    });
                    continue;
                }
                while let Some(u) = lq.pop_front() {
                    for e in &edges[u] {
                        if not_q[e.to] && !active[e.to] {
                            active[e.to] = true;
                            trigger_parent[e.to] = Some((u, e.label.clone()));
                            trigger_root[e.to] = trigger_root[u];
                            lq.push_back(e.to);
                        }
                    }
                }

                if let Some(cex) = find_liveness_counterexample(
                    states.len(),
                    &edges,
                    &active,
                    &weak_fair_actions,
                    &strong_fair_actions,
                ) {
                    let root = trigger_root[cex.witness].unwrap_or(cex.witness);
                    let mut tr = trace_to(root, &parent, &states);
                    let mut suffix = Vec::new();
                    let mut cur = cex.witness;
                    while cur != root {
                        if let Some((prev, lbl)) = &trigger_parent[cur] {
                            suffix.push(format!("{lbl} -> {:?}", states[cur]));
                            cur = *prev;
                        } else {
                            break;
                        }
                    }
                    suffix.reverse();
                    tr.extend(suffix);
                    if let Some(cycle_scc) = cex.cycle_scc {
                        append_lasso_cycle(
                            &mut tr,
                            cex.witness,
                            &cycle_scc,
                            &edges,
                            &states,
                            &weak_fair_actions,
                            &strong_fair_actions,
                        );
                    } else {
                        tr.push(format!("(halts after trigger without satisfying `{lname}`)"));
                    }
                    violations.push(ModelViolation {
                        property: lname.clone(),
                        kind: "leads-to",
                        trace: tr,
                        detail: format!("leads-to property `{lname}` failed"),
                    });
                }
            }
        } else if self.strict {
            violations.push(ModelViolation {
                property: self.name.clone(),
                kind: "bounded",
                trace: Vec::new(),
                detail: format!(
                    "model `{}` hit exploration limit (strict mode requires exhaustive exploration)",
                    self.name
                ),
            });
        }

        let unused_actions = self
            .actions
            .iter()
            .map(|(n, _)| n.clone())
            .filter(|n| !used_actions.contains(n))
            .collect();

        ModelReport {
            coverage,
            states_explored: states.len(),
            transitions_explored,
            unused_actions,
            violations,
        }
    }

    pub fn assert(&self) -> ModelReport {
        let report = self.check();
        if !report.ok() {
            let mut msg = format!("Model `{}` failed:\n", self.name);
            for v in &report.violations {
                msg.push_str(&format!("\n  [{}] {}: {}\n", v.kind, v.property, v.detail));
                for step in &v.trace {
                    msg.push_str(&format!("    {step}\n"));
                }
            }
            panic!("{msg}");
        }
        report
    }
}

struct LivenessCex {
    witness: usize,
    cycle_scc: Option<Vec<usize>>,
}

fn action_enabled_non_stuttering(u: usize, action: &str, edges: &[Vec<Edge>]) -> bool {
    edges[u].iter().any(|e| e.action == action && e.to != u)
}

fn find_liveness_counterexample(
    n: usize,
    edges: &[Vec<Edge>],
    active: &[bool],
    weak_fair: &[String],
    strong_fair: &[String],
) -> Option<LivenessCex> {
    let mut worklist: VecDeque<Vec<usize>> = tarjan_sccs(n, edges, active).into();

    while let Some(scc) = worklist.pop_front() {
        let is_dead_end = scc.len() == 1 && edges[scc[0]].is_empty();
        if is_dead_end {
            return Some(LivenessCex {
                witness: scc[0],
                cycle_scc: None,
            });
        }
        let is_cycle = scc.len() > 1
            || (scc.len() == 1 && edges[scc[0]].iter().any(|e| e.to == scc[0]));
        if !is_cycle {
            continue;
        }
        if !is_weakly_fair_scc(&scc, edges, weak_fair) {
            continue;
        }

        // Strong fairness decomposition: if any strong-fair action is non-stuttering
        // enabled at some state in `scc` but never taken as a non-stuttering step
        // inside `scc`, no fair cycle may visit states where that action is enabled.
        if !strong_fair.is_empty() {
            let in_scc: HashSet<usize> = scc.iter().copied().collect();
            let mut violated_sf: Vec<&String> = Vec::new();
            for action in strong_fair {
                let enabled_somewhere = scc
                    .iter()
                    .any(|&u| action_enabled_non_stuttering(u, action, edges));
                if !enabled_somewhere {
                    continue;
                }
                let taken_inside = scc.iter().any(|&u| {
                    edges[u]
                        .iter()
                        .any(|e| &e.action == action && e.to != u && in_scc.contains(&e.to))
                });
                if !taken_inside {
                    violated_sf.push(action);
                }
            }
            if !violated_sf.is_empty() {
                let mut sub_active = vec![false; n];
                for &u in &scc {
                    let blocked = violated_sf
                        .iter()
                        .any(|a| action_enabled_non_stuttering(u, a, edges));
                    if !blocked {
                        sub_active[u] = true;
                    }
                }
                for sub_scc in tarjan_sccs(n, edges, &sub_active) {
                    worklist.push_back(sub_scc);
                }
                continue;
            }
        }

        let witness = scc[0];
        return Some(LivenessCex {
            witness,
            cycle_scc: Some(scc),
        });
    }
    None
}

fn shortest_path_in_scc(
    from: usize,
    target: usize,
    require_non_empty: bool,
    in_scc: &HashSet<usize>,
    edges: &[Vec<Edge>],
) -> Option<Vec<(String, String, usize)>> {
    if !require_non_empty && from == target {
        return Some(Vec::new());
    }
    let mut prev: HashMap<usize, (usize, String, String)> = HashMap::new();
    let mut q = VecDeque::new();
    for e in &edges[from] {
        if in_scc.contains(&e.to) && !prev.contains_key(&e.to) {
            prev.insert(e.to, (from, e.action.clone(), e.label.clone()));
            q.push_back(e.to);
        }
    }
    while let Some(u) = q.pop_front() {
        if u == target {
            break;
        }
        for e in &edges[u] {
            if in_scc.contains(&e.to) && !prev.contains_key(&e.to) {
                prev.insert(e.to, (u, e.action.clone(), e.label.clone()));
                q.push_back(e.to);
            }
        }
    }
    if !prev.contains_key(&target) {
        return None;
    }
    let mut steps = Vec::new();
    let mut cur = target;
    loop {
        let (p, act, lbl) = prev.get(&cur)?.clone();
        steps.push((act, lbl, cur));
        cur = p;
        if cur == from {
            break;
        }
    }
    steps.reverse();
    Some(steps)
}

fn append_lasso_cycle<S: Debug>(
    trace: &mut Vec<String>,
    start: usize,
    scc: &[usize],
    edges: &[Vec<Edge>],
    states: &[S],
    weak_fair: &[String],
    strong_fair: &[String],
) {
    let in_scc: HashSet<usize> = scc.iter().copied().collect();
    let mut cur = start;
    let mut walk: Vec<(String, usize)> = Vec::new();
    let mut visited: HashSet<usize> = HashSet::new();
    visited.insert(start);
    let mut taken_non_stuttering: HashSet<String> = HashSet::new();

    let push_path = |path: Vec<(String, String, usize)>,
                     cur: &mut usize,
                     walk: &mut Vec<(String, usize)>,
                     visited: &mut HashSet<usize>,
                     taken: &mut HashSet<String>| {
        for (act, lbl, to) in path {
            if to != *cur {
                taken.insert(act);
            }
            walk.push((lbl, to));
            visited.insert(to);
            *cur = to;
        }
    };

    // Ensure every strong-fair action enabled anywhere in `scc` is taken on a non-stuttering
    // internal edge of the closed walk.
    for action in strong_fair {
        if taken_non_stuttering.contains(action) {
            continue;
        }
        let enabled_anywhere = scc
            .iter()
            .any(|&u| action_enabled_non_stuttering(u, action, edges));
        if !enabled_anywhere {
            continue;
        }
        if let Some((src, edge)) = scc.iter().find_map(|&u| {
            edges[u]
                .iter()
                .find(|e| &e.action == action && e.to != u && in_scc.contains(&e.to))
                .map(|e| (u, e))
        }) && let Some(path) = shortest_path_in_scc(cur, src, false, &in_scc, edges)
        {
            push_path(
                path,
                &mut cur,
                &mut walk,
                &mut visited,
                &mut taken_non_stuttering,
            );
            taken_non_stuttering.insert(edge.action.clone());
            walk.push((edge.label.clone(), edge.to));
            visited.insert(edge.to);
            cur = edge.to;
        }
    }

    // Ensure every weak-fair action is either disabled at some visited state on the walk
    // or taken on a non-stuttering internal edge of the walk.
    for action in weak_fair {
        if taken_non_stuttering.contains(action) {
            continue;
        }
        let disabled_on_walk = visited
            .iter()
            .any(|&u| !action_enabled_non_stuttering(u, action, edges));
        if disabled_on_walk {
            continue;
        }
        if let Some(&disabling_node) = scc
            .iter()
            .find(|&&u| !action_enabled_non_stuttering(u, action, edges))
        {
            if let Some(path) = shortest_path_in_scc(cur, disabling_node, false, &in_scc, edges) {
                push_path(
                    path,
                    &mut cur,
                    &mut walk,
                    &mut visited,
                    &mut taken_non_stuttering,
                );
            }
        } else if let Some((src, edge)) = scc.iter().find_map(|&u| {
            edges[u]
                .iter()
                .find(|e| &e.action == action && e.to != u && in_scc.contains(&e.to))
                .map(|e| (u, e))
        }) && let Some(path) = shortest_path_in_scc(cur, src, false, &in_scc, edges)
        {
            push_path(
                path,
                &mut cur,
                &mut walk,
                &mut visited,
                &mut taken_non_stuttering,
            );
            taken_non_stuttering.insert(edge.action.clone());
            walk.push((edge.label.clone(), edge.to));
            visited.insert(edge.to);
            cur = edge.to;
        }
    }

    // Close the walk back to `start` (ensuring at least one step).
    let need_non_empty = walk.is_empty();
    if let Some(back) = shortest_path_in_scc(cur, start, need_non_empty, &in_scc, edges) {
        push_path(
            back,
            &mut cur,
            &mut walk,
            &mut visited,
            &mut taken_non_stuttering,
        );
    }

    if !walk.is_empty() {
        let mut steps: Vec<String> = walk
            .into_iter()
            .map(|(lbl, to)| format!("[cycle] {lbl} -> {:?}", states[to]))
            .collect();
        if let Some(last) = steps.last_mut() {
            last.push_str(" (loops)");
        }
        trace.extend(steps);
    } else {
        trace.push("[cycle] (loops within SCC)".into());
    }
}

fn is_weakly_fair_scc(scc: &[usize], edges: &[Vec<Edge>], fair_actions: &[String]) -> bool {
    if fair_actions.is_empty() {
        return true;
    }
    let in_scc: HashSet<usize> = scc.iter().copied().collect();
    for action in fair_actions {
        let enabled_everywhere = scc
            .iter()
            .all(|&u| action_enabled_non_stuttering(u, action, edges));
        if !enabled_everywhere {
            continue;
        }
        let taken_inside = scc.iter().any(|&u| {
            edges[u]
                .iter()
                .any(|e| &e.action == action && e.to != u && in_scc.contains(&e.to))
        });
        if !taken_inside {
            return false;
        }
    }
    true
}

fn tarjan_sccs(n: usize, edges: &[Vec<Edge>], active: &[bool]) -> Vec<Vec<usize>> {
    let mut index = 0usize;
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if !active[start] || indices[start].is_some() {
            continue;
        }
        indices[start] = Some(index);
        lowlink[start] = index;
        index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, ei)) = call_stack.last_mut() {
            let v = *v;
            if *ei < edges[v].len() {
                let w = edges[v][*ei].to;
                *ei += 1;
                if !active[w] {
                    continue;
                }
                if indices[w].is_none() {
                    indices[w] = Some(index);
                    lowlink[w] = index;
                    index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(indices[w].unwrap());
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
                if lowlink[v] == indices[v].unwrap() {
                    let mut scc = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(scc);
                }
            }
        }
    }
    sccs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reachable_can_reach_and_leads_to_pass_and_fail_accurately() {
        let passing = Model::new("retry-fair", 0u8)
            .action("start", |&s| (s == 0).then_some(1))
            .action("retry", |&s| (s == 1).then_some(1))
            .action("finish", |&s| (s == 1).then_some(2))
            .terminal(|&s| s == 2)
            .reachable("reaches done", |&s| s == 2)
            .can_reach("active can finish", |&s| s == 1, |&s| s == 2)
            .leads_to("active leads to done", |&s| s == 1, |&s| s == 2)
            .weak_fair(["finish"])
            .strict(true)
            .check();
        assert!(passing.ok(), "expected fair model to pass: {:?}", passing.violations);
        assert_eq!(passing.coverage, Coverage::Exhaustive);
        assert!(passing.unused_actions.is_empty());

        // Without weak fairness on `finish`, the `retry` self-loop produces a concrete lasso cycle.
        let unfair = Model::new("retry-unfair", 0u8)
            .action("start", |&s| (s == 0).then_some(1))
            .action("retry", |&s| (s == 1).then_some(1))
            .action("finish", |&s| (s == 1).then_some(2))
            .leads_to("active leads to done", |&s| s == 1, |&s| s == 2)
            .check();
        assert!(!unfair.ok());
        assert_eq!(unfair.violations[0].kind, "leads-to");
        assert!(
            unfair.violations[0].trace.iter().any(|l| l.contains("[cycle] retry")),
            "expected concrete lasso cycle trace, got {:?}",
            unfair.violations[0].trace
        );
    }

    #[test]
    fn strong_fair_rules_out_intermittent_starvation_but_catches_truly_fair_subcycle() {
        // 0 <-> 1 oscillate; `finish` is only enabled at state 1 (intermittently enabled!).
        // Weak fairness does NOT rule out 0 <-> 1, because `finish` is disabled at 0.
        // Strong fairness DOES rule out 0 <-> 1, because `finish` is enabled infinitely often!
        let weak_only = Model::new("intermittent-weak", 0u8)
            .action("to_ready", |&s| (s == 0).then_some(1))
            .action("backoff", |&s| (s == 1).then_some(0))
            .action("finish", |&s| (s == 1).then_some(2))
            .eventually("reaches done", |&s| s == 2)
            .weak_fair(["finish"])
            .check();
        assert!(!weak_only.ok());
        assert!(weak_only.violations[0].trace.iter().any(|l| l.contains("[cycle]")));

        let strong = Model::new("intermittent-strong", 0u8)
            .action("to_ready", |&s| (s == 0).then_some(1))
            .action("backoff", |&s| (s == 1).then_some(0))
            .action("finish", |&s| (s == 1).then_some(2))
            .eventually("reaches done", |&s| s == 2)
            .strong_fair(["finish"])
            .strict(true)
            .check();
        assert!(strong.ok(), "strong fairness should rule out 0 <-> 1: {:?}", strong.violations);

        // Add a sub-cycle 0 -> 0 where `finish` is NEVER enabled: even under strong fairness,
        // staying at 0 forever is fair and must still fail `eventually`.
        let subcycle = Model::new("intermittent-strong-subcycle", 0u8)
            .action("idle", |&s| (s == 0).then_some(0))
            .action("to_ready", |&s| (s == 0).then_some(1))
            .action("backoff", |&s| (s == 1).then_some(0))
            .action("finish", |&s| (s == 1).then_some(2))
            .eventually("reaches done", |&s| s == 2)
            .strong_fair(["finish"])
            .check();
        assert!(!subcycle.ok());
        assert!(subcycle.violations[0].trace.iter().any(|l| l.contains("[cycle] idle")));
    }

    #[test]
    fn view_collapses_symmetric_states_and_constraint_marks_bounded() {
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        struct S {
            phase: u8,
            trace_id: u64,
        }

        // Without `view`, trace_id grows unboundedly. With `view(|s| s.phase)`, there are only 2 states!
        let reduced = Model::new("sym", S { phase: 0, trace_id: 0 })
            .action("flip", |s| {
                Some(S {
                    phase: 1 - s.phase,
                    trace_id: s.trace_id + 1,
                })
            })
            .view(|s| s.phase)
            .invariant("valid phase", |s| s.phase <= 1)
            .strict(true)
            .check();
        assert!(reduced.ok(), "{:?}", reduced.violations);
        assert_eq!(reduced.coverage, Coverage::Exhaustive);
        assert_eq!(reduced.states_explored, 2);

        let constrained = Model::new("counter", 0u8)
            .action("inc", |&s| Some(s.saturating_add(1)))
            .constraint(|&s| s <= 5)
            .invariant("in range", |&s| s <= 5)
            .check();
        assert!(constrained.ok());
        assert_eq!(constrained.coverage, Coverage::Bounded);
        assert_eq!(constrained.states_explored, 6);
    }

    #[test]
    fn eventually_passes_for_milestone_state_and_catches_unknown_fairness_and_deadlock_under_constraint() {
        // 0 -> 1 (milestone) -> 2 <-> 2: every execution visits 1, so eventually(s == 1) holds!
        let milestone = Model::new("milestone", 0u8)
            .action("hit", |&s| (s == 0).then_some(1))
            .action("leave", |&s| (s == 1).then_some(2))
            .action("loop_after", |&s| (s == 2).then_some(2))
            .eventually("hits milestone", |&s| s == 1)
            .strict(true)
            .check();
        assert!(milestone.ok(), "milestone eventually should hold: {:?}", milestone.violations);

        // Unknown action name in weak_fair / strong_fair must report config-error.
        let bad_fair = Model::new("bad-fair", 0u8)
            .action("tick", |&s| Some(s))
            .weak_fair(["typo_action"])
            .check();
        assert!(!bad_fair.ok());
        assert_eq!(bad_fair.violations[0].kind, "config-error");

        // Deadlock on a state with zero pruned transitions must still be caught even when
        // another state was pruned by `constraint`.
        let dl_with_constraint = Model::new("dl-pruned", 0u8)
            .action("go_big", |&s| (s == 0).then_some(10))
            .action("go_dead", |&s| (s == 0).then_some(1))
            .constraint(|&s| s <= 5)
            .terminal(|&s| s == 2)
            .check();
        assert!(!dl_with_constraint.ok());
        assert!(
            dl_with_constraint.violations.iter().any(|v| v.kind == "deadlock"),
            "expected deadlock at state 1 despite constraint pruning at state 0: {:?}",
            dl_with_constraint.violations
        );

        // Fair lasso cycle must witness weak fairness (visit disabling node 0, not just self-loop 1->1).
        let fair_walk = Model::new("fair-walk", 0u8)
            .action("to_1", |&s| (s == 0).then_some(1))
            .action("spin_1", |&s| (s == 1).then_some(1))
            .action("to_0", |&s| (s == 1).then_some(0))
            .action("finish", |&s| (s == 1).then_some(2))
            .eventually("reaches 2", |&s| s == 2)
            .weak_fair(["finish"])
            .check();
        assert!(!fair_walk.ok());
        let trace = &fair_walk.violations[0].trace;
        assert!(
            trace.iter().any(|l| l.contains("[cycle] to_0") || l.contains("[cycle] to_1")),
            "expected fair lasso walk to leave state 1 where finish is enabled: {trace:?}"
        );

        // Vacuous leads_to (no state matches `from`) must be flagged.
        let vacuous = Model::new("vacuous-lt", 0u8)
            .action("stay", |&s| Some(s))
            .leads_to("impossible trigger", |&s| s == 9, |&s| s == 10)
            .check();
        assert!(!vacuous.ok());
        assert_eq!(vacuous.violations[0].kind, "vacuous");

        // Empty initial states (or all rejected by constraint) must fail with config-error.
        let empty_init = Model::<u8>::new_many("empty-init", vec![])
            .eventually("anything", |&s| s == 1)
            .strict(true)
            .check();
        assert!(!empty_init.ok());
        assert_eq!(empty_init.violations[0].kind, "config-error");

        let all_pruned = Model::new("all-pruned", 0u8)
            .constraint(|&s| s > 0)
            .check();
        assert!(!all_pruned.ok());
        assert_eq!(all_pruned.violations[0].kind, "config-error");
    }
}
