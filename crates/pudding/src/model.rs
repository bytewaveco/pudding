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
        let mut id_of: HashMap<StateKey<S>, usize> = HashMap::new();
        let mut parent: Vec<Option<(usize, String)>> = Vec::new();
        let mut depth_of: Vec<usize> = Vec::new();
        let mut edges: Vec<Vec<Edge>> = Vec::new();
        let mut queue: VecDeque<usize> = VecDeque::new();
        let mut bounded = false;

        for init_state in &self.init {
            if let Some(c) = &self.constraint
                && !c(init_state)
            {
                bounded = true;
                continue;
            }
            let key = self.key_of(init_state);
            if !id_of.contains_key(&key) {
                let id = states.len();
                states.push(init_state.clone());
                id_of.insert(key, id);
                parent.push(None);
                depth_of.push(0);
                edges.push(Vec::new());
                queue.push_back(id);
            }
        }

        let mut violations = Vec::new();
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
            for (act_name, act_fn) in &self.actions {
                for (label, next) in act_fn(&cur) {
                    used_actions.insert(act_name.clone());
                    if let Some(c) = &self.constraint
                        && !c(&next)
                    {
                        bounded = true;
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
                && !bounded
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
                    for (u, s) in states.iter().enumerate() {
                        if from_pred(s) && !good[u] {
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
            }

            // Liveness (`eventually`) via Tarjan SCC + weak/strong fairness decomposition
            for (ename, pred) in &self.eventually {
                let not_q: Vec<bool> = states.iter().map(|s| !pred(s)).collect();
                if let Some(cex) = find_liveness_counterexample(
                    states.len(),
                    &edges,
                    &not_q,
                    &weak_fair_actions,
                    &strong_fair_actions,
                ) {
                    let mut tr = trace_to(cex.witness, &parent, &states);
                    if let Some(cycle_scc) = cex.cycle_scc {
                        append_lasso_cycle(&mut tr, cex.witness, &cycle_scc, &edges, &states);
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
                let not_q: Vec<bool> = states.iter().map(|s| !to_pred(s)).collect();
                let mut active = vec![false; states.len()];
                let mut lq = VecDeque::new();
                let mut trigger_parent: Vec<Option<(usize, String)>> = vec![None; states.len()];
                let mut trigger_root: Vec<Option<usize>> = vec![None; states.len()];

                for (i, s) in states.iter().enumerate() {
                    if not_q[i] && from_pred(s) {
                        active[i] = true;
                        trigger_root[i] = Some(i);
                        lq.push_back(i);
                    }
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
                        append_lasso_cycle(&mut tr, cex.witness, &cycle_scc, &edges, &states);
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

        // Strong fairness decomposition: if any strong-fair action is enabled at some
        // state in `scc` but never taken inside `scc`, no fair cycle may visit states
        // where that action is enabled. Remove those states and recompute sub-SCCs.
        if !strong_fair.is_empty() {
            let in_scc: HashSet<usize> = scc.iter().copied().collect();
            let mut violated_sf: Vec<&String> = Vec::new();
            for action in strong_fair {
                let enabled_somewhere = scc
                    .iter()
                    .any(|&u| edges[u].iter().any(|e| &e.action == action));
                if !enabled_somewhere {
                    continue;
                }
                let taken_inside = scc
                    .iter()
                    .any(|&u| edges[u].iter().any(|e| &e.action == action && in_scc.contains(&e.to)));
                if !taken_inside {
                    violated_sf.push(action);
                }
            }
            if !violated_sf.is_empty() {
                let mut sub_active = vec![false; n];
                for &u in &scc {
                    let blocked = edges[u]
                        .iter()
                        .any(|e| violated_sf.iter().any(|a| *a == &e.action));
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

fn append_lasso_cycle<S: Debug>(
    trace: &mut Vec<String>,
    start: usize,
    scc: &[usize],
    edges: &[Vec<Edge>],
    states: &[S],
) {
    let in_scc: HashSet<usize> = scc.iter().copied().collect();
    // Self-loop directly on `start`
    if let Some(e) = edges[start].iter().find(|e| e.to == start) {
        trace.push(format!("[cycle] {} -> {:?} (loops)", e.label, states[start]));
        return;
    }
    // Shortest non-empty cycle from `start` back to `start` inside `scc`
    let mut prev: HashMap<usize, (usize, String)> = HashMap::new();
    let mut q = VecDeque::new();
    for e in &edges[start] {
        if in_scc.contains(&e.to) && !prev.contains_key(&e.to) {
            prev.insert(e.to, (start, e.label.clone()));
            q.push_back(e.to);
        }
    }
    while let Some(u) = q.pop_front() {
        if u == start {
            break;
        }
        for e in &edges[u] {
            if in_scc.contains(&e.to) && !prev.contains_key(&e.to) {
                prev.insert(e.to, (u, e.label.clone()));
                q.push_back(e.to);
            }
        }
    }
    if prev.contains_key(&start) {
        let mut steps = Vec::new();
        let mut cur = start;
        loop {
            let Some((p, lbl)) = prev.get(&cur) else {
                break;
            };
            steps.push(format!("[cycle] {lbl} -> {:?}", states[cur]));
            cur = *p;
            if cur == start {
                break;
            }
        }
        steps.reverse();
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
            .all(|&u| edges[u].iter().any(|e| &e.action == action));
        if !enabled_everywhere {
            continue;
        }
        let taken_inside = scc
            .iter()
            .any(|&u| edges[u].iter().any(|e| &e.action == action && in_scc.contains(&e.to)));
        if !taken_inside {
            return false;
        }
    }
    true
}

fn tarjan_sccs(n: usize, edges: &[Vec<Edge>], active: &[bool]) -> Vec<Vec<usize>> {
    struct State<'a> {
        edges: &'a [Vec<Edge>],
        active: &'a [bool],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        st.indices[v] = Some(st.index);
        st.lowlink[v] = st.index;
        st.index += 1;
        st.stack.push(v);
        st.on_stack[v] = true;

        for e in &st.edges[v] {
            let w = e.to;
            if !st.active[w] {
                continue;
            }
            if st.indices[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                st.lowlink[v] = st.lowlink[v].min(st.indices[w].unwrap());
            }
        }

        if st.lowlink[v] == st.indices[v].unwrap() {
            let mut scc = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            st.sccs.push(scc);
        }
    }

    let mut st = State {
        edges,
        active,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if active[v] && st.indices[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    st.sccs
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
}
