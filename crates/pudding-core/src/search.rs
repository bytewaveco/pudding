use crate::ir::{self, Binder, Expr, FnDef, Scalar, Ty};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const SEARCH_BUDGET: usize = 60_000;

struct Rng {
    seed: u32,
}

impl Rng {
    fn new(seed: u32) -> Self {
        Self { seed }
    }

    fn next_f64(&mut self) -> f64 {
        self.seed = self.seed.wrapping_add(0x6d2b79f5);
        let mut t = (self.seed ^ (self.seed >> 15)).wrapping_mul(1 | self.seed);
        t = (t.wrapping_add((t ^ (t >> 7)).wrapping_mul(61 | t))) ^ t;
        ((t ^ (t >> 14)) as f64) / 4294967296.0
    }

    fn next_index(&mut self, len: usize) -> usize {
        if len <= 1 {
            return 0;
        }
        ((self.next_f64() * (len as f64)) as usize).min(len - 1)
    }

    fn next_integer(&mut self) -> BigInt {
        let kind = self.next_f64();
        if kind < 0.5 {
            BigInt::from((self.next_f64() * 41.0).floor() as i64 - 20)
        } else if kind < 0.85 {
            BigInt::from((self.next_f64() * 2_000_001.0).floor() as i64 - 1_000_000)
        } else {
            let a = BigInt::from(((self.next_f64() - 0.5) * ((1u64 << 53) as f64)).floor() as i64);
            let b = BigInt::from((self.next_f64() * ((1u64 << 20) as f64)).floor() as i64 + 1);
            a * b
        }
    }
}

fn base_integers() -> Vec<BigInt> {
    let two31 = BigInt::from(1i64 << 31);
    let two53p1 = (BigInt::from(1i64) << 53) + 1;
    vec![
        BigInt::from(0),
        BigInt::from(1),
        BigInt::from(-1),
        BigInt::from(2),
        BigInt::from(-2),
        BigInt::from(3),
        BigInt::from(-3),
        BigInt::from(5),
        BigInt::from(7),
        BigInt::from(10),
        BigInt::from(-10),
        BigInt::from(99),
        BigInt::from(100),
        BigInt::from(-100),
        BigInt::from(101),
        two31.clone(),
        -two31,
        two53p1,
    ]
}

#[derive(Debug, Clone)]
pub struct Pool {
    pub strings: Vec<String>,
    pub integers: Vec<BigInt>,
}

pub fn value_pool(expressions: &[Expr]) -> Pool {
    let mut int_lits = BTreeSet::new();
    for e in expressions {
        ir::integer_literals(e, &mut int_lits);
    }
    let mut integers = Vec::new();
    for v in int_lits.into_iter().take(64) {
        integers.push(&v - 1);
        integers.push(v.clone());
        integers.push(v + 1);
    }
    Pool {
        strings: string_pool(expressions),
        integers,
    }
}

fn string_pool(expressions: &[Expr]) -> Vec<String> {
    let mut literals = BTreeSet::new();
    for e in expressions {
        ir::string_literals(e, &mut literals);
    }
    let mut pool = Vec::new();
    let mut seen = BTreeSet::new();
    for s in ["", "a", "b", "é", "😀"] {
        if seen.insert(s.to_string()) {
            pool.push(s.to_string());
        }
    }
    for lit in &literals {
        if seen.insert(lit.clone()) {
            pool.push(lit.clone());
        }
    }
    for lit in &literals {
        for tok in lit.split(|c: char| !c.is_alphanumeric()) {
            if seen.insert(tok.to_string()) {
                pool.push(tok.to_string());
            }
        }
        let chars: Vec<char> = lit.chars().collect();
        for n in 1..chars.len().min(13) {
            let pre: String = chars[..n].iter().collect();
            if seen.insert(pre.clone()) {
                pool.push(pre);
            }
            let suf: String = chars[chars.len() - n..].iter().collect();
            if seen.insert(suf.clone()) {
                pool.push(suf);
            }
        }
    }
    pool.truncate(96);
    pool
}

fn binder_integers(b: &Binder, pool: &Pool) -> Vec<Scalar> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push = |v: BigInt| {
        if let Some((lo, hi)) = &b.range
            && (&v < lo || &v > hi)
        {
            return;
        }
        if seen.insert(v.clone()) {
            out.push(Scalar::Int(v));
        }
    };
    for v in base_integers() {
        push(v);
    }
    for v in &pool.integers {
        push(v.clone());
    }
    if let Some((lo, hi)) = &b.range {
        push(lo.clone());
        push(lo + 1);
        push(hi - 1);
        push(hi.clone());
        push((lo + hi) / 2);
    }
    if out.is_empty() {
        if let Some((lo, _)) = &b.range {
            out.push(Scalar::Int(lo.clone()));
        } else {
            out.push(Scalar::Int(BigInt::zero()));
        }
    }
    out
}

fn elem_pool(b: &Binder, pool: &Pool) -> Vec<Scalar> {
    match b.ty {
        Ty::ListBool => vec![Scalar::Bool(true), Scalar::Bool(false)],
        Ty::ListStr => pool.strings.iter().cloned().map(Scalar::Str).collect(),
        _ => binder_integers(b, pool),
    }
}

fn list_pool(b: &Binder, pool: &Pool) -> Vec<Scalar> {
    let elems = elem_pool(b, pool);
    let e0 = elems[0].clone();
    let e1 = elems.get(1).cloned().unwrap_or_else(|| e0.clone());
    let e2 = elems.get(2).cloned().unwrap_or_else(|| e0.clone());
    let e3 = elems.get(3).cloned().unwrap_or_else(|| e1.clone());
    let mut base = vec![
        Scalar::List(vec![]),
        Scalar::List(vec![e0.clone()]),
        Scalar::List(vec![e1.clone()]),
        Scalar::List(vec![e0.clone(), e1.clone()]),
        Scalar::List(vec![e1.clone(), e0.clone()]),
        Scalar::List(vec![e0.clone(), e0.clone()]),
        Scalar::List(vec![e0.clone(), e1.clone(), e2.clone()]),
        Scalar::List(vec![e2.clone(), e1.clone(), e0.clone()]),
        Scalar::List(vec![e0.clone(), e1.clone(), e2.clone(), e3, e0]),
    ];
    for len in [10, 25, 50] {
        let long = (0..len).map(|i| elems[i % elems.len()].clone()).collect();
        base.push(Scalar::List(long));
    }
    base
}

fn random_list(b: &Binder, pool: &Pool, rng: &mut Rng) -> Scalar {
    let elems = elem_pool(b, pool);
    let r = rng.next_f64();
    let len = if r < 0.15 {
        0
    } else if r < 0.65 {
        1 + (rng.next_f64() * 5.0) as usize
    } else if r < 0.9 {
        6 + (rng.next_f64() * 15.0) as usize
    } else {
        20 + (rng.next_f64() * 40.0) as usize
    };
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        if b.ty == Ty::ListInt && rng.next_f64() >= 0.4 {
            let v = rng.next_integer();
            let inside = b
                .range
                .as_ref()
                .is_none_or(|(lo, hi)| &v >= lo && &v <= hi);
            if inside {
                out.push(Scalar::Int(v));
            } else {
                out.push(elems[rng.next_index(elems.len())].clone());
            }
        } else {
            out.push(elems[rng.next_index(elems.len())].clone());
        }
    }
    Scalar::List(out)
}

pub struct FindResult {
    pub found: Option<HashMap<String, Scalar>>,
    pub exhaustive: bool,
}

pub fn find_input(
    binders: &[Binder],
    condition: &Expr,
    defs: Option<&HashMap<String, FnDef>>,
) -> FindResult {
    if condition.is_true() {
        return FindResult {
            found: Some(HashMap::new()),
            exhaustive: true,
        };
    }
    let free = ir::free_variables(condition);
    let used: Vec<Binder> = binders
        .iter()
        .filter(|b| free.contains(&b.name))
        .cloned()
        .collect();
    let pool = value_pool(std::slice::from_ref(condition));
    let holds = |env: &HashMap<String, Scalar>| -> bool {
        matches!(ir::evaluate(condition, env, defs), Ok(Scalar::Bool(true)))
    };

    let pools: Vec<Vec<Scalar>> = used
        .iter()
        .map(|b| {
            if let Some(dom) = &b.domain {
                dom.clone()
            } else if b.ty.is_list() {
                list_pool(b, &pool)
            } else if b.ty == Ty::Int {
                binder_integers(b, &pool)
            } else if b.ty == Ty::Bool {
                vec![Scalar::Bool(true), Scalar::Bool(false)]
            } else {
                pool.strings.iter().cloned().map(Scalar::Str).collect()
            }
        })
        .collect();

    let total: Option<usize> = pools
        .iter()
        .try_fold(1usize, |acc, p| acc.checked_mul(p.len()));
    let finite = used.iter().all(|b| b.domain.is_some());
    let grid = match total {
        Some(t) => {
            if finite {
                t <= SEARCH_BUDGET
            } else {
                t <= (SEARCH_BUDGET * 6) / 10
            }
        }
        None => false,
    };
    let exhaustive = finite && grid;

    let mut env = HashMap::new();
    let mut ran = 0usize;
    let mut found: Option<HashMap<String, Scalar>> = None;

    if grid {
        let total_n = total.unwrap_or(0);
        let mut index = vec![0usize; pools.len()];
        for _ in 0..total_n {
            for (i, b) in used.iter().enumerate() {
                env.insert(b.name.clone(), pools[i][index[i]].clone());
            }
            ran += 1;
            if holds(&env) {
                found = Some(env.clone());
                break;
            }
            for i in (0..pools.len()).rev() {
                index[i] += 1;
                if index[i] < pools[i].len() {
                    break;
                }
                index[i] = 0;
            }
        }
    } else if !pools.is_empty() {
        let max_pool = pools.iter().map(Vec::len).max().unwrap_or(0).min(32);
        for k in 0..max_pool {
            if ran >= SEARCH_BUDGET {
                break;
            }
            for (i, b) in used.iter().enumerate() {
                if !pools[i].is_empty() {
                    env.insert(b.name.clone(), pools[i][k % pools[i].len()].clone());
                }
            }
            ran += 1;
            if holds(&env) {
                found = Some(env.clone());
                break;
            }
        }
    }

    if found.is_none() && !exhaustive {
        let mut rng = Rng::new(0x9e3779b9);
        let draws = SEARCH_BUDGET.saturating_sub(ran).min(25_000);
        for _ in 0..draws {
            for (i, b) in used.iter().enumerate() {
                let p = &pools[i];
                if p.is_empty() {
                    continue;
                }
                if b.ty.is_list() {
                    let val = if rng.next_f64() < 0.25 {
                        p[rng.next_index(p.len())].clone()
                    } else {
                        random_list(b, &pool, &mut rng)
                    };
                    env.insert(b.name.clone(), val);
                    continue;
                }
                let from_pool = b.domain.is_some() || b.ty != Ty::Int || rng.next_f64() < 0.2;
                let drawn = if from_pool {
                    p[rng.next_index(p.len())].clone()
                } else {
                    Scalar::Int(rng.next_integer())
                };
                let inside = match (&b.range, &drawn) {
                    (Some((lo, hi)), Scalar::Int(n)) => n >= lo && n <= hi,
                    _ => true,
                };
                env.insert(
                    b.name.clone(),
                    if inside {
                        drawn
                    } else {
                        p[rng.next_index(p.len())].clone()
                    },
                );
            }
            if holds(&env) {
                found = Some(env.clone());
                break;
            }
        }
    }

    if let Some(initial) = found {
        let shrunk = if exhaustive {
            initial
        } else {
            shrink(&used, &holds, initial)
        };
        return FindResult {
            found: Some(shrunk),
            exhaustive,
        };
    }

    FindResult {
        found: None,
        exhaustive,
    }
}

fn shrink(
    binders: &[Binder],
    holds: &dyn Fn(&HashMap<String, Scalar>) -> bool,
    mut cur: HashMap<String, Scalar>,
) -> HashMap<String, Scalar> {
    for _pass in 0..3 {
        let mut improved = false;

        for b in binders {
            if b.domain.is_some() {
                continue;
            }
            let Some(current) = cur.get(&b.name).cloned() else {
                continue;
            };

            match (b.ty, current) {
                (Ty::Int, Scalar::Int(val)) => {
                    let in_range = |v: &BigInt| {
                        b.range
                            .as_ref()
                            .is_none_or(|(lo, hi)| v >= lo && v <= hi)
                    };
                    let target = match &b.range {
                        Some((lo, _)) if lo.is_positive() => lo.clone(),
                        Some((_, hi)) if hi.is_negative() => hi.clone(),
                        _ => BigInt::zero(),
                    };
                    if val == target {
                        continue;
                    }
                    if in_range(&target) {
                        cur.insert(b.name.clone(), Scalar::Int(target.clone()));
                        if holds(&cur) {
                            improved = true;
                            continue;
                        }
                        cur.insert(b.name.clone(), Scalar::Int(val.clone()));
                    }
                    let mut low = target;
                    let mut high = val;
                    while low != high {
                        let mid: BigInt = &low + (&high - &low) / 2i32;
                        if mid == low || mid == high {
                            break;
                        }
                        cur.insert(b.name.clone(), Scalar::Int(mid.clone()));
                        if in_range(&mid) && holds(&cur) {
                            high = mid;
                            improved = true;
                        } else {
                            cur.insert(b.name.clone(), Scalar::Int(high.clone()));
                            low = mid;
                        }
                    }
                    cur.insert(b.name.clone(), Scalar::Int(high));
                }
                (Ty::Str, Scalar::Str(s)) if !s.is_empty() => {
                    let mut best_str = s;
                    let mut try_str = |cand: String,
                                       best_str: &mut String,
                                       cur: &mut HashMap<String, Scalar>|
                     -> bool {
                        cur.insert(b.name.clone(), Scalar::Str(cand.clone()));
                        if holds(cur) {
                            *best_str = cand;
                            improved = true;
                            true
                        } else {
                            cur.insert(b.name.clone(), Scalar::Str(best_str.clone()));
                            false
                        }
                    };
                    if try_str(String::new(), &mut best_str, &mut cur) {
                        continue;
                    }
                    let mut best: Vec<char> = best_str.chars().collect();
                    let mut len = best.len() / 2;
                    while len >= 1 {
                        let pre: String = best[..len].iter().collect();
                        let suf: String = best[best.len() - len..].iter().collect();
                        if try_str(pre, &mut best_str, &mut cur) {
                            best = best[..len].to_vec();
                        } else if try_str(suf, &mut best_str, &mut cur) {
                            best = best[best.len() - len..].to_vec();
                        }
                        len /= 2;
                    }
                    for _ in 0..16 {
                        if best.len() <= 1 {
                            break;
                        }
                        let drop_end: String = best[..best.len() - 1].iter().collect();
                        let drop_start: String = best[1..].iter().collect();
                        if try_str(drop_end, &mut best_str, &mut cur) {
                            best.pop();
                        } else if try_str(drop_start, &mut best_str, &mut cur) {
                            best.remove(0);
                        } else {
                            break;
                        }
                    }
                }
                (ty, Scalar::List(list)) if ty.is_list() && !list.is_empty() => {
                    let mut best_list = list;
                    let mut try_list = |cand: Vec<Scalar>,
                                        best_list: &mut Vec<Scalar>,
                                        cur: &mut HashMap<String, Scalar>|
                     -> bool {
                        cur.insert(b.name.clone(), Scalar::List(cand.clone()));
                        if holds(cur) {
                            *best_list = cand;
                            improved = true;
                            true
                        } else {
                            cur.insert(b.name.clone(), Scalar::List(best_list.clone()));
                            false
                        }
                    };
                    if try_list(Vec::new(), &mut best_list, &mut cur) {
                        continue;
                    }
                    let mut len = best_list.len() / 2;
                    while len >= 1 {
                        let pre = best_list[..len].to_vec();
                        let suf = best_list[best_list.len() - len..].to_vec();
                        if !try_list(pre, &mut best_list, &mut cur) {
                            try_list(suf, &mut best_list, &mut cur);
                        }
                        len /= 2;
                    }
                    for _ in 0..16 {
                        if best_list.len() <= 1 {
                            break;
                        }
                        let drop_end = best_list[..best_list.len() - 1].to_vec();
                        let drop_start = best_list[1..].to_vec();
                        if !try_list(drop_end, &mut best_list, &mut cur)
                            && !try_list(drop_start, &mut best_list, &mut cur)
                        {
                            break;
                        }
                    }
                }
                _ => {}
            }
        }

        if !improved {
            break;
        }
    }
    cur
}

pub fn show_inputs(
    binders: &[Binder],
    env: &HashMap<String, Scalar>,
) -> BTreeMap<String, String> {
    let mut shown = BTreeMap::new();
    for b in binders {
        if let Some(v) = env.get(&b.name) {
            shown.insert(b.label.clone(), ir::show_scalar(v, b.num));
        }
    }
    shown
}

pub fn show_value(
    e: &Expr,
    env: &HashMap<String, Scalar>,
    num: bool,
    defs: Option<&HashMap<String, FnDef>>,
) -> String {
    match ir::evaluate(e, env, defs) {
        Ok(v) => ir::show_scalar(&v, num),
        Err(_) => "(throws)".to_string(),
    }
}
