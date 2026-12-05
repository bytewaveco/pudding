use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt;
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Ty {
    Bool,
    Int,
    Str,
    ListBool,
    ListInt,
    ListStr,
}

impl Ty {
    pub fn is_list(self) -> bool {
        matches!(self, Ty::ListBool | Ty::ListInt | Ty::ListStr)
    }

    pub fn list_of(self) -> Option<Ty> {
        match self {
            Ty::Bool => Some(Ty::ListBool),
            Ty::Int => Some(Ty::ListInt),
            Ty::Str => Some(Ty::ListStr),
            _ => None,
        }
    }

    pub fn elem_ty(self) -> Option<Ty> {
        match self {
            Ty::ListBool => Some(Ty::Bool),
            Ty::ListInt => Some(Ty::Int),
            Ty::ListStr => Some(Ty::Str),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "k", content = "v", rename_all = "snake_case")]
pub enum Scalar {
    Bool(bool),
    Int(#[serde(with = "bigint_str")] BigInt),
    Str(String),
    List(Vec<Scalar>),
}

impl Scalar {
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Scalar::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<&BigInt> {
        match self {
            Scalar::Int(n) => Some(n),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Scalar::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[Scalar]> {
        match self {
            Scalar::List(xs) => Some(xs),
            _ => None,
        }
    }

    pub fn ty(&self) -> Ty {
        match self {
            Scalar::Bool(_) => Ty::Bool,
            Scalar::Int(_) => Ty::Int,
            Scalar::Str(_) => Ty::Str,
            Scalar::List(xs) => match xs.first() {
                Some(Scalar::Bool(_)) => Ty::ListBool,
                Some(Scalar::Str(_)) => Ty::ListStr,
                _ => Ty::ListInt,
            },
        }
    }

    pub fn js_string(&self) -> String {
        match self {
            Scalar::Bool(b) => b.to_string(),
            Scalar::Int(n) => n.to_string(),
            Scalar::Str(s) => s.clone(),
            Scalar::List(xs) => xs
                .iter()
                .map(Scalar::js_string)
                .collect::<Vec<_>>()
                .join(","),
        }
    }
}

pub mod bigint_str {
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serializer};
    use std::str::FromStr;

    pub fn serialize<S: Serializer>(val: &BigInt, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&val.to_string())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<BigInt, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum IntRepr {
            Str(String),
            I64(i64),
            I128(i128),
        }
        match IntRepr::deserialize(deserializer)? {
            IntRepr::Str(s) => BigInt::from_str(&s).map_err(serde::de::Error::custom),
            IntRepr::I64(n) => Ok(BigInt::from(n)),
            IntRepr::I128(n) => Ok(BigInt::from(n)),
        }
    }
}

pub mod opt_bigint_pair {
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize, Deserialize)]
    struct Pair(
        #[serde(with = "super::bigint_str")] BigInt,
        #[serde(with = "super::bigint_str")] BigInt,
    );

    pub fn serialize<S: Serializer>(
        val: &Option<(BigInt, BigInt)>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        match val {
            Some((lo, hi)) => Some(Pair(lo.clone(), hi.clone())).serialize(serializer),
            None => serializer.serialize_none(),
        }
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Option<(BigInt, BigInt)>, D::Error> {
        let opt = Option::<Pair>::deserialize(deserializer)?;
        Ok(opt.map(|Pair(a, b)| (a, b)))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Op {
    Not,
    And,
    Or,
    Eq,
    Lt,
    Le,
    Add,
    Sub,
    Mul,
    Neg,
    Div,
    Mod,
    Fdiv,
    BitAnd,
    BitOr,
    BitXor,
    BitShl,
    BitShr,
    Concat,
    Str,
    /// JavaScript UTF-16 code unit length (`String.prototype.length`).
    Strlen,
    /// Rust UTF-8 byte length (`str::len`).
    StrlenUtf8,
    StartsWith,
    EndsWith,
    Includes,
    Ite,
    ListLit,
    ListLen,
    ListConcat,
    ListReverse,
    ListElem,
    ListHead,
    ListTail,
    ListMap,
    ListFilter,
    ListAny,
    ListAll,
    ListFold,
    Call,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "t", rename_all = "snake_case")]
pub enum ExprNode {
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
        args: Vec<Expr>,
        #[serde(skip_serializing_if = "Option::is_none")]
        param: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        acc: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        fn_name: Option<String>,
    },
}

pub type Expr = Arc<ExprNode>;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FnParam {
    pub name: String,
    pub ty: Ty,
    #[serde(default)]
    pub num: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FnDef {
    pub name: String,
    pub params: Vec<FnParam>,
    pub ret_ty: Ty,
    #[serde(default)]
    pub ret_num: bool,
    pub body: Expr,
    pub measure: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Binder {
    pub name: String,
    pub label: String,
    pub ty: Ty,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub domain: Option<Vec<Scalar>>,
    #[serde(default)]
    pub num: bool,
    #[serde(default, skip_serializing_if = "Option::is_none", with = "opt_bigint_pair")]
    pub range: Option<(BigInt, BigInt)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObligationKind {
    Expect,
    Unreachable,
    Falloff,
    Missing,
    Inherited,
    Undefined,
    Null,
    Tdz,
    Nothrow,
    Overflow,
    Nan,
    Round,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Relation {
    #[serde(rename = ">")]
    Gt,
    #[serde(rename = ">=")]
    Ge,
    #[serde(rename = "<")]
    Lt,
    #[serde(rename = "<=")]
    Le,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObligationSides {
    pub actual: Expr,
    pub expected: Expr,
    #[serde(default)]
    pub negated: bool,
    #[serde(default)]
    pub num: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub relation: Option<Relation>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Obligation {
    pub kind: ObligationKind,
    pub guard: Expr,
    pub claim: Expr,
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub text: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sides: Option<ObligationSides>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_binders: Vec<Binder>,
}

impl ExprNode {
    pub fn ty(&self) -> Ty {
        match self {
            ExprNode::Var { ty, .. } | ExprNode::Lit { ty, .. } | ExprNode::Op { ty, .. } => *ty,
        }
    }

    pub fn as_lit(&self) -> Option<&Scalar> {
        match self {
            ExprNode::Lit { value, .. } => Some(value),
            _ => None,
        }
    }

    pub fn is_true(&self) -> bool {
        matches!(self, ExprNode::Lit { value: Scalar::Bool(true), .. })
    }

    pub fn is_false(&self) -> bool {
        matches!(self, ExprNode::Lit { value: Scalar::Bool(false), .. })
    }
}

pub fn lit_bool(b: bool) -> Expr {
    Arc::new(ExprNode::Lit {
        ty: Ty::Bool,
        value: Scalar::Bool(b),
    })
}

pub fn true_expr() -> Expr {
    lit_bool(true)
}

pub fn false_expr() -> Expr {
    lit_bool(false)
}

pub fn lit_int(n: impl Into<BigInt>) -> Expr {
    Arc::new(ExprNode::Lit {
        ty: Ty::Int,
        value: Scalar::Int(n.into()),
    })
}

pub fn lit_str(s: impl Into<String>) -> Expr {
    Arc::new(ExprNode::Lit {
        ty: Ty::Str,
        value: Scalar::Str(s.into()),
    })
}

pub fn lit_scalar(value: Scalar) -> Expr {
    let ty = value.ty();
    lit_scalar_typed(value, ty)
}

pub fn lit_scalar_typed(value: Scalar, ty: Ty) -> Expr {
    match value {
        Scalar::Bool(b) => lit_bool(b),
        Scalar::Int(n) => lit_int(n),
        Scalar::Str(s) => lit_str(s),
        Scalar::List(items) => {
            let list_ty = if ty.is_list() { ty } else { Scalar::List(items.clone()).ty() };
            let elem_ty = list_ty.elem_ty().unwrap_or(Ty::Int);
            let args = items
                .into_iter()
                .map(|v| lit_scalar_typed(v, elem_ty))
                .collect();
            list_lit(list_ty, args)
        }
    }
}

pub fn variable(name: impl Into<String>, ty: Ty) -> Expr {
    Arc::new(ExprNode::Var {
        ty,
        name: name.into(),
    })
}

fn make_op(op: Op, ty: Ty, args: Vec<Expr>) -> Expr {
    Arc::new(ExprNode::Op {
        ty,
        op,
        args,
        param: None,
        acc: None,
        fn_name: None,
    })
}

/// Structural DAG equality, mirroring `same()` in `src/ir.ts`.
pub fn same(a: &Expr, b: &Expr) -> bool {
    if Arc::ptr_eq(a, b) {
        return true;
    }
    let mut seen: HashMap<usize, HashSet<usize>> = HashMap::new();
    let mut stack: Vec<(&Expr, &Expr)> = vec![(a, b)];

    while let Some((x, y)) = stack.pop() {
        if Arc::ptr_eq(x, y) {
            continue;
        }
        if x.ty() != y.ty() {
            return false;
        }
        match (x.as_ref(), y.as_ref()) {
            (ExprNode::Var { name: nx, .. }, ExprNode::Var { name: ny, .. }) => {
                if nx != ny {
                    return false;
                }
            }
            (ExprNode::Lit { value: vx, .. }, ExprNode::Lit { value: vy, .. }) => {
                if vx != vy {
                    return false;
                }
            }
            (
                ExprNode::Op {
                    op: ox,
                    args: ax,
                    param: px,
                    acc: acx,
                    fn_name: fx,
                    ..
                },
                ExprNode::Op {
                    op: oy,
                    args: ay,
                    param: py,
                    acc: acy,
                    fn_name: fy,
                    ..
                },
            ) => {
                if ox != oy || ax.len() != ay.len() || px != py || acx != acy || fx != fy {
                    return false;
                }
                let px_addr = Arc::as_ptr(x) as usize;
                let py_addr = Arc::as_ptr(y) as usize;
                let partners = seen.entry(px_addr).or_default();
                if !partners.insert(py_addr) {
                    continue;
                }
                for (lx, ly) in ax.iter().zip(ay.iter()).rev() {
                    stack.push((lx, ly));
                }
            }
            _ => return false,
        }
    }

    true
}

fn is_complement(a: &Expr, b: &Expr) -> bool {
    if let ExprNode::Op { op: Op::Not, args, .. } = a.as_ref()
        && same(&args[0], b)
    {
        return true;
    }
    if let ExprNode::Op { op: Op::Not, args, .. } = b.as_ref()
        && same(&args[0], a)
    {
        return true;
    }
    if let (
        ExprNode::Op { op: oa, args: aa, .. },
        ExprNode::Op { op: ob, args: ab, .. },
    ) = (a.as_ref(), b.as_ref())
        && matches!((oa, ob), (Op::Lt, Op::Le) | (Op::Le, Op::Lt))
    {
        return same(&aa[0], &ab[1]) && same(&aa[1], &ab[0]);
    }
    false
}

fn is_int(e: &Expr, n: i64) -> bool {
    matches!(e.as_ref(), ExprNode::Lit { value: Scalar::Int(v), .. } if *v == BigInt::from(n))
}

pub fn not(a: Expr) -> Expr {
    if let Some(Scalar::Bool(b)) = a.as_lit() {
        return lit_bool(!b);
    }
    if let ExprNode::Op { op, args, .. } = a.as_ref() {
        match op {
            Op::Not => return args[0].clone(),
            Op::Lt => return le(args[1].clone(), args[0].clone()),
            Op::Le => return lt(args[1].clone(), args[0].clone()),
            _ => {}
        }
    }
    make_op(Op::Not, Ty::Bool, vec![a])
}

pub fn and(a: Expr, b: Expr) -> Expr {
    if let Some(Scalar::Bool(v)) = a.as_lit() {
        return if *v { b } else { false_expr() };
    }
    if let Some(Scalar::Bool(v)) = b.as_lit() {
        return if *v { a } else { false_expr() };
    }
    if same(&a, &b) {
        return a;
    }
    if is_complement(&a, &b) {
        return false_expr();
    }
    make_op(Op::And, Ty::Bool, vec![a, b])
}

pub fn or(a: Expr, b: Expr) -> Expr {
    if let Some(Scalar::Bool(v)) = a.as_lit() {
        return if *v { true_expr() } else { b };
    }
    if let Some(Scalar::Bool(v)) = b.as_lit() {
        return if *v { true_expr() } else { a };
    }
    if same(&a, &b) {
        return a;
    }
    if is_complement(&a, &b) {
        return true_expr();
    }
    make_op(Op::Or, Ty::Bool, vec![a, b])
}

pub fn all(parts: impl IntoIterator<Item = Expr>) -> Expr {
    parts.into_iter().fold(true_expr(), and)
}

pub fn eq(a: Expr, b: Expr) -> Expr {
    if let (Some(va), Some(vb)) = (a.as_lit(), b.as_lit()) {
        return lit_bool(va == vb);
    }
    if same(&a, &b) {
        return true_expr();
    }
    if a.ty() == Ty::Bool {
        if let Some(Scalar::Bool(vb)) = b.as_lit() {
            return if *vb { a } else { not(a) };
        }
        if let Some(Scalar::Bool(va)) = a.as_lit() {
            return if *va { b } else { not(b) };
        }
    }
    make_op(Op::Eq, Ty::Bool, vec![a, b])
}

pub fn lt(a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_bool(va < vb);
    }
    if same(&a, &b) {
        return false_expr();
    }
    make_op(Op::Lt, Ty::Bool, vec![a, b])
}

pub fn le(a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_bool(va <= vb);
    }
    if same(&a, &b) {
        return true_expr();
    }
    make_op(Op::Le, Ty::Bool, vec![a, b])
}

pub fn add(a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_int(va + vb);
    }
    if is_int(&a, 0) {
        return b;
    }
    if is_int(&b, 0) {
        return a;
    }
    if a.as_lit().is_some() {
        return add(b, a);
    }
    if let Some(Scalar::Int(c)) = b.as_lit() {
        if let ExprNode::Op { op: Op::Add, args, .. } = a.as_ref()
            && let Some(Scalar::Int(k)) = args[1].as_lit()
        {
            return add(args[0].clone(), lit_int(k + c));
        }
        if let ExprNode::Op { op: Op::Sub, args, .. } = a.as_ref()
            && let Some(Scalar::Int(k)) = args[1].as_lit()
        {
            return add(args[0].clone(), lit_int(c - k));
        }
        if c.is_negative() {
            return make_op(Op::Sub, Ty::Int, vec![a, lit_int(-c)]);
        }
    }
    make_op(Op::Add, Ty::Int, vec![a, b])
}

pub fn sub(a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_int(va - vb);
    }
    if is_int(&b, 0) {
        return a;
    }
    if is_int(&a, 0) {
        return neg(b);
    }
    if same(&a, &b) {
        return lit_int(0);
    }
    if let Some(Scalar::Int(c)) = b.as_lit() {
        return add(a, lit_int(-c));
    }
    make_op(Op::Sub, Ty::Int, vec![a, b])
}

pub fn mul(a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_int(va * vb);
    }
    if is_int(&a, 1) {
        return b;
    }
    if is_int(&b, 1) {
        return a;
    }
    if is_int(&a, 0) || is_int(&b, 0) {
        return lit_int(0);
    }
    if is_int(&a, -1) {
        return neg(b);
    }
    if is_int(&b, -1) {
        return neg(a);
    }
    if a.as_lit().is_some() {
        return mul(b, a);
    }
    if let Some(Scalar::Int(c)) = b.as_lit()
        && let ExprNode::Op { op: Op::Mul, args, .. } = a.as_ref()
        && let Some(Scalar::Int(k)) = args[1].as_lit()
    {
        return mul(args[0].clone(), lit_int(k * c));
    }
    make_op(Op::Mul, Ty::Int, vec![a, b])
}

pub fn neg(a: Expr) -> Expr {
    if let Some(Scalar::Int(v)) = a.as_lit() {
        return lit_int(-v);
    }
    if let ExprNode::Op { op: Op::Neg, args, .. } = a.as_ref() {
        return args[0].clone();
    }
    make_op(Op::Neg, Ty::Int, vec![a])
}

pub fn floor_divide(a: &BigInt, b: &BigInt) -> BigInt {
    let q = a / b;
    let r = a % b;
    if !r.is_zero() && (a.is_negative() != b.is_negative()) {
        q - 1
    } else {
        q
    }
}

pub fn div(a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit())
        && !vb.is_zero()
    {
        return lit_int(va / vb);
    }
    if is_int(&b, 1) {
        return a;
    }
    if is_int(&b, -1) {
        return neg(a);
    }
    if is_int(&a, 0) {
        return a;
    }
    if let ExprNode::Op { op: Op::Neg, args, .. } = a.as_ref()
        && let Some(Scalar::Int(vb)) = b.as_lit()
        && vb.is_positive()
    {
        return neg(div(args[0].clone(), b));
    }
    make_op(Op::Div, Ty::Int, vec![a, b])
}

pub fn fdiv(a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit())
        && !vb.is_zero()
    {
        return lit_int(floor_divide(va, vb));
    }
    if is_int(&b, 1) {
        return a;
    }
    if is_int(&b, -1) {
        return neg(a);
    }
    if is_int(&a, 0) {
        return a;
    }
    make_op(Op::Fdiv, Ty::Int, vec![a, b])
}

pub fn mod_op(a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit())
        && !vb.is_zero()
    {
        return lit_int(va % vb);
    }
    if is_int(&a, 0) || is_int(&b, 1) || is_int(&b, -1) {
        return lit_int(0);
    }
    make_op(Op::Mod, Ty::Int, vec![a, b])
}

fn to_unsigned_bits(v: &BigInt, w: u32) -> BigInt {
    if w == 0 {
        return BigInt::zero();
    }
    let modulus = BigInt::from(1u8) << w;
    let rem = v % &modulus;
    if rem.is_negative() {
        rem + modulus
    } else {
        rem
    }
}

fn from_unsigned_bits(u: BigInt, w: u32, signed: bool) -> BigInt {
    if !signed || w == 0 {
        return u;
    }
    let half = BigInt::from(1u8) << (w - 1);
    if u >= half {
        let modulus = BigInt::from(1u8) << w;
        u - modulus
    } else {
        u
    }
}

pub fn eval_bit_and(w: u32, signed: bool, a: &BigInt, b: &BigInt) -> BigInt {
    from_unsigned_bits(to_unsigned_bits(a, w) & to_unsigned_bits(b, w), w, signed)
}

pub fn eval_bit_or(w: u32, signed: bool, a: &BigInt, b: &BigInt) -> BigInt {
    from_unsigned_bits(to_unsigned_bits(a, w) | to_unsigned_bits(b, w), w, signed)
}

pub fn eval_bit_xor(w: u32, signed: bool, a: &BigInt, b: &BigInt) -> BigInt {
    from_unsigned_bits(to_unsigned_bits(a, w) ^ to_unsigned_bits(b, w), w, signed)
}

pub fn eval_bit_shl(w: u32, signed: bool, a: &BigInt, b: &BigInt) -> BigInt {
    let shift = if b.is_negative() {
        0
    } else {
        b.to_u32().unwrap_or(w)
    };
    if shift >= w {
        return BigInt::zero();
    }
    let ua = to_unsigned_bits(a, w);
    let shifted = to_unsigned_bits(&(ua << shift), w);
    from_unsigned_bits(shifted, w, signed)
}

pub fn eval_bit_shr(w: u32, signed: bool, a: &BigInt, b: &BigInt) -> BigInt {
    let shift = if b.is_negative() {
        0
    } else {
        b.to_u32().unwrap_or(w)
    };
    if !signed {
        if shift >= w {
            return BigInt::zero();
        }
        to_unsigned_bits(a, w) >> shift
    } else {
        let sa = from_unsigned_bits(to_unsigned_bits(a, w), w, true);
        if shift >= w {
            return if sa.is_negative() {
                BigInt::from(-1)
            } else {
                BigInt::zero()
            };
        }
        let divisor = BigInt::from(1u8) << shift;
        floor_divide(&sa, &divisor)
    }
}

fn bit_and_w(bits: u32, signed: bool, a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_int(eval_bit_and(bits, signed, va, vb));
    }
    if is_int(&a, 0) || is_int(&b, 0) {
        return lit_int(0);
    }
    make_op(
        Op::BitAnd,
        Ty::Int,
        vec![lit_int(bits), lit_bool(signed), a, b],
    )
}

fn bit_or_w(bits: u32, signed: bool, a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_int(eval_bit_or(bits, signed, va, vb));
    }
    make_op(
        Op::BitOr,
        Ty::Int,
        vec![lit_int(bits), lit_bool(signed), a, b],
    )
}

fn bit_xor_w(bits: u32, signed: bool, a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_int(eval_bit_xor(bits, signed, va, vb));
    }
    if same(&a, &b) {
        return lit_int(0);
    }
    make_op(
        Op::BitXor,
        Ty::Int,
        vec![lit_int(bits), lit_bool(signed), a, b],
    )
}

fn bit_shl_w(bits: u32, signed: bool, a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_int(eval_bit_shl(bits, signed, va, vb));
    }
    if is_int(&a, 0) {
        return lit_int(0);
    }
    make_op(
        Op::BitShl,
        Ty::Int,
        vec![lit_int(bits), lit_bool(signed), a, b],
    )
}

fn bit_shr_w(bits: u32, signed: bool, a: Expr, b: Expr) -> Expr {
    if let (Some(Scalar::Int(va)), Some(Scalar::Int(vb))) = (a.as_lit(), b.as_lit()) {
        return lit_int(eval_bit_shr(bits, signed, va, vb));
    }
    if is_int(&a, 0) {
        return lit_int(0);
    }
    make_op(
        Op::BitShr,
        Ty::Int,
        vec![lit_int(bits), lit_bool(signed), a, b],
    )
}

pub fn bit_and(bits: u8, signed: bool, a: Expr, b: Expr) -> Expr {
    bit_and_w(bits as u32, signed, a, b)
}

pub fn bit_or(bits: u8, signed: bool, a: Expr, b: Expr) -> Expr {
    bit_or_w(bits as u32, signed, a, b)
}

pub fn bit_xor(bits: u8, signed: bool, a: Expr, b: Expr) -> Expr {
    bit_xor_w(bits as u32, signed, a, b)
}

pub fn bit_shl(bits: u8, signed: bool, a: Expr, b: Expr) -> Expr {
    bit_shl_w(bits as u32, signed, a, b)
}

pub fn bit_shr(bits: u8, signed: bool, a: Expr, b: Expr) -> Expr {
    bit_shr_w(bits as u32, signed, a, b)
}

fn concat_parts(e: &Expr) -> Vec<Expr> {
    let mut parts = Vec::new();
    let mut stack = vec![e.clone()];
    while let Some(cur) = stack.pop() {
        if let ExprNode::Op { op: Op::Concat, args, .. } = cur.as_ref() {
            for arg in args.iter().rev() {
                stack.push(arg.clone());
            }
        } else {
            parts.push(cur);
        }
    }
    parts
}

pub fn concat(a: Expr, b: Expr) -> Expr {
    fn append_one(left: Expr, item: Expr) -> Expr {
        if matches!(item.as_lit(), Some(Scalar::Str(s)) if s.is_empty()) {
            return left;
        }
        if matches!(left.as_lit(), Some(Scalar::Str(s)) if s.is_empty()) {
            return item;
        }
        if let (Some(Scalar::Str(ls)), Some(Scalar::Str(rs))) = (left.as_lit(), item.as_lit()) {
            return lit_str(format!("{ls}{rs}"));
        }
        if let Some(Scalar::Str(rs)) = item.as_lit()
            && let ExprNode::Op { op: Op::Concat, args, .. } = left.as_ref()
            && let Some(Scalar::Str(mid)) = args[1].as_lit()
        {
            return make_op(
                Op::Concat,
                Ty::Str,
                vec![args[0].clone(), lit_str(format!("{mid}{rs}"))],
            );
        }
        make_op(Op::Concat, Ty::Str, vec![left, item])
    }

    if !matches!(b.as_ref(), ExprNode::Op { op: Op::Concat, .. }) {
        return append_one(a, b);
    }
    let mut result = a;
    let mut stack = vec![b];
    while let Some(cur) = stack.pop() {
        if let ExprNode::Op { op: Op::Concat, args, .. } = cur.as_ref() {
            for arg in args.iter().rev() {
                stack.push(arg.clone());
            }
        } else {
            result = append_one(result, cur);
        }
    }
    result
}

pub fn to_str(a: Expr) -> Expr {
    if let Some(v) = a.as_lit() {
        return lit_str(v.js_string());
    }
    make_op(Op::Str, Ty::Str, vec![a])
}

pub fn utf16_len(s: &str) -> usize {
    s.encode_utf16().count()
}

pub fn str_len(a: Expr) -> Expr {
    if let Some(Scalar::Str(s)) = a.as_lit() {
        return lit_int(utf16_len(s) as u64);
    }
    if let ExprNode::Op { op: Op::Concat, args, .. } = a.as_ref() {
        return add(str_len(args[0].clone()), str_len(args[1].clone()));
    }
    if let ExprNode::Op { op: Op::Ite, args, .. } = a.as_ref() {
        return ite(
            args[0].clone(),
            str_len(args[1].clone()),
            str_len(args[2].clone()),
        );
    }
    make_op(Op::Strlen, Ty::Int, vec![a])
}

pub fn str_len_utf8(a: Expr) -> Expr {
    if let Some(Scalar::Str(s)) = a.as_lit() {
        return lit_int(s.len() as u64);
    }
    if let ExprNode::Op { op: Op::Concat, args, .. } = a.as_ref() {
        return add(str_len_utf8(args[0].clone()), str_len_utf8(args[1].clone()));
    }
    if let ExprNode::Op { op: Op::Ite, args, .. } = a.as_ref() {
        return ite(
            args[0].clone(),
            str_len_utf8(args[1].clone()),
            str_len_utf8(args[2].clone()),
        );
    }
    make_op(Op::StrlenUtf8, Ty::Int, vec![a])
}

pub fn starts_with(s: Expr, pre: Expr) -> Expr {
    if matches!(pre.as_lit(), Some(Scalar::Str(p)) if p.is_empty()) {
        return true_expr();
    }
    if let (Some(Scalar::Str(sv)), Some(Scalar::Str(pv))) = (s.as_lit(), pre.as_lit()) {
        return lit_bool(sv.starts_with(pv.as_str()));
    }
    if same(&s, &pre) {
        return true_expr();
    }
    let parts = concat_parts(&s);
    if parts.len() > 1 {
        if same(&parts[0], &pre) {
            return true_expr();
        }
        if let (Some(Scalar::Str(head)), Some(Scalar::Str(needle))) =
            (parts[0].as_lit(), pre.as_lit())
        {
            if head.len() >= needle.len() {
                return lit_bool(head.starts_with(needle.as_str()));
            }
            if !needle.starts_with(head.as_str()) {
                return false_expr();
            }
        }
    }
    make_op(Op::StartsWith, Ty::Bool, vec![s, pre])
}

pub fn ends_with(s: Expr, suf: Expr) -> Expr {
    if matches!(suf.as_lit(), Some(Scalar::Str(p)) if p.is_empty()) {
        return true_expr();
    }
    if let (Some(Scalar::Str(sv)), Some(Scalar::Str(pv))) = (s.as_lit(), suf.as_lit()) {
        return lit_bool(sv.ends_with(pv.as_str()));
    }
    if same(&s, &suf) {
        return true_expr();
    }
    let parts = concat_parts(&s);
    if parts.len() > 1 {
        let last = parts.last().unwrap();
        if same(last, &suf) {
            return true_expr();
        }
        if let (Some(Scalar::Str(tail)), Some(Scalar::Str(needle))) = (last.as_lit(), suf.as_lit())
        {
            if tail.len() >= needle.len() {
                return lit_bool(tail.ends_with(needle.as_str()));
            }
            if !needle.ends_with(tail.as_str()) {
                return false_expr();
            }
        }
    }
    make_op(Op::EndsWith, Ty::Bool, vec![s, suf])
}

pub fn includes(s: Expr, sub: Expr) -> Expr {
    if matches!(sub.as_lit(), Some(Scalar::Str(p)) if p.is_empty()) {
        return true_expr();
    }
    if let (Some(Scalar::Str(sv)), Some(Scalar::Str(pv))) = (s.as_lit(), sub.as_lit()) {
        return lit_bool(sv.contains(pv.as_str()));
    }
    if same(&s, &sub) {
        return true_expr();
    }
    let parts = concat_parts(&s);
    if parts.iter().any(|p| {
        same(p, &sub)
            || matches!(
                (p.as_lit(), sub.as_lit()),
                (Some(Scalar::Str(ps)), Some(Scalar::Str(ns))) if ps.contains(ns.as_str())
            )
    }) {
        return true_expr();
    }
    make_op(Op::Includes, Ty::Bool, vec![s, sub])
}

pub fn ite(c: Expr, a: Expr, b: Expr) -> Expr {
    if let Some(Scalar::Bool(v)) = c.as_lit() {
        return if *v { a } else { b };
    }
    if let ExprNode::Op { op: Op::Not, args, .. } = c.as_ref() {
        return ite(args[0].clone(), b, a);
    }
    if same(&a, &b) {
        return a;
    }
    if let ExprNode::Op { op: Op::Ite, args, .. } = a.as_ref()
        && same(&args[0], &c)
    {
        return ite(c, args[1].clone(), b);
    }
    if let ExprNode::Op { op: Op::Ite, args, .. } = b.as_ref()
        && same(&args[0], &c)
    {
        return ite(c, a, args[2].clone());
    }
    if a.ty() == Ty::Bool {
        if let (Some(Scalar::Bool(va)), Some(Scalar::Bool(vb))) = (a.as_lit(), b.as_lit()) {
            return if *va && !*vb {
                c
            } else if !*va && *vb {
                not(c)
            } else {
                lit_bool(*va)
            };
        }
        if let Some(Scalar::Bool(va)) = a.as_lit() {
            return if *va { or(c, b) } else { and(not(c), b) };
        }
        if let Some(Scalar::Bool(vb)) = b.as_lit() {
            return if *vb { or(not(c), a) } else { and(c, a) };
        }
    }
    let ty = a.ty();
    make_op(Op::Ite, ty, vec![c, a, b])
}

pub fn list_lit(ty: Ty, items: Vec<Expr>) -> Expr {
    make_op(Op::ListLit, ty, items)
}

pub fn list_len(xs: Expr) -> Expr {
    if let ExprNode::Op { op, args, .. } = xs.as_ref() {
        match op {
            Op::ListLit => return lit_int(args.len() as u64),
            Op::ListConcat => return add(list_len(args[0].clone()), list_len(args[1].clone())),
            Op::ListReverse | Op::ListMap => return list_len(args[0].clone()),
            Op::Ite => {
                return ite(
                    args[0].clone(),
                    list_len(args[1].clone()),
                    list_len(args[2].clone()),
                );
            }
            _ => {}
        }
    }
    make_op(Op::ListLen, Ty::Int, vec![xs])
}

pub fn list_concat(a: Expr, b: Expr) -> Expr {
    if let ExprNode::Op { op: Op::ListLit, args, .. } = a.as_ref()
        && args.is_empty()
    {
        return b;
    }
    if let ExprNode::Op { op: Op::ListLit, args, .. } = b.as_ref()
        && args.is_empty()
    {
        return a;
    }
    if let (
        ExprNode::Op { op: Op::ListLit, args: aa, ty, .. },
        ExprNode::Op { op: Op::ListLit, args: ab, .. },
    ) = (a.as_ref(), b.as_ref())
    {
        let mut combined = aa.clone();
        combined.extend(ab.iter().cloned());
        return list_lit(*ty, combined);
    }
    let ty = a.ty();
    make_op(Op::ListConcat, ty, vec![a, b])
}

pub fn list_reverse(xs: Expr) -> Expr {
    if let ExprNode::Op { op, args, ty, .. } = xs.as_ref() {
        match op {
            Op::ListLit => {
                let mut rev = args.clone();
                rev.reverse();
                return list_lit(*ty, rev);
            }
            Op::ListReverse => return args[0].clone(),
            _ => {}
        }
    }
    let ty = xs.ty();
    make_op(Op::ListReverse, ty, vec![xs])
}

pub fn list_elem(xs: Expr, item: Expr) -> Expr {
    if let ExprNode::Op { op: Op::ListLit, args, .. } = xs.as_ref() {
        return args
            .iter()
            .fold(false_expr(), |acc, el| or(acc, eq(el.clone(), item.clone())));
    }
    make_op(Op::ListElem, Ty::Bool, vec![xs, item])
}

pub fn list_head(xs: Expr) -> Expr {
    if let ExprNode::Op { op: Op::ListLit, args, .. } = xs.as_ref()
        && !args.is_empty()
    {
        return args[0].clone();
    }
    let elem_ty = xs.ty().elem_ty().unwrap_or(Ty::Int);
    make_op(Op::ListHead, elem_ty, vec![xs])
}

pub fn list_tail(xs: Expr) -> Expr {
    if let ExprNode::Op { op: Op::ListLit, args, ty, .. } = xs.as_ref() {
        let rest = if args.is_empty() {
            Vec::new()
        } else {
            args[1..].to_vec()
        };
        return list_lit(*ty, rest);
    }
    let ty = xs.ty();
    make_op(Op::ListTail, ty, vec![xs])
}

pub fn list_map(xs: Expr, param: impl Into<String>, body: Expr, out_ty: Ty) -> Expr {
    Arc::new(ExprNode::Op {
        ty: out_ty,
        op: Op::ListMap,
        args: vec![xs, body],
        param: Some(param.into()),
        acc: None,
        fn_name: None,
    })
}

pub fn list_filter(xs: Expr, param: impl Into<String>, pred: Expr) -> Expr {
    let ty = xs.ty();
    Arc::new(ExprNode::Op {
        ty,
        op: Op::ListFilter,
        args: vec![xs, pred],
        param: Some(param.into()),
        acc: None,
        fn_name: None,
    })
}

pub fn list_any(xs: Expr, param: impl Into<String>, pred: Expr) -> Expr {
    Arc::new(ExprNode::Op {
        ty: Ty::Bool,
        op: Op::ListAny,
        args: vec![xs, pred],
        param: Some(param.into()),
        acc: None,
        fn_name: None,
    })
}

pub fn list_all(xs: Expr, param: impl Into<String>, pred: Expr) -> Expr {
    Arc::new(ExprNode::Op {
        ty: Ty::Bool,
        op: Op::ListAll,
        args: vec![xs, pred],
        param: Some(param.into()),
        acc: None,
        fn_name: None,
    })
}

pub fn list_fold(
    xs: Expr,
    init: Expr,
    acc: impl Into<String>,
    param: impl Into<String>,
    body: Expr,
) -> Expr {
    let ty = init.ty();
    Arc::new(ExprNode::Op {
        ty,
        op: Op::ListFold,
        args: vec![xs, init, body],
        param: Some(param.into()),
        acc: Some(acc.into()),
        fn_name: None,
    })
}

pub fn call_fn(fn_name: impl Into<String>, ret_ty: Ty, args: Vec<Expr>) -> Expr {
    Arc::new(ExprNode::Op {
        ty: ret_ty,
        op: Op::Call,
        args,
        param: None,
        acc: None,
        fn_name: Some(fn_name.into()),
    })
}

fn rebuild(node: &ExprNode, args: Vec<Expr>) -> Expr {
    let ExprNode::Op {
        ty,
        op,
        param,
        acc,
        fn_name,
        ..
    } = node
    else {
        unreachable!()
    };
    match op {
        Op::Not => not(args[0].clone()),
        Op::And => and(args[0].clone(), args[1].clone()),
        Op::Or => or(args[0].clone(), args[1].clone()),
        Op::Eq => eq(args[0].clone(), args[1].clone()),
        Op::Lt => lt(args[0].clone(), args[1].clone()),
        Op::Le => le(args[0].clone(), args[1].clone()),
        Op::Add => add(args[0].clone(), args[1].clone()),
        Op::Sub => sub(args[0].clone(), args[1].clone()),
        Op::Mul => mul(args[0].clone(), args[1].clone()),
        Op::Neg => neg(args[0].clone()),
        Op::Div => div(args[0].clone(), args[1].clone()),
        Op::Mod => mod_op(args[0].clone(), args[1].clone()),
        Op::Fdiv => fdiv(args[0].clone(), args[1].clone()),
        Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitShl | Op::BitShr => {
            if let (Some(bits), Some(signed)) = (
                args[0]
                    .as_lit()
                    .and_then(Scalar::as_int)
                    .and_then(ToPrimitive::to_u32),
                args[1].as_lit().and_then(Scalar::as_bool),
            ) {
                match op {
                    Op::BitAnd => bit_and_w(bits, signed, args[2].clone(), args[3].clone()),
                    Op::BitOr => bit_or_w(bits, signed, args[2].clone(), args[3].clone()),
                    Op::BitXor => bit_xor_w(bits, signed, args[2].clone(), args[3].clone()),
                    Op::BitShl => bit_shl_w(bits, signed, args[2].clone(), args[3].clone()),
                    Op::BitShr => bit_shr_w(bits, signed, args[2].clone(), args[3].clone()),
                    _ => unreachable!(),
                }
            } else {
                make_op(*op, *ty, args)
            }
        }
        Op::Concat => concat(args[0].clone(), args[1].clone()),
        Op::Str => to_str(args[0].clone()),
        Op::Strlen => str_len(args[0].clone()),
        Op::StrlenUtf8 => str_len_utf8(args[0].clone()),
        Op::StartsWith => starts_with(args[0].clone(), args[1].clone()),
        Op::EndsWith => ends_with(args[0].clone(), args[1].clone()),
        Op::Includes => includes(args[0].clone(), args[1].clone()),
        Op::Ite => ite(args[0].clone(), args[1].clone(), args[2].clone()),
        Op::ListLit => list_lit(*ty, args),
        Op::ListLen => list_len(args[0].clone()),
        Op::ListConcat => list_concat(args[0].clone(), args[1].clone()),
        Op::ListReverse => list_reverse(args[0].clone()),
        Op::ListElem => list_elem(args[0].clone(), args[1].clone()),
        Op::ListHead => list_head(args[0].clone()),
        Op::ListTail => list_tail(args[0].clone()),
        Op::ListMap => list_map(args[0].clone(), param.clone().unwrap(), args[1].clone(), *ty),
        Op::ListFilter => list_filter(args[0].clone(), param.clone().unwrap(), args[1].clone()),
        Op::ListAny => list_any(args[0].clone(), param.clone().unwrap(), args[1].clone()),
        Op::ListAll => list_all(args[0].clone(), param.clone().unwrap(), args[1].clone()),
        Op::ListFold => list_fold(
            args[0].clone(),
            args[1].clone(),
            acc.clone().unwrap(),
            param.clone().unwrap(),
            args[2].clone(),
        ),
        Op::Call => call_fn(fn_name.clone().unwrap(), *ty, args),
    }
}

pub fn substitute(root: &Expr, values: &HashMap<String, Expr>) -> Expr {
    if values.is_empty() {
        return root.clone();
    }
    let mut memo: HashMap<usize, Expr> = HashMap::new();
    substitute_inner(root, values, &mut memo)
}

fn substitute_inner(
    root: &Expr,
    values: &HashMap<String, Expr>,
    memo: &mut HashMap<usize, Expr>,
) -> Expr {
    match root.as_ref() {
        ExprNode::Lit { .. } => return root.clone(),
        ExprNode::Var { name, .. } => return values.get(name).cloned().unwrap_or_else(|| root.clone()),
        ExprNode::Op { .. } => {}
    }

    let mut stack: Vec<(Expr, bool)> = vec![(root.clone(), false)];
    while let Some((e, expanded)) = stack.pop() {
        let addr = Arc::as_ptr(&e) as usize;
        if memo.contains_key(&addr) {
            continue;
        }
        let ExprNode::Op { op, args, param, acc, .. } = e.as_ref() else {
            continue;
        };

        if let Some(p) = param
            && (values.contains_key(p) || acc.as_ref().is_some_and(|a| values.contains_key(a)))
        {
            let mut inner = values.clone();
            inner.remove(p);
            if let Some(a) = acc {
                inner.remove(a);
            }
            let body_idx = if *op == Op::ListFold { 2 } else { 1 };
            let next_args: Vec<Expr> = args
                .iter()
                .enumerate()
                .map(|(idx, arg)| {
                    if idx == body_idx {
                        substitute(arg, &inner)
                    } else {
                        substitute(arg, values)
                    }
                })
                .collect();
            memo.insert(addr, rebuild(e.as_ref(), next_args));
            continue;
        }

        if expanded {
            let mut changed = false;
            let next_args: Vec<Expr> = args
                .iter()
                .map(|arg| {
                    let next = match arg.as_ref() {
                        ExprNode::Lit { .. } => arg.clone(),
                        ExprNode::Var { name, .. } => {
                            values.get(name).cloned().unwrap_or_else(|| arg.clone())
                        }
                        ExprNode::Op { .. } => {
                            memo.get(&(Arc::as_ptr(arg) as usize)).cloned().unwrap()
                        }
                    };
                    if !Arc::ptr_eq(&next, arg) {
                        changed = true;
                    }
                    next
                })
                .collect();
            memo.insert(
                addr,
                if changed {
                    rebuild(e.as_ref(), next_args)
                } else {
                    e.clone()
                },
            );
        } else {
            stack.push((e.clone(), true));
            for arg in args.iter().rev() {
                if matches!(arg.as_ref(), ExprNode::Op { .. })
                    && !memo.contains_key(&(Arc::as_ptr(arg) as usize))
                {
                    stack.push((arg.clone(), false));
                }
            }
        }
    }

    memo.get(&(Arc::as_ptr(root) as usize))
        .cloned()
        .unwrap_or_else(|| root.clone())
}

pub fn free_variables(e: &Expr) -> BTreeSet<String> {
    let mut into = BTreeSet::new();
    let mut seen = HashSet::new();
    let mut stack = vec![e.clone()];

    while let Some(cur) = stack.pop() {
        match cur.as_ref() {
            ExprNode::Var { name, .. } => {
                into.insert(name.clone());
            }
            ExprNode::Lit { .. } => {}
            ExprNode::Op { op, args, param, acc, .. } => {
                let addr = Arc::as_ptr(&cur) as usize;
                if !seen.insert(addr) {
                    continue;
                }
                if let Some(p) = param {
                    let body_idx = if *op == Op::ListFold { 2 } else { 1 };
                    for (i, arg) in args.iter().enumerate() {
                        if i == body_idx {
                            let mut inner = free_variables(arg);
                            inner.remove(p);
                            if let Some(a) = acc {
                                inner.remove(a);
                            }
                            into.extend(inner);
                        } else {
                            stack.push(arg.clone());
                        }
                    }
                } else {
                    for arg in args {
                        stack.push(arg.clone());
                    }
                }
            }
        }
    }
    into
}

pub fn dag_size(e: &Expr) -> usize {
    let mut seen = HashSet::new();
    let mut stack = vec![e.clone()];
    let mut size = 0;
    while let Some(cur) = stack.pop() {
        let addr = Arc::as_ptr(&cur) as usize;
        if !seen.insert(addr) {
            continue;
        }
        size += 1;
        if let ExprNode::Op { args, .. } = cur.as_ref() {
            for arg in args {
                stack.push(arg.clone());
            }
        }
    }
    size
}

pub fn string_literals(e: &Expr, into: &mut BTreeSet<String>) {
    let mut seen = HashSet::new();
    let mut stack = vec![e.clone()];
    while let Some(cur) = stack.pop() {
        match cur.as_ref() {
            ExprNode::Lit { value: Scalar::Str(s), .. } => {
                into.insert(s.clone());
            }
            ExprNode::Op { args, .. } => {
                let addr = Arc::as_ptr(&cur) as usize;
                if seen.insert(addr) {
                    for arg in args {
                        stack.push(arg.clone());
                    }
                }
            }
            _ => {}
        }
    }
}

pub fn integer_literals(e: &Expr, into: &mut BTreeSet<BigInt>) {
    let mut seen = HashSet::new();
    let mut stack = vec![e.clone()];
    while let Some(cur) = stack.pop() {
        match cur.as_ref() {
            ExprNode::Lit { value: Scalar::Int(n), .. } => {
                into.insert(n.clone());
            }
            ExprNode::Op { args, .. } => {
                let addr = Arc::as_ptr(&cur) as usize;
                if seen.insert(addr) {
                    for arg in args {
                        stack.push(arg.clone());
                    }
                }
            }
            _ => {}
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalError {
    DivisionByZero,
    UnboundVariable(String),
    UnknownFunction(String),
    RecursionLimit,
    TypeMismatch(String),
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalError::DivisionByZero => write!(f, "division by zero"),
            EvalError::UnboundVariable(v) => write!(f, "unbound variable {v}"),
            EvalError::UnknownFunction(n) => write!(f, "unknown function {n}"),
            EvalError::RecursionLimit => write!(f, "recursion depth exceeded"),
            EvalError::TypeMismatch(m) => write!(f, "type mismatch: {m}"),
        }
    }
}

impl std::error::Error for EvalError {}

const MAX_CALL_DEPTH: usize = 256;

pub fn evaluate(
    root: &Expr,
    env: &HashMap<String, Scalar>,
    defs: Option<&HashMap<String, FnDef>>,
) -> Result<Scalar, EvalError> {
    eval_depth(root, env, defs, 0)
}

fn eval_depth(
    root: &Expr,
    env: &HashMap<String, Scalar>,
    defs: Option<&HashMap<String, FnDef>>,
    depth: usize,
) -> Result<Scalar, EvalError> {
    if depth > MAX_CALL_DEPTH {
        return Err(EvalError::RecursionLimit);
    }
    match root.as_ref() {
        ExprNode::Lit { value, .. } => return Ok(value.clone()),
        ExprNode::Var { name, .. } => {
            return env
                .get(name)
                .cloned()
                .ok_or_else(|| EvalError::UnboundVariable(name.clone()));
        }
        ExprNode::Op { .. } => {}
    }

    let mut memo: HashMap<usize, Scalar> = HashMap::new();
    let mut stack: Vec<(Expr, u8)> = vec![(root.clone(), 0)];

    let value_of = |e: &Expr, memo: &HashMap<usize, Scalar>| -> Result<Scalar, EvalError> {
        match e.as_ref() {
            ExprNode::Lit { value, .. } => Ok(value.clone()),
            ExprNode::Var { name, .. } => env
                .get(name)
                .cloned()
                .ok_or_else(|| EvalError::UnboundVariable(name.clone())),
            ExprNode::Op { .. } => Ok(memo[&(Arc::as_ptr(e) as usize)].clone()),
        }
    };

    while let Some((e, stage)) = stack.pop() {
        let addr = Arc::as_ptr(&e) as usize;
        if memo.contains_key(&addr) {
            continue;
        }
        let ExprNode::Op {
            ty,
            op,
            args,
            param,
            acc,
            fn_name,
        } = e.as_ref()
        else {
            continue;
        };

        if matches!(op, Op::And | Op::Or) {
            if stage == 0 {
                stack.push((e.clone(), 1));
                if matches!(args[0].as_ref(), ExprNode::Op { .. })
                    && !memo.contains_key(&(Arc::as_ptr(&args[0]) as usize))
                {
                    stack.push((args[0].clone(), 0));
                }
            } else if stage == 1 {
                let left = value_of(&args[0], &memo)?
                    .as_bool()
                    .ok_or_else(|| EvalError::TypeMismatch("expected bool".into()))?;
                if (*op == Op::And && !left) || (*op == Op::Or && left) {
                    memo.insert(addr, Scalar::Bool(left));
                } else {
                    stack.push((e.clone(), 2));
                    if matches!(args[1].as_ref(), ExprNode::Op { .. })
                        && !memo.contains_key(&(Arc::as_ptr(&args[1]) as usize))
                    {
                        stack.push((args[1].clone(), 0));
                    }
                }
            } else {
                let right = value_of(&args[1], &memo)?;
                memo.insert(addr, right);
            }
            continue;
        }

        if *op == Op::Ite {
            if stage == 0 {
                stack.push((e.clone(), 1));
                if matches!(args[0].as_ref(), ExprNode::Op { .. })
                    && !memo.contains_key(&(Arc::as_ptr(&args[0]) as usize))
                {
                    stack.push((args[0].clone(), 0));
                }
            } else if stage == 1 {
                let cond = value_of(&args[0], &memo)?
                    .as_bool()
                    .ok_or_else(|| EvalError::TypeMismatch("expected bool in ite".into()))?;
                let branch = if cond { &args[1] } else { &args[2] };
                stack.push((e.clone(), 2));
                if matches!(branch.as_ref(), ExprNode::Op { .. })
                    && !memo.contains_key(&(Arc::as_ptr(branch) as usize))
                {
                    stack.push((branch.clone(), 0));
                }
            } else {
                let cond = value_of(&args[0], &memo)?.as_bool().unwrap();
                let branch = if cond { &args[1] } else { &args[2] };
                let v = value_of(branch, &memo)?;
                memo.insert(addr, v);
            }
            continue;
        }

        if matches!(
            op,
            Op::ListMap | Op::ListFilter | Op::ListAny | Op::ListAll | Op::ListFold
        ) {
            let body_idx = if *op == Op::ListFold { 2 } else { 1 };
            if stage == 0 {
                stack.push((e.clone(), 1));
                for arg in args[..body_idx].iter().rev() {
                    if matches!(arg.as_ref(), ExprNode::Op { .. })
                        && !memo.contains_key(&(Arc::as_ptr(arg) as usize))
                    {
                        stack.push((arg.clone(), 0));
                    }
                }
                continue;
            }
            let list = match value_of(&args[0], &memo)? {
                Scalar::List(xs) => xs,
                _ => return Err(EvalError::TypeMismatch("expected list".into())),
            };
            let body = &args[body_idx];
            let p_name = param.as_ref().unwrap();
            let mut child = env.clone();
            let res = match op {
                Op::ListMap => {
                    let mut out = Vec::with_capacity(list.len());
                    for item in list {
                        child.insert(p_name.clone(), item);
                        out.push(eval_depth(body, &child, defs, depth + 1)?);
                    }
                    Scalar::List(out)
                }
                Op::ListFilter => {
                    let mut out = Vec::new();
                    for item in list {
                        child.insert(p_name.clone(), item.clone());
                        if eval_depth(body, &child, defs, depth + 1)?.as_bool() == Some(true) {
                            out.push(item);
                        }
                    }
                    Scalar::List(out)
                }
                Op::ListAny => {
                    let mut hit = false;
                    for item in list {
                        child.insert(p_name.clone(), item);
                        if eval_depth(body, &child, defs, depth + 1)?.as_bool() == Some(true) {
                            hit = true;
                            break;
                        }
                    }
                    Scalar::Bool(hit)
                }
                Op::ListAll => {
                    let mut all_ok = true;
                    for item in list {
                        child.insert(p_name.clone(), item);
                        if eval_depth(body, &child, defs, depth + 1)?.as_bool() != Some(true) {
                            all_ok = false;
                            break;
                        }
                    }
                    Scalar::Bool(all_ok)
                }
                Op::ListFold => {
                    let a_name = acc.as_ref().unwrap();
                    let mut acc_val = value_of(&args[1], &memo)?;
                    for item in list {
                        child.insert(a_name.clone(), acc_val);
                        child.insert(p_name.clone(), item);
                        acc_val = eval_depth(body, &child, defs, depth + 1)?;
                    }
                    acc_val
                }
                _ => unreachable!(),
            };
            memo.insert(addr, res);
            continue;
        }

        if stage == 0 {
            stack.push((e.clone(), 1));
            for arg in args.iter().rev() {
                if matches!(arg.as_ref(), ExprNode::Op { .. })
                    && !memo.contains_key(&(Arc::as_ptr(arg) as usize))
                {
                    stack.push((arg.clone(), 0));
                }
            }
            continue;
        }

        let mut vals = Vec::with_capacity(args.len());
        for arg in args {
            vals.push(value_of(arg, &memo)?);
        }

        let res = match op {
            Op::Not => Scalar::Bool(
                !vals[0]
                    .as_bool()
                    .ok_or_else(|| EvalError::TypeMismatch("not".into()))?,
            ),
            Op::Eq => Scalar::Bool(vals[0] == vals[1]),
            Op::Lt => Scalar::Bool(
                vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("lt".into()))?
                    < vals[1]
                        .as_int()
                        .ok_or_else(|| EvalError::TypeMismatch("lt".into()))?,
            ),
            Op::Le => Scalar::Bool(
                vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("le".into()))?
                    <= vals[1]
                        .as_int()
                        .ok_or_else(|| EvalError::TypeMismatch("le".into()))?,
            ),
            Op::Add => Scalar::Int(
                vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("add".into()))?
                    + vals[1]
                        .as_int()
                        .ok_or_else(|| EvalError::TypeMismatch("add".into()))?,
            ),
            Op::Sub => Scalar::Int(
                vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("sub".into()))?
                    - vals[1]
                        .as_int()
                        .ok_or_else(|| EvalError::TypeMismatch("sub".into()))?,
            ),
            Op::Mul => Scalar::Int(
                vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("mul".into()))?
                    * vals[1]
                        .as_int()
                        .ok_or_else(|| EvalError::TypeMismatch("mul".into()))?,
            ),
            Op::Neg => Scalar::Int(
                -vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("neg".into()))?
                    .clone(),
            ),
            Op::Div => {
                let a = vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("div".into()))?;
                let b = vals[1]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("div".into()))?;
                if b.is_zero() {
                    return Err(EvalError::DivisionByZero);
                }
                Scalar::Int(a / b)
            }
            Op::Mod => {
                let a = vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("mod".into()))?;
                let b = vals[1]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("mod".into()))?;
                if b.is_zero() {
                    return Err(EvalError::DivisionByZero);
                }
                Scalar::Int(a % b)
            }
            Op::Fdiv => {
                let a = vals[0]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("fdiv".into()))?;
                let b = vals[1]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("fdiv".into()))?;
                if b.is_zero() {
                    return Err(EvalError::DivisionByZero);
                }
                Scalar::Int(floor_divide(a, b))
            }
            Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitShl | Op::BitShr => {
                let w = vals[0]
                    .as_int()
                    .and_then(ToPrimitive::to_u32)
                    .ok_or_else(|| EvalError::TypeMismatch("bit op width".into()))?;
                let signed = vals[1]
                    .as_bool()
                    .ok_or_else(|| EvalError::TypeMismatch("bit op signed".into()))?;
                let a = vals[2]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("bit op lhs".into()))?;
                let b = vals[3]
                    .as_int()
                    .ok_or_else(|| EvalError::TypeMismatch("bit op rhs".into()))?;
                let v = match op {
                    Op::BitAnd => eval_bit_and(w, signed, a, b),
                    Op::BitOr => eval_bit_or(w, signed, a, b),
                    Op::BitXor => eval_bit_xor(w, signed, a, b),
                    Op::BitShl => eval_bit_shl(w, signed, a, b),
                    Op::BitShr => eval_bit_shr(w, signed, a, b),
                    _ => unreachable!(),
                };
                Scalar::Int(v)
            }
            Op::Concat => Scalar::Str(format!(
                "{}{}",
                vals[0]
                    .as_str()
                    .ok_or_else(|| EvalError::TypeMismatch("concat".into()))?,
                vals[1]
                    .as_str()
                    .ok_or_else(|| EvalError::TypeMismatch("concat".into()))?
            )),
            Op::Str => Scalar::Str(vals[0].js_string()),
            Op::Strlen => Scalar::Int(BigInt::from(utf16_len(
                vals[0]
                    .as_str()
                    .ok_or_else(|| EvalError::TypeMismatch("strlen".into()))?,
            ))),
            Op::StrlenUtf8 => Scalar::Int(BigInt::from(
                vals[0]
                    .as_str()
                    .ok_or_else(|| EvalError::TypeMismatch("strlen_utf8".into()))?
                    .len(),
            )),
            Op::StartsWith => Scalar::Bool(
                vals[0]
                    .as_str()
                    .ok_or_else(|| EvalError::TypeMismatch("startsWith".into()))?
                    .starts_with(
                        vals[1]
                            .as_str()
                            .ok_or_else(|| EvalError::TypeMismatch("startsWith".into()))?,
                    ),
            ),
            Op::EndsWith => Scalar::Bool(
                vals[0]
                    .as_str()
                    .ok_or_else(|| EvalError::TypeMismatch("endsWith".into()))?
                    .ends_with(
                        vals[1]
                            .as_str()
                            .ok_or_else(|| EvalError::TypeMismatch("endsWith".into()))?,
                    ),
            ),
            Op::Includes => Scalar::Bool(
                vals[0]
                    .as_str()
                    .ok_or_else(|| EvalError::TypeMismatch("includes".into()))?
                    .contains(
                        vals[1]
                            .as_str()
                            .ok_or_else(|| EvalError::TypeMismatch("includes".into()))?,
                    ),
            ),
            Op::ListLit => Scalar::List(vals),
            Op::ListLen => Scalar::Int(BigInt::from(
                vals[0]
                    .as_list()
                    .ok_or_else(|| EvalError::TypeMismatch("listLen".into()))?
                    .len(),
            )),
            Op::ListConcat => {
                let mut out = vals[0]
                    .as_list()
                    .ok_or_else(|| EvalError::TypeMismatch("listConcat".into()))?
                    .to_vec();
                out.extend_from_slice(
                    vals[1]
                        .as_list()
                        .ok_or_else(|| EvalError::TypeMismatch("listConcat".into()))?,
                );
                Scalar::List(out)
            }
            Op::ListReverse => {
                let mut out = vals[0]
                    .as_list()
                    .ok_or_else(|| EvalError::TypeMismatch("listReverse".into()))?
                    .to_vec();
                out.reverse();
                Scalar::List(out)
            }
            Op::ListElem => {
                let list = vals[0]
                    .as_list()
                    .ok_or_else(|| EvalError::TypeMismatch("listElem".into()))?;
                Scalar::Bool(list.iter().any(|x| x == &vals[1]))
            }
            Op::ListHead => {
                let list = vals[0]
                    .as_list()
                    .ok_or_else(|| EvalError::TypeMismatch("listHead".into()))?;
                if let Some(first) = list.first() {
                    first.clone()
                } else {
                    match ty {
                        Ty::Bool => Scalar::Bool(false),
                        Ty::Int => Scalar::Int(BigInt::zero()),
                        Ty::Str => Scalar::Str(String::new()),
                        _ => Scalar::List(Vec::new()),
                    }
                }
            }
            Op::ListTail => {
                let list = vals[0]
                    .as_list()
                    .ok_or_else(|| EvalError::TypeMismatch("listTail".into()))?;
                Scalar::List(if list.is_empty() {
                    Vec::new()
                } else {
                    list[1..].to_vec()
                })
            }
            Op::Call => {
                let name = fn_name.as_ref().unwrap();
                let def = defs
                    .and_then(|d| d.get(name))
                    .ok_or_else(|| EvalError::UnknownFunction(name.clone()))?;
                let mut child = HashMap::new();
                for (p, v) in def.params.iter().zip(vals) {
                    child.insert(p.name.clone(), v);
                }
                eval_depth(&def.body, &child, defs, depth + 1)?
            }
            Op::And
            | Op::Or
            | Op::Ite
            | Op::ListMap
            | Op::ListFilter
            | Op::ListAny
            | Op::ListAll
            | Op::ListFold => unreachable!(),
        };
        memo.insert(addr, res);
    }

    Ok(memo[&(Arc::as_ptr(root) as usize)].clone())
}

pub fn show_scalar(value: &Scalar, num: bool) -> String {
    match value {
        Scalar::List(items) => {
            let inner: Vec<String> = items.iter().map(|i| show_scalar(i, num)).collect();
            format!("[{}]", inner.join(", "))
        }
        Scalar::Int(n) => {
            if num {
                n.to_string()
            } else {
                format!("{n}n")
            }
        }
        Scalar::Bool(b) => b.to_string(),
        Scalar::Str(s) => serde_json::to_string(s).unwrap_or_else(|_| format!("{s:?}")),
    }
}

pub fn max_safe_js_int() -> BigInt {
    (BigInt::from(1u64) << 53) - 1
}

pub fn in_int_range(e: Expr, min: BigInt, max: BigInt) -> Expr {
    and(le(lit_int(min), e.clone()), le(e, lit_int(max)))
}

pub fn bigint_to_i64_saturating(n: &BigInt) -> i64 {
    n.to_i64().unwrap_or_else(|| {
        if n.is_negative() {
            i64::MIN
        } else {
            i64::MAX
        }
    })
}
