use crate::loader::{
    self, CrateIndex, EnumEntry, EnumVariantFields, FnEntry, LawMeta, Ns, PathRoot,
};
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};
use pudding_core::ir::{
    self, Binder, Expr, FnDef, FnParam, Obligation, ObligationKind, ObligationSides, Scalar, Ty,
};
use quote::ToTokens;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use syn::spanned::Spanned;
use syn::{
    BinOp, Block, Expr as SynExpr, ExprArray, ExprBinary, ExprBlock, ExprCall, ExprCast,
    ExprClosure, ExprField, ExprForLoop, ExprIf, ExprIndex, ExprLet, ExprLit, ExprMacro,
    ExprMatch, ExprMethodCall, ExprParen, ExprPath, ExprRange, ExprReference, ExprReturn,
    ExprStruct, ExprTry, ExprTuple, ExprUnary, FnArg, GenericArgument, Lit, Member, Pat,
    PathArguments, RangeLimits, ReturnType, Stmt, Type, UnOp,
};

#[derive(Debug, Clone)]
pub struct Unsupported {
    pub message: String,
    pub file: String,
    pub line: usize,
    pub column: usize,
}

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} ({}:{}:{})", self.message, self.file, self.line, self.column)
    }
}

#[derive(Debug, Clone)]
pub struct TranslatedLaw {
    pub binders: Vec<Binder>,
    pub obligations: Vec<Obligation>,
    pub fn_defs: Vec<FnDef>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntSpec {
    pub name: &'static str,
    pub signed: bool,
    pub bits: u8,
    pub min: BigInt,
    pub max: BigInt,
    /// If the value came from a bounded domain wrapper (`Int<MIN, MAX>`, `UInt`, `USize`).
    pub bounded_wrapper: bool,
    pub range_min: Option<BigInt>,
    pub range_max: Option<BigInt>,
}

impl IntSpec {
    pub fn from_name(name: &str) -> Option<Self> {
        let (canonical, signed, bits, min, max): (&'static str, bool, u8, i128, i128) = match name {
            "i8" => ("i8", true, 8, i8::MIN as i128, i8::MAX as i128),
            "i16" => ("i16", true, 16, i16::MIN as i128, i16::MAX as i128),
            "i32" => ("i32", true, 32, i32::MIN as i128, i32::MAX as i128),
            "i64" => ("i64", true, 64, i64::MIN as i128, i64::MAX as i128),
            "i128" => ("i128", true, 128, i128::MIN, i128::MAX),
            "isize" => (
                "isize",
                true,
                isize::BITS as u8,
                isize::MIN as i128,
                isize::MAX as i128,
            ),
            "u8" => ("u8", false, 8, 0, u8::MAX as i128),
            "u16" => ("u16", false, 16, 0, u16::MAX as i128),
            "u32" => ("u32", false, 32, 0, u32::MAX as i128),
            "u64" => ("u64", false, 64, 0, u64::MAX as i128),
            "usize" => (
                "usize",
                false,
                usize::BITS as u8,
                0,
                usize::MAX as i128,
            ),
            "u128" => {
                return Some(Self {
                    name: "u128",
                    signed: false,
                    bits: 128,
                    min: BigInt::zero(),
                    max: BigInt::from(u128::MAX),
                    bounded_wrapper: false,
                    range_min: None,
                    range_max: None,
                });
            }
            _ => return None,
        };
        Some(Self {
            name: canonical,
            signed,
            bits,
            min: BigInt::from(min),
            max: BigInt::from(max),
            bounded_wrapper: false,
            range_min: None,
            range_max: None,
        })
    }

    pub fn unwrapped(&self) -> Self {
        let mut s = self.clone();
        s.bounded_wrapper = false;
        s.range_min = None;
        s.range_max = None;
        s
    }

    pub fn effective_bounds(&self) -> (BigInt, BigInt) {
        (
            self.range_min.clone().unwrap_or_else(|| self.min.clone()),
            self.range_max.clone().unwrap_or_else(|| self.max.clone()),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RType {
    Unit,
    Never,
    Bool,
    Int(IntSpec),
    Str,
    Option(Box<RType>),
    Result(Box<RType>, Box<RType>),
    List(Box<RType>),
    Enum(String),
    Struct(String),
    Tuple(Vec<RType>),
}

impl RType {
    fn scalar_ir_ty(&self) -> Option<Ty> {
        match self {
            RType::Bool => Some(Ty::Bool),
            RType::Int(_) => Some(Ty::Int),
            RType::Str => Some(Ty::Str),
            _ => None,
        }
    }

    fn ir_ty(&self) -> Option<Ty> {
        match self {
            RType::Bool => Some(Ty::Bool),
            RType::Int(_) => Some(Ty::Int),
            RType::Str => Some(Ty::Str),
            RType::List(elem) => elem.scalar_ir_ty().and_then(Ty::list_of),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub enum EnumPayload {
    Unit,
    Tuple(Vec<SVal>),
    Struct(BTreeMap<String, SVal>),
}

#[derive(Debug, Clone)]
pub(crate) struct LocalImport {
    target: String,
    root: PathRoot,
    type_only: bool,
    is_glob: bool,
}

#[derive(Debug, Clone)]
pub struct DeferredMap {
    id: usize,
    closure: ExprClosure,
    captured_scopes: Vec<HashMap<String, usize>>,
    captured_local_imports: Vec<HashMap<String, Vec<LocalImport>>>,
    /// Snapshot of outer `frame.vars` for `move |...| ...` closures; carried across items.
    move_snapshot: Option<HashMap<usize, SVal>>,
}

#[derive(Debug, Clone)]
pub enum SVal {
    Unit,
    Never,
    Bool(Expr),
    Int { expr: Expr, spec: IntSpec },
    Str(Expr),
    Option {
        is_some: Expr,
        inner: Box<SVal>,
        inner_ty: RType,
    },
    Result {
        is_ok: Expr,
        ok_val: Box<SVal>,
        err_val: Box<SVal>,
        ok_ty: RType,
        err_ty: RType,
    },
    List {
        expr: Expr,
        elem_ty: RType,
    },
    Iter {
        expr: Expr,
        elem_ty: RType,
    },
    /// Bounded-length list/slice of non-scalar elements (structs, enums, tuples, nested Vecs).
    FixedList {
        len: Expr,
        elems: Vec<SVal>,
        elem_ty: RType,
    },
    FixedIter {
        offset: Expr,
        len: Expr,
        elems: Vec<SVal>,
        elem_ty: RType,
        maps: Vec<DeferredMap>,
    },
    Enum {
        name: String,
        tag: Expr,
        payloads: Vec<EnumPayload>,
    },
    Struct {
        name: String,
        fields: BTreeMap<String, SVal>,
    },
    Tuple(Vec<SVal>),
}

impl SVal {
    fn as_bool(&self, ctx: &Translator<'_>, span: proc_macro2::Span) -> Result<Expr, Unsupported> {
        match self {
            SVal::Bool(e) => Ok(e.clone()),
            _ => Err(ctx.unsup(span, "expected a `bool` expression")),
        }
    }

    fn as_int(
        &self,
        ctx: &Translator<'_>,
        span: proc_macro2::Span,
    ) -> Result<(Expr, IntSpec), Unsupported> {
        match self {
            SVal::Int { expr, spec } => Ok((expr.clone(), spec.clone())),
            _ => Err(ctx.unsup(span, "expected an integer expression")),
        }
    }

    fn as_str(&self, ctx: &Translator<'_>, span: proc_macro2::Span) -> Result<Expr, Unsupported> {
        match self {
            SVal::Str(e) => Ok(e.clone()),
            _ => Err(ctx.unsup(span, "expected a string expression")),
        }
    }

    fn as_ir_expr(&self) -> Option<Expr> {
        match self {
            SVal::Bool(e) | SVal::Int { expr: e, .. } | SVal::Str(e) | SVal::List { expr: e, .. } => {
                Some(e.clone())
            }
            _ => None,
        }
    }

    fn from_ir_expr(expr: Expr, ty: &RType) -> Option<SVal> {
        match ty {
            RType::Bool => Some(SVal::Bool(expr)),
            RType::Int(spec) => Some(SVal::Int {
                expr,
                spec: spec.unwrapped(),
            }),
            RType::Str => Some(SVal::Str(expr)),
            RType::List(elem) => Some(SVal::List {
                expr,
                elem_ty: (**elem).clone(),
            }),
            _ => None,
        }
    }

    fn rtype(&self) -> RType {
        match self {
            SVal::Unit => RType::Unit,
            SVal::Never => RType::Never,
            SVal::Bool(_) => RType::Bool,
            SVal::Int { spec, .. } => RType::Int(spec.clone()),
            SVal::Str(_) => RType::Str,
            SVal::Option { inner_ty, .. } => RType::Option(Box::new(inner_ty.clone())),
            SVal::Result { ok_ty, err_ty, .. } => {
                RType::Result(Box::new(ok_ty.clone()), Box::new(err_ty.clone()))
            }
            SVal::List { elem_ty, .. }
            | SVal::Iter { elem_ty, .. }
            | SVal::FixedList { elem_ty, .. }
            | SVal::FixedIter { elem_ty, .. } => RType::List(Box::new(elem_ty.clone())),
            SVal::Enum { name, .. } => RType::Enum(name.clone()),
            SVal::Struct { name, .. } => RType::Struct(name.clone()),
            SVal::Tuple(xs) => RType::Tuple(xs.iter().map(SVal::rtype).collect()),
        }
    }
}

fn default_sval(ty: &RType, index: &CrateIndex) -> Option<SVal> {
    default_sval_depth(ty, index, 0)
}

fn default_enum_payloads(en: &EnumEntry, index: &CrateIndex, depth: usize) -> Option<Vec<EnumPayload>> {
    if depth > 8 {
        return None;
    }
    let mut payloads = Vec::with_capacity(en.variants.len());
    for v in &en.variants {
        let p = match &v.fields {
            EnumVariantFields::Unit => EnumPayload::Unit,
            EnumVariantFields::Tuple(tys) => {
                let mut vals = Vec::with_capacity(tys.len());
                for t in tys {
                    let rty = resolve_type(index, &en.file, &en.module_path, t).ok()?;
                    vals.push(default_sval_depth(&rty, index, depth + 1)?);
                }
                EnumPayload::Tuple(vals)
            }
            EnumVariantFields::Struct(fields) => {
                let mut map = BTreeMap::new();
                for (fname, fty) in fields {
                    let rty = resolve_type(index, &en.file, &en.module_path, fty).ok()?;
                    map.insert(fname.clone(), default_sval_depth(&rty, index, depth + 1)?);
                }
                EnumPayload::Struct(map)
            }
        };
        payloads.push(p);
    }
    Some(payloads)
}

fn default_sval_depth(ty: &RType, index: &CrateIndex, depth: usize) -> Option<SVal> {
    if depth > 8 {
        return None;
    }
    match ty {
        RType::Unit | RType::Never => Some(SVal::Unit),
        RType::Bool => Some(SVal::Bool(ir::false_expr())),
        RType::Int(spec) => Some(SVal::Int {
            expr: ir::lit_int(0),
            spec: spec.clone(),
        }),
        RType::Str => Some(SVal::Str(ir::lit_str(""))),
        RType::Enum(name) => {
            let en = index.enums.get(name)?;
            let payloads = default_enum_payloads(en, index, depth + 1)?;
            Some(SVal::Enum {
                name: name.clone(),
                tag: ir::lit_int(0),
                payloads,
            })
        }
        RType::Option(inner) => Some(SVal::Option {
            is_some: ir::false_expr(),
            inner: Box::new(default_sval_depth(inner, index, depth + 1)?),
            inner_ty: (**inner).clone(),
        }),
        RType::Result(ok_ty, err_ty) => Some(SVal::Result {
            is_ok: ir::false_expr(),
            ok_val: Box::new(default_sval_depth(ok_ty, index, depth + 1)?),
            err_val: Box::new(default_sval_depth(err_ty, index, depth + 1)?),
            ok_ty: (**ok_ty).clone(),
            err_ty: (**err_ty).clone(),
        }),
        RType::List(elem) => {
            if let Some(list_ty) = elem.scalar_ir_ty().and_then(Ty::list_of) {
                Some(SVal::List {
                    expr: ir::list_lit(list_ty, Vec::new()),
                    elem_ty: (**elem).clone(),
                })
            } else {
                Some(SVal::FixedList {
                    len: ir::lit_int(0),
                    elems: Vec::new(),
                    elem_ty: (**elem).clone(),
                })
            }
        }
        RType::Tuple(tys) => {
            let vals: Option<Vec<SVal>> = tys
                .iter()
                .map(|t| default_sval_depth(t, index, depth + 1))
                .collect();
            Some(SVal::Tuple(vals?))
        }
        RType::Struct(name) => {
            let entry = index.structs.get(name)?;
            let mut fields = BTreeMap::new();
            for (fname, fty) in &entry.fields {
                let rty = resolve_type(index, &entry.file, &entry.module_path, fty).ok()?;
                fields.insert(fname.clone(), default_sval_depth(&rty, index, depth + 1)?);
            }
            Some(SVal::Struct {
                name: name.clone(),
                fields,
            })
        }
    }
}

fn merge_enum_payload(cond: &Expr, a: &EnumPayload, b: &EnumPayload) -> Option<EnumPayload> {
    match (a, b) {
        (EnumPayload::Unit, EnumPayload::Unit) => Some(EnumPayload::Unit),
        (EnumPayload::Tuple(xs), EnumPayload::Tuple(ys)) if xs.len() == ys.len() => {
            let merged: Option<Vec<SVal>> = xs
                .iter()
                .zip(ys.iter())
                .map(|(x, y)| merge_sval(cond, x, y))
                .collect();
            Some(EnumPayload::Tuple(merged?))
        }
        (EnumPayload::Struct(fa), EnumPayload::Struct(fb)) if fa.len() == fb.len() => {
            let mut out = BTreeMap::new();
            for (k, va) in fa {
                let vb = fb.get(k)?;
                out.insert(k.clone(), merge_sval(cond, va, vb)?);
            }
            Some(EnumPayload::Struct(out))
        }
        _ => None,
    }
}

fn and_all(parts: Vec<Expr>) -> Expr {
    parts.into_iter().fold(ir::true_expr(), ir::and)
}

fn eq_enum_payload(a: &EnumPayload, b: &EnumPayload, index: &CrateIndex) -> Option<Expr> {
    match (a, b) {
        (EnumPayload::Unit, EnumPayload::Unit) => Some(ir::true_expr()),
        (EnumPayload::Tuple(xs), EnumPayload::Tuple(ys)) if xs.len() == ys.len() => {
            let mut parts = Vec::with_capacity(xs.len());
            for (x, y) in xs.iter().zip(ys.iter()) {
                parts.push(eq_sval(x, y, index)?);
            }
            Some(and_all(parts))
        }
        (EnumPayload::Struct(fa), EnumPayload::Struct(fb)) if fa.len() == fb.len() => {
            let mut parts = Vec::with_capacity(fa.len());
            for (k, va) in fa {
                let vb = fb.get(k)?;
                parts.push(eq_sval(va, vb, index)?);
            }
            Some(and_all(parts))
        }
        _ => None,
    }
}

fn types_compatible(actual: &RType, expected: &RType) -> bool {
    if matches!(actual, RType::Never) || matches!(expected, RType::Never) {
        return true;
    }
    match (actual, expected) {
        (RType::Unit, RType::Unit) | (RType::Bool, RType::Bool) | (RType::Str, RType::Str) => true,
        (RType::Int(a), RType::Int(b)) => a.name == b.name,
        (RType::Enum(a), RType::Enum(b)) | (RType::Struct(a), RType::Struct(b)) => a == b,
        (RType::Option(a), RType::Option(b)) | (RType::List(a), RType::List(b)) => {
            types_compatible(a, b)
        }
        (RType::Result(oa, ea), RType::Result(ob, eb)) => {
            types_compatible(oa, ob) && types_compatible(ea, eb)
        }
        (RType::Tuple(xs), RType::Tuple(ys)) => {
            xs.len() == ys.len()
                && xs.iter().zip(ys.iter()).all(|(a, b)| types_compatible(a, b))
        }
        _ => false,
    }
}

fn same_sval(a: &SVal, b: &SVal) -> bool {
    match (a, b) {
        (SVal::Unit, SVal::Unit) | (SVal::Never, SVal::Never) => true,
        (SVal::Bool(ea), SVal::Bool(eb)) | (SVal::Str(ea), SVal::Str(eb)) => ir::same(ea, eb),
        (
            SVal::Int { expr: ea, spec: sa },
            SVal::Int { expr: eb, spec: sb },
        ) => sa.name == sb.name && ir::same(ea, eb),
        (
            SVal::Option { is_some: sa, inner: ia, .. },
            SVal::Option { is_some: sb, inner: ib, .. },
        ) => ir::same(sa, sb) && same_sval(ia, ib),
        (
            SVal::Result { is_ok: oa, ok_val: va, err_val: ea, .. },
            SVal::Result { is_ok: ob, ok_val: vb, err_val: eb, .. },
        ) => ir::same(oa, ob) && same_sval(va, vb) && same_sval(ea, eb),
        (
            SVal::List { expr: ea, elem_ty: ta },
            SVal::List { expr: eb, elem_ty: tb },
        )
        | (
            SVal::Iter { expr: ea, elem_ty: ta },
            SVal::Iter { expr: eb, elem_ty: tb },
        ) => types_compatible(ta, tb) && ir::same(ea, eb),
        (
            SVal::FixedList { len: la, elems: ea, elem_ty: ta },
            SVal::FixedList { len: lb, elems: eb, elem_ty: tb },
        ) => {
            types_compatible(ta, tb)
                && ir::same(la, lb)
                && ea.len() == eb.len()
                && ea.iter().zip(eb.iter()).all(|(u, v)| same_sval(u, v))
        }
        (
            SVal::FixedIter { offset: oa, len: la, elems: ea, elem_ty: ta, maps: ma },
            SVal::FixedIter { offset: ob, len: lb, elems: eb, elem_ty: tb, maps: mb },
        ) => {
            same_deferred_maps(ma, mb)
                && types_compatible(ta, tb)
                && ir::same(oa, ob)
                && ir::same(la, lb)
                && ea.len() == eb.len()
                && ea.iter().zip(eb.iter()).all(|(u, v)| same_sval(u, v))
        }
        (
            SVal::Enum { name: na, tag: ta, payloads: pa },
            SVal::Enum { name: nb, tag: tb, payloads: pb },
        ) => {
            na == nb
                && ir::same(ta, tb)
                && pa.len() == pb.len()
                && pa.iter().zip(pb.iter()).all(|(x, y)| match (x, y) {
                    (EnumPayload::Unit, EnumPayload::Unit) => true,
                    (EnumPayload::Tuple(xs), EnumPayload::Tuple(ys)) => {
                        xs.len() == ys.len()
                            && xs.iter().zip(ys.iter()).all(|(u, v)| same_sval(u, v))
                    }
                    (EnumPayload::Struct(fa), EnumPayload::Struct(fb)) => {
                        fa.len() == fb.len()
                            && fa.iter().all(|(k, v)| fb.get(k).is_some_and(|w| same_sval(v, w)))
                    }
                    _ => false,
                })
        }
        (
            SVal::Struct { name: na, fields: fa },
            SVal::Struct { name: nb, fields: fb },
        ) => {
            na == nb
                && fa.len() == fb.len()
                && fa.iter().all(|(k, v)| fb.get(k).is_some_and(|w| same_sval(v, w)))
        }
        (SVal::Tuple(xs), SVal::Tuple(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(u, v)| same_sval(u, v))
        }
        _ => false,
    }
}

fn merge_sval(cond: &Expr, a: &SVal, b: &SVal) -> Option<SVal> {
    match (a, b) {
        (SVal::Never, other) | (other, SVal::Never) => Some(other.clone()),
        (SVal::Unit, SVal::Unit) => Some(SVal::Unit),
        (SVal::Bool(ea), SVal::Bool(eb)) => Some(SVal::Bool(ir::ite(
            cond.clone(),
            ea.clone(),
            eb.clone(),
        ))),
        (
            SVal::Int {
                expr: ea,
                spec: sa,
            },
            SVal::Int {
                expr: eb,
                spec: sb,
            },
        ) if sa.name == sb.name => Some(SVal::Int {
            expr: ir::ite(cond.clone(), ea.clone(), eb.clone()),
            spec: sa.unwrapped(),
        }),
        (SVal::Str(ea), SVal::Str(eb)) => Some(SVal::Str(ir::ite(
            cond.clone(),
            ea.clone(),
            eb.clone(),
        ))),
        (
            SVal::Enum {
                name: na,
                tag: ta,
                payloads: pa,
            },
            SVal::Enum {
                name: nb,
                tag: tb,
                payloads: pb,
            },
        ) if na == nb && pa.len() == pb.len() => {
            let payloads: Option<Vec<EnumPayload>> = pa
                .iter()
                .zip(pb.iter())
                .map(|(x, y)| merge_enum_payload(cond, x, y))
                .collect();
            Some(SVal::Enum {
                name: na.clone(),
                tag: ir::ite(cond.clone(), ta.clone(), tb.clone()),
                payloads: payloads?,
            })
        }
        (
            SVal::Option {
                is_some: sa,
                inner: ia,
                inner_ty: ita,
            },
            SVal::Option {
                is_some: sb,
                inner: ib,
                inner_ty: itb,
            },
        ) => {
            let (inner, inner_ty) = if sa.is_false() {
                ((**ib).clone(), itb.clone())
            } else if sb.is_false() {
                ((**ia).clone(), ita.clone())
            } else {
                (merge_sval(cond, ia, ib)?, ita.clone())
            };
            Some(SVal::Option {
                is_some: ir::ite(cond.clone(), sa.clone(), sb.clone()),
                inner: Box::new(inner),
                inner_ty,
            })
        }
        (
            SVal::Result {
                is_ok: oa,
                ok_val: va,
                err_val: ea,
                ok_ty: ota,
                err_ty: eta,
            },
            SVal::Result {
                is_ok: ob,
                ok_val: vb,
                err_val: eb,
                ok_ty: otb,
                err_ty: etb,
            },
        ) => {
            let (ok_val, ok_ty) = if oa.is_false() {
                ((**vb).clone(), otb.clone())
            } else if ob.is_false() {
                ((**va).clone(), ota.clone())
            } else {
                (merge_sval(cond, va, vb)?, ota.clone())
            };
            let (err_val, err_ty) = if oa.is_true() {
                ((**eb).clone(), etb.clone())
            } else if ob.is_true() {
                ((**ea).clone(), eta.clone())
            } else {
                (merge_sval(cond, ea, eb)?, eta.clone())
            };
            Some(SVal::Result {
                is_ok: ir::ite(cond.clone(), oa.clone(), ob.clone()),
                ok_val: Box::new(ok_val),
                err_val: Box::new(err_val),
                ok_ty,
                err_ty,
            })
        }
        (
            SVal::List {
                expr: ea,
                elem_ty: ta,
            },
            SVal::List {
                expr: eb,
                elem_ty: tb,
            },
        ) if ta.scalar_ir_ty() == tb.scalar_ir_ty() => Some(SVal::List {
            expr: ir::ite(cond.clone(), ea.clone(), eb.clone()),
            elem_ty: ta.clone(),
        }),
        (
            SVal::FixedList {
                len: la,
                elems: ea,
                elem_ty: ta,
            },
            SVal::FixedList {
                len: lb,
                elems: eb,
                elem_ty: tb,
            },
        ) if types_compatible(ta, tb) => {
            let max_n = ea.len().max(eb.len());
            if max_n > 64 {
                return None;
            }
            let mut merged = Vec::with_capacity(max_n);
            for i in 0..max_n {
                match (ea.get(i), eb.get(i)) {
                    (Some(va), Some(vb)) => merged.push(merge_sval(cond, va, vb)?),
                    (Some(va), None) => merged.push(va.clone()),
                    (None, Some(vb)) => merged.push(vb.clone()),
                    (None, None) => unreachable!(),
                }
            }
            Some(SVal::FixedList {
                len: ir::ite(cond.clone(), la.clone(), lb.clone()),
                elems: merged,
                elem_ty: ta.clone(),
            })
        }
        (
            SVal::FixedIter {
                offset: oa,
                len: la,
                elems: ea,
                elem_ty: ta,
                maps: ma,
            },
            SVal::FixedIter {
                offset: ob,
                len: lb,
                elems: eb,
                elem_ty: tb,
                maps: mb,
            },
        ) if same_deferred_maps(ma, mb) && types_compatible(ta, tb) => {
            let max_n = ea.len().max(eb.len());
            if max_n > 64 {
                return None;
            }
            let mut merged = Vec::with_capacity(max_n);
            for i in 0..max_n {
                match (ea.get(i), eb.get(i)) {
                    (Some(va), Some(vb)) => merged.push(merge_sval(cond, va, vb)?),
                    (Some(va), None) => merged.push(va.clone()),
                    (None, Some(vb)) => merged.push(vb.clone()),
                    (None, None) => unreachable!(),
                }
            }
            Some(SVal::FixedIter {
                offset: ir::ite(cond.clone(), oa.clone(), ob.clone()),
                len: ir::ite(cond.clone(), la.clone(), lb.clone()),
                elems: merged,
                elem_ty: ta.clone(),
                maps: ma.clone(),
            })
        }
        (SVal::Tuple(xs), SVal::Tuple(ys)) if xs.len() == ys.len() => {
            let merged: Option<Vec<SVal>> = xs
                .iter()
                .zip(ys.iter())
                .map(|(x, y)| merge_sval(cond, x, y))
                .collect();
            Some(SVal::Tuple(merged?))
        }
        (
            SVal::Struct {
                name: na,
                fields: fa,
            },
            SVal::Struct {
                name: nb,
                fields: fb,
            },
        ) if na == nb && fa.len() == fb.len() => {
            let mut out = BTreeMap::new();
            for (k, va) in fa {
                let vb = fb.get(k)?;
                out.insert(k.clone(), merge_sval(cond, va, vb)?);
            }
            Some(SVal::Struct {
                name: na.clone(),
                fields: out,
            })
        }
        _ => None,
    }
}

fn eq_sval(a: &SVal, b: &SVal, index: &CrateIndex) -> Option<Expr> {
    match (a, b) {
        (SVal::Unit, SVal::Unit) => Some(ir::true_expr()),
        (SVal::Bool(ea), SVal::Bool(eb)) => Some(ir::eq(ea.clone(), eb.clone())),
        (
            SVal::Int {
                expr: ea,
                spec: sa,
            },
            SVal::Int {
                expr: eb,
                spec: sb,
            },
        ) if sa.name == sb.name => Some(ir::eq(ea.clone(), eb.clone())),
        (SVal::Str(ea), SVal::Str(eb)) => Some(ir::eq(ea.clone(), eb.clone())),
        (
            SVal::Enum {
                name: na,
                tag: ta,
                payloads: pa,
            },
            SVal::Enum {
                name: nb,
                tag: tb,
                payloads: pb,
            },
        ) if na == nb && pa.len() == pb.len() && index.has_derived_partial_eq(na) => {
            let mut parts = vec![ir::eq(ta.clone(), tb.clone())];
            for (i, (x, y)) in pa.iter().zip(pb.iter()).enumerate() {
                if matches!(x, EnumPayload::Unit) && matches!(y, EnumPayload::Unit) {
                    continue;
                }
                let peq = eq_enum_payload(x, y, index)?;
                let is_tag = ir::eq(ta.clone(), ir::lit_int(i as u64));
                parts.push(ir::or(ir::not(is_tag), peq));
            }
            Some(and_all(parts))
        }
        (
            SVal::Option {
                is_some: sa,
                inner: ia,
                ..
            },
            SVal::Option {
                is_some: sb,
                inner: ib,
                ..
            },
        ) => {
            let both_none = ir::and(ir::not(sa.clone()), ir::not(sb.clone()));
            let both_some = if sa.is_false() || sb.is_false() {
                ir::false_expr()
            } else {
                ir::and(ir::and(sa.clone(), sb.clone()), eq_sval(ia, ib, index)?)
            };
            Some(ir::or(both_none, both_some))
        }
        (
            SVal::Result {
                is_ok: oa,
                ok_val: va,
                err_val: ea,
                ..
            },
            SVal::Result {
                is_ok: ob,
                ok_val: vb,
                err_val: eb,
                ..
            },
        ) => {
            let both_ok = if oa.is_false() || ob.is_false() {
                ir::false_expr()
            } else {
                ir::and(ir::and(oa.clone(), ob.clone()), eq_sval(va, vb, index)?)
            };
            let both_err = if oa.is_true() || ob.is_true() {
                ir::false_expr()
            } else {
                ir::and(
                    ir::and(ir::not(oa.clone()), ir::not(ob.clone())),
                    eq_sval(ea, eb, index)?,
                )
            };
            Some(ir::or(both_ok, both_err))
        }
        (
            SVal::List { expr: ea, elem_ty: ta },
            SVal::List { expr: eb, elem_ty: tb },
        ) if types_compatible(ta, tb) => Some(ir::eq(ea.clone(), eb.clone())),
        (
            SVal::FixedList { len, elems, elem_ty: ta },
            SVal::List { expr: eb, elem_ty: tb },
        ) if types_compatible(ta, tb) => {
            let ea = fixed_list_to_scalar_ir(&ir::lit_int(0), len, elems, ta)?;
            Some(ir::eq(ea, eb.clone()))
        }
        (
            SVal::List { expr: ea, elem_ty: ta },
            SVal::FixedList { len, elems, elem_ty: tb },
        ) if types_compatible(ta, tb) => {
            let eb = fixed_list_to_scalar_ir(&ir::lit_int(0), len, elems, tb)?;
            Some(ir::eq(ea.clone(), eb))
        }
        (
            SVal::FixedList { len: la, elems: ea, elem_ty: ta },
            SVal::FixedList { len: lb, elems: eb, elem_ty: tb },
        ) if types_compatible(ta, tb) => {
            let mut parts = vec![ir::eq(la.clone(), lb.clone())];
            let min_n = ea.len().min(eb.len());
            for i in 0..min_n {
                let peq = eq_sval(&ea[i], &eb[i], index)?;
                let in_len = ir::lt(ir::lit_int(i as u64), la.clone());
                parts.push(ir::or(ir::not(in_len), peq));
            }
            Some(and_all(parts))
        }
        (SVal::Tuple(xs), SVal::Tuple(ys)) if xs.len() == ys.len() => {
            let mut parts = Vec::with_capacity(xs.len());
            for (x, y) in xs.iter().zip(ys.iter()) {
                parts.push(eq_sval(x, y, index)?);
            }
            Some(ir::all(parts))
        }
        (
            SVal::Struct {
                name: na,
                fields: fa,
            },
            SVal::Struct {
                name: nb,
                fields: fb,
            },
        ) if na == nb && fa.len() == fb.len() && index.has_derived_partial_eq(na) => {
            let mut parts = Vec::with_capacity(fa.len());
            for (k, va) in fa {
                let vb = fb.get(k)?;
                parts.push(eq_sval(va, vb, index)?);
            }
            Some(ir::all(parts))
        }
        _ => None,
    }
}

fn eval_const_bigint(expr: &SynExpr) -> Option<BigInt> {
    match expr {
        SynExpr::Lit(ExprLit {
            lit: Lit::Int(li), ..
        }) => li.base10_digits().parse::<BigInt>().ok(),
        SynExpr::Unary(ExprUnary {
            op: UnOp::Neg(_),
            expr,
            ..
        }) => eval_const_bigint(expr).map(|v| -v),
        SynExpr::Paren(p) => eval_const_bigint(&p.expr),
        SynExpr::Group(g) => eval_const_bigint(&g.expr),
        SynExpr::Block(b) if b.block.stmts.len() == 1 => {
            if let Stmt::Expr(e, None) = &b.block.stmts[0] {
                eval_const_bigint(e)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn resolve_type(
    index: &CrateIndex,
    file: &Path,
    mod_path: &[String],
    ty: &Type,
) -> Result<RType, String> {
    let mut visited_aliases = HashSet::new();
    resolve_type_scoped(
        index,
        file,
        mod_path,
        ty,
        &HashMap::new(),
        &[],
        &mut visited_aliases,
    )
}

fn resolve_type_env(
    index: &CrateIndex,
    file: &Path,
    mod_path: &[String],
    ty: &Type,
    type_params: &HashMap<String, RType>,
) -> Result<RType, String> {
    let mut visited_aliases = HashSet::new();
    resolve_type_scoped(
        index,
        file,
        mod_path,
        ty,
        type_params,
        &[],
        &mut visited_aliases,
    )
}

fn expand_scoped_segs(
    leading_colon: bool,
    segs: &[String],
    ns: Ns,
    type_params: &HashMap<String, RType>,
    local_imports: &[HashMap<String, Vec<LocalImport>>],
) -> (PathRoot, Vec<String>) {
    let Some(first) = segs.first() else {
        return (PathRoot::Relative, Vec::new());
    };
    if leading_colon {
        return (PathRoot::LeadingColon, segs.to_vec());
    }
    if first == "Self"
        && let Some(RType::Struct(canon) | RType::Enum(canon)) = type_params.get("Self")
    {
        let mut out: Vec<String> = canon.split("::").map(String::from).collect();
        out.extend_from_slice(&segs[1..]);
        return (PathRoot::Canonical, out);
    }
    for scope in local_imports.iter().rev() {
        if let Some(entries) = scope.get(first) {
            for imp in entries {
                if segs.len() == 1 && ns == Ns::Value && imp.type_only {
                    continue;
                }
                let mut out: Vec<String> = imp
                    .target
                    .split("::")
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .collect();
                out.extend_from_slice(&segs[1..]);
                return (imp.root, out);
            }
        }
    }
    (PathRoot::Relative, segs.to_vec())
}

fn resolve_type_scoped(
    index: &CrateIndex,
    file: &Path,
    mod_path: &[String],
    ty: &Type,
    type_params: &HashMap<String, RType>,
    local_imports: &[HashMap<String, Vec<LocalImport>>],
    visited_aliases: &mut HashSet<String>,
) -> Result<RType, String> {
    match ty {
        Type::Reference(tr) => {
            if tr.mutability.is_some() {
                return Err("mutable reference types (`&mut T`) are not supported".into());
            }
            resolve_type_scoped(
                index,
                file,
                mod_path,
                &tr.elem,
                type_params,
                local_imports,
                visited_aliases,
            )
        }
        Type::Paren(p) => resolve_type_scoped(
            index,
            file,
            mod_path,
            &p.elem,
            type_params,
            local_imports,
            visited_aliases,
        ),
        Type::Group(g) => resolve_type_scoped(
            index,
            file,
            mod_path,
            &g.elem,
            type_params,
            local_imports,
            visited_aliases,
        ),
        Type::Never(_) => Ok(RType::Never),
        Type::Tuple(tt) => {
            if tt.elems.is_empty() {
                return Ok(RType::Unit);
            }
            let mut out = Vec::new();
            for elem in &tt.elems {
                out.push(resolve_type_scoped(
                    index,
                    file,
                    mod_path,
                    elem,
                    type_params,
                    local_imports,
                    visited_aliases,
                )?);
            }
            Ok(RType::Tuple(out))
        }
        Type::Slice(ts) => {
            let elem = resolve_type_scoped(
                index,
                file,
                mod_path,
                &ts.elem,
                type_params,
                local_imports,
                visited_aliases,
            )?;
            Ok(RType::List(Box::new(elem)))
        }
        Type::Path(tp) => {
            let raw_segs: Vec<String> =
                tp.path.segments.iter().map(|s| s.ident.to_string()).collect();
            let last = tp
                .path
                .segments
                .last()
                .ok_or_else(|| "empty type path".to_string())?;
            let ident = last.ident.to_string();

            if raw_segs.len() == 1
                && tp.path.leading_colon.is_none()
                && let Some(bound) = type_params.get(&ident)
            {
                return Ok(bound.clone());
            }
            if ident == "bool" {
                return Ok(RType::Bool);
            }
            if ident == "str" || ident == "String" {
                return Ok(RType::Str);
            }
            if let Some(spec) = IntSpec::from_name(&ident) {
                return Ok(RType::Int(spec));
            }
            if matches!(ident.as_str(), "Int" | "UInt" | "USize")
                && let PathArguments::AngleBracketed(ab) = &last.arguments
                && ab.args.len() == 2
            {
                let base_name = match ident.as_str() {
                    "Int" => "i64",
                    "UInt" => "u64",
                    "USize" => "usize",
                    _ => unreachable!(),
                };
                let mut spec = IntSpec::from_name(base_name).unwrap();
                let lo = match &ab.args[0] {
                    GenericArgument::Const(e) => eval_const_bigint(e),
                    _ => None,
                }
                .ok_or_else(|| format!("could not evaluate MIN bound on `{ident}`"))?;
                let hi = match &ab.args[1] {
                    GenericArgument::Const(e) => eval_const_bigint(e),
                    _ => None,
                }
                .ok_or_else(|| format!("could not evaluate MAX bound on `{ident}`"))?;
                spec.bounded_wrapper = true;
                spec.range_min = Some(lo);
                spec.range_max = Some(hi);
                return Ok(RType::Int(spec));
            }
            if ident == "Option"
                && let PathArguments::AngleBracketed(ab) = &last.arguments
                && ab.args.len() == 1
                && let GenericArgument::Type(inner) = &ab.args[0]
            {
                return Ok(RType::Option(Box::new(resolve_type_scoped(
                    index,
                    file,
                    mod_path,
                    inner,
                    type_params,
                    local_imports,
                    visited_aliases,
                )?)));
            }
            if ident == "Result"
                && let PathArguments::AngleBracketed(ab) = &last.arguments
                && ab.args.len() == 2
                && let (GenericArgument::Type(ok_t), GenericArgument::Type(err_t)) =
                    (&ab.args[0], &ab.args[1])
            {
                return Ok(RType::Result(
                    Box::new(resolve_type_scoped(
                        index,
                        file,
                        mod_path,
                        ok_t,
                        type_params,
                        local_imports,
                        visited_aliases,
                    )?),
                    Box::new(resolve_type_scoped(
                        index,
                        file,
                        mod_path,
                        err_t,
                        type_params,
                        local_imports,
                        visited_aliases,
                    )?),
                ));
            }
            if ident == "Vec"
                && let PathArguments::AngleBracketed(ab) = &last.arguments
                && ab.args.len() == 1
                && let GenericArgument::Type(elem_t) = &ab.args[0]
            {
                let elem = resolve_type_scoped(
                    index,
                    file,
                    mod_path,
                    elem_t,
                    type_params,
                    local_imports,
                    visited_aliases,
                )?;
                return Ok(RType::List(Box::new(elem)));
            }
            let (root, segs) = expand_scoped_segs(
                tp.path.leading_colon.is_some(),
                &raw_segs,
                Ns::Type,
                type_params,
                local_imports,
            );
            if let Some((alias_key, alias_entry)) =
                index.resolve_type_alias_entry_rooted(file, mod_path, root, &segs)
            {
                if !visited_aliases.insert(alias_key.clone()) {
                    return Err(format!("cyclic type alias `{alias_key}`"));
                }
                let empty_tp = HashMap::new();
                let res = resolve_type_scoped(
                    index,
                    &alias_entry.file,
                    &alias_entry.module_path,
                    &alias_entry.ty,
                    &empty_tp,
                    &[],
                    visited_aliases,
                );
                visited_aliases.remove(&alias_key);
                return res;
            }
            if let Some(en_key) = index.resolve_enum_rooted(file, mod_path, root, &segs)? {
                return Ok(RType::Enum(en_key));
            }
            if let Some(st_key) = index.resolve_struct_rooted(file, mod_path, root, &segs)? {
                return Ok(RType::Struct(st_key));
            }
            Err(format!("unsupported type `{}`", ty.to_token_stream()))
        }
        _ => Err(format!("unsupported type `{}`", ty.to_token_stream())),
    }
}

fn unify_generic_type(
    pat: &Type,
    concrete: &RType,
    generic_names: &HashSet<String>,
    bindings: &mut HashMap<String, RType>,
) -> Result<(), String> {
    match pat {
        Type::Reference(tr) => unify_generic_type(&tr.elem, concrete, generic_names, bindings),
        Type::Paren(p) => unify_generic_type(&p.elem, concrete, generic_names, bindings),
        Type::Group(g) => unify_generic_type(&g.elem, concrete, generic_names, bindings),
        Type::Tuple(tt) => {
            if let RType::Tuple(cs) = concrete
                && tt.elems.len() == cs.len()
            {
                for (p, c) in tt.elems.iter().zip(cs.iter()) {
                    unify_generic_type(p, c, generic_names, bindings)?;
                }
            }
            Ok(())
        }
        Type::Slice(ts) => {
            if let RType::List(ce) = concrete {
                unify_generic_type(&ts.elem, ce, generic_names, bindings)?;
            }
            Ok(())
        }
        Type::Path(tp) => {
            if tp.path.segments.len() == 1 {
                let name = tp.path.segments[0].ident.to_string();
                if generic_names.contains(&name) {
                    if let Some(existing) = bindings.get(&name) {
                        if existing != concrete {
                            return Err(format!("conflicting bindings for type parameter `{name}`"));
                        }
                    } else {
                        bindings.insert(name, concrete.clone());
                    }
                    return Ok(());
                }
            }
            if let Some(last) = tp.path.segments.last()
                && let PathArguments::AngleBracketed(ab) = &last.arguments
            {
                let ident = last.ident.to_string();
                match (ident.as_str(), concrete) {
                    ("Option", RType::Option(inner))
                        if ab.args.len() == 1 =>
                    {
                        if let GenericArgument::Type(pt) = &ab.args[0] {
                            unify_generic_type(pt, inner, generic_names, bindings)?;
                        }
                    }
                    ("Result", RType::Result(ok_t, err_t))
                        if ab.args.len() == 2 =>
                    {
                        if let (GenericArgument::Type(po), GenericArgument::Type(pe)) =
                            (&ab.args[0], &ab.args[1])
                        {
                            unify_generic_type(po, ok_t, generic_names, bindings)?;
                            unify_generic_type(pe, err_t, generic_names, bindings)?;
                        }
                    }
                    ("Vec", RType::List(elem)) if ab.args.len() == 1 => {
                        if let GenericArgument::Type(pe) = &ab.args[0] {
                            unify_generic_type(pe, elem, generic_names, bindings)?;
                        }
                    }
                    _ => {}
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn type_mentions_generic(ty: &Type, generic_names: &HashSet<String>) -> bool {
    if generic_names.is_empty() {
        return false;
    }
    match ty {
        Type::Reference(tr) => type_mentions_generic(&tr.elem, generic_names),
        Type::Paren(p) => type_mentions_generic(&p.elem, generic_names),
        Type::Group(g) => type_mentions_generic(&g.elem, generic_names),
        Type::Slice(ts) => type_mentions_generic(&ts.elem, generic_names),
        Type::Tuple(tt) => tt.elems.iter().any(|e| type_mentions_generic(e, generic_names)),
        Type::Path(tp) => {
            if tp.path.segments.len() == 1
                && generic_names.contains(&tp.path.segments[0].ident.to_string())
            {
                return true;
            }
            tp.path.segments.iter().any(|seg| {
                if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                    ab.args.iter().any(|a| match a {
                        GenericArgument::Type(t) => type_mentions_generic(t, generic_names),
                        _ => false,
                    })
                } else {
                    false
                }
            })
        }
        _ => false,
    }
}

static NEXT_BIND_ID: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);

#[derive(Clone)]
enum AssignTarget {
    Var(usize),
    Field(usize, String),
}

#[derive(Clone)]
struct Frame {
    file: PathBuf,
    mod_path: Vec<String>,
    scopes: Vec<HashMap<String, usize>>,
    local_imports: Vec<HashMap<String, Vec<LocalImport>>>,
    vars: HashMap<usize, SVal>,
    mut_ref_params: HashSet<usize>,
    type_params: HashMap<String, RType>,
    returned: Expr,
    return_val: Option<SVal>,
    expected_ret: Option<RType>,
}

impl Frame {
    fn new(
        file: PathBuf,
        mod_path: Vec<String>,
        type_params: HashMap<String, RType>,
        expected_ret: Option<RType>,
    ) -> Self {
        Self {
            file,
            mod_path,
            scopes: vec![HashMap::new()],
            local_imports: vec![HashMap::new()],
            vars: HashMap::new(),
            mut_ref_params: HashSet::new(),
            type_params,
            returned: ir::false_expr(),
            return_val: None,
            expected_ret,
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
        self.local_imports.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
        if self.local_imports.len() > 1 {
            self.local_imports.pop();
        }
    }

    fn add_local_import(&mut self, alias: String, imp: LocalImport) {
        if let Some(top) = self.local_imports.last_mut() {
            let list = top.entry(alias).or_default();
            if imp.is_glob {
                list.push(imp);
            } else {
                // Explicit named imports always precede glob imports in the same block.
                let pos = list.iter().position(|e| e.is_glob).unwrap_or(list.len());
                list.insert(pos, imp);
            }
        }
    }

    fn expand_path_segs_rooted(
        &self,
        leading_colon: bool,
        segs: &[String],
        ns: Ns,
    ) -> (PathRoot, Vec<String>) {
        expand_scoped_segs(
            leading_colon,
            segs,
            ns,
            &self.type_params,
            &self.local_imports,
        )
    }

    fn resolve_type(&self, index: &CrateIndex, ty: &Type) -> Result<RType, String> {
        let mut visited_aliases = HashSet::new();
        resolve_type_scoped(
            index,
            &self.file,
            &self.mod_path,
            ty,
            &self.type_params,
            &self.local_imports,
            &mut visited_aliases,
        )
    }

    fn bind_new(&mut self, name: String, val: SVal) -> usize {
        let id = NEXT_BIND_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, id);
        }
        self.vars.insert(id, val);
        id
    }

    fn lookup_id(&self, name: &str) -> Option<usize> {
        for scope in self.scopes.iter().rev() {
            if let Some(&id) = scope.get(name) {
                return Some(id);
            }
        }
        None
    }

    fn get(&self, name: &str) -> Option<&SVal> {
        let id = self.lookup_id(name)?;
        self.vars.get(&id)
    }

    fn outer_var_ids(&self) -> Vec<usize> {
        self.vars.keys().copied().collect()
    }
}

struct Translator<'a> {
    reached: Option<&'a mut HashSet<(PathBuf, usize)>>,
    index: &'a CrateIndex,
    binders: Vec<Binder>,
    obligations: Vec<Obligation>,
    fn_defs: Vec<FnDef>,
    fn_defs_by_key: HashMap<String, (String, RType)>,
    active_rec: HashMap<String, (String, RType)>,
    extra_binders_stack: Vec<Binder>,
    next_var: usize,
    call_depth: usize,
    rec_calls_emitted: usize,
    cur_file: PathBuf,
}

impl<'a> Translator<'a> {
    fn new(index: &'a CrateIndex, file: PathBuf) -> Self {
        Self {
            index,
            binders: Vec::new(),
            obligations: Vec::new(),
            fn_defs: Vec::new(),
            fn_defs_by_key: HashMap::new(),
            active_rec: HashMap::new(),
            extra_binders_stack: Vec::new(),
            next_var: 0,
            call_depth: 0,
            rec_calls_emitted: 0,
            reached: None,
            cur_file: file,
        }
    }

    fn unsup(&self, span: proc_macro2::Span, msg: impl Into<String>) -> Unsupported {
        let start = span.start();
        Unsupported {
            message: msg.into(),
            file: self.cur_file.display().to_string(),
            line: start.line,
            column: start.column + 1,
        }
    }

    fn fresh_var(&mut self, prefix: &str, ty: Ty) -> (String, Expr) {
        let name = format!("{prefix}{}", self.next_var);
        self.next_var += 1;
        let e = ir::variable(name.clone(), ty);
        (name, e)
    }

    fn make_input(&mut self, label: &str, ty: &RType, span: proc_macro2::Span) -> Result<SVal, Unsupported> {
        match ty {
            RType::Unit => Ok(SVal::Unit),
            RType::Never => Err(self.unsup(span, "`!` (never) parameter type is not supported")),
            RType::Bool => {
                let (name, expr) = self.fresh_var("x", Ty::Bool);
                self.binders.push(Binder {
                    name,
                    label: label.to_string(),
                    ty: Ty::Bool,
                    domain: Some(vec![Scalar::Bool(false), Scalar::Bool(true)]),
                    num: false,
                    range: None,
                });
                Ok(SVal::Bool(expr))
            }
            RType::Int(spec) => {
                let (name, expr) = self.fresh_var("x", Ty::Int);
                let (lo, hi) = spec.effective_bounds();
                let domain = if (&hi - &lo) <= BigInt::from(512) && lo <= hi {
                    let mut dom = Vec::new();
                    let mut cur = lo.clone();
                    while cur <= hi {
                        dom.push(Scalar::Int(cur.clone()));
                        cur += 1;
                    }
                    Some(dom)
                } else {
                    None
                };
                self.binders.push(Binder {
                    name,
                    label: label.to_string(),
                    ty: Ty::Int,
                    domain,
                    num: true,
                    range: Some((lo, hi)),
                });
                Ok(SVal::Int {
                    expr,
                    spec: spec.clone(),
                })
            }
            RType::Str => {
                let (name, expr) = self.fresh_var("x", Ty::Str);
                self.binders.push(Binder {
                    name,
                    label: label.to_string(),
                    ty: Ty::Str,
                    domain: None,
                    num: false,
                    range: None,
                });
                Ok(SVal::Str(expr))
            }
            RType::Enum(en_name) => {
                let en = self
                    .index
                    .enums
                    .get(en_name)
                    .ok_or_else(|| self.unsup(span, format!("unknown enum `{en_name}`")))?
                    .clone();
                let (name, expr) = self.fresh_var("x", Ty::Int);
                let dom: Vec<Scalar> = (0..en.variants.len())
                    .map(|i| Scalar::Int(BigInt::from(i)))
                    .collect();
                self.binders.push(Binder {
                    name,
                    label: label.to_string(),
                    ty: Ty::Int,
                    domain: Some(dom),
                    num: true,
                    range: Some((
                        BigInt::zero(),
                        BigInt::from(en.variants.len().saturating_sub(1)),
                    )),
                });
                let mut payloads = Vec::with_capacity(en.variants.len());
                for v in &en.variants {
                    let p = match &v.fields {
                        EnumVariantFields::Unit => EnumPayload::Unit,
                        EnumVariantFields::Tuple(tys) => {
                            let mut vals = Vec::with_capacity(tys.len());
                            for (i, t) in tys.iter().enumerate() {
                                let rty = resolve_type(self.index, &en.file, &en.module_path, t)
                                    .map_err(|m| self.unsup(span, m))?;
                                vals.push(self.make_input(
                                    &format!("{label}.{}.{i}", v.name),
                                    &rty,
                                    span,
                                )?);
                            }
                            EnumPayload::Tuple(vals)
                        }
                        EnumVariantFields::Struct(fields) => {
                            let mut map = BTreeMap::new();
                            for (fname, fty) in fields {
                                let rty =
                                    resolve_type(self.index, &en.file, &en.module_path, fty)
                                        .map_err(|m| self.unsup(span, m))?;
                                map.insert(
                                    fname.clone(),
                                    self.make_input(
                                        &format!("{label}.{}.{fname}", v.name),
                                        &rty,
                                        span,
                                    )?,
                                );
                            }
                            EnumPayload::Struct(map)
                        }
                    };
                    payloads.push(p);
                }
                Ok(SVal::Enum {
                    name: en_name.clone(),
                    tag: expr,
                    payloads,
                })
            }
            RType::Option(inner_ty) => {
                let (bname, is_some) = self.fresh_var("x", Ty::Bool);
                self.binders.push(Binder {
                    name: bname,
                    label: format!("{label}.is_some"),
                    ty: Ty::Bool,
                    domain: Some(vec![Scalar::Bool(false), Scalar::Bool(true)]),
                    num: false,
                    range: None,
                });
                let inner = self.make_input(&format!("{label}.some"), inner_ty, span)?;
                Ok(SVal::Option {
                    is_some,
                    inner: Box::new(inner),
                    inner_ty: (**inner_ty).clone(),
                })
            }
            RType::Result(ok_ty, err_ty) => {
                let (bname, is_ok) = self.fresh_var("x", Ty::Bool);
                self.binders.push(Binder {
                    name: bname,
                    label: format!("{label}.is_ok"),
                    ty: Ty::Bool,
                    domain: Some(vec![Scalar::Bool(false), Scalar::Bool(true)]),
                    num: false,
                    range: None,
                });
                let ok_val = self.make_input(&format!("{label}.ok"), ok_ty, span)?;
                let err_val = self.make_input(&format!("{label}.err"), err_ty, span)?;
                Ok(SVal::Result {
                    is_ok,
                    ok_val: Box::new(ok_val),
                    err_val: Box::new(err_val),
                    ok_ty: (**ok_ty).clone(),
                    err_ty: (**err_ty).clone(),
                })
            }
            RType::List(elem_ty) => {
                let list_ty = elem_ty
                    .scalar_ir_ty()
                    .and_then(Ty::list_of)
                    .ok_or_else(|| self.unsup(span, "unsupported `Vec` element type"))?;
                let (name, expr) = self.fresh_var("x", list_ty);
                let range = match elem_ty.as_ref() {
                    RType::Int(spec) => Some(spec.effective_bounds()),
                    _ => None,
                };
                self.binders.push(Binder {
                    name,
                    label: label.to_string(),
                    ty: list_ty,
                    domain: None,
                    num: matches!(elem_ty.as_ref(), RType::Int(_)),
                    range,
                });
                Ok(SVal::List {
                    expr,
                    elem_ty: (**elem_ty).clone(),
                })
            }
            RType::Tuple(tys) => {
                let mut vals = Vec::new();
                for (i, t) in tys.iter().enumerate() {
                    vals.push(self.make_input(&format!("{label}.{i}"), t, span)?);
                }
                Ok(SVal::Tuple(vals))
            }
            RType::Struct(st_name) => {
                let st = self
                    .index
                    .structs
                    .get(st_name)
                    .ok_or_else(|| self.unsup(span, format!("unknown struct `{st_name}`")))?
                    .clone();
                let mut fields = BTreeMap::new();
                for (fname, fty) in &st.fields {
                    let rty = resolve_type(self.index, &st.file, &st.module_path, fty)
                        .map_err(|m| self.unsup(span, m))?;
                    let val = self.make_input(&format!("{label}.{fname}"), &rty, span)?;
                    fields.insert(fname.clone(), val);
                }
                Ok(SVal::Struct {
                    name: st_name.clone(),
                    fields,
                })
            }
        }
    }

    fn push_obligation(
        &mut self,
        kind: ObligationKind,
        guard: Expr,
        claim: Expr,
        span: proc_macro2::Span,
        text: String,
        sides: Option<ObligationSides>,
    ) {
        if guard.is_false() && kind != ObligationKind::Expect {
            return;
        }
        let start = span.start();
        self.obligations.push(Obligation {
            kind,
            guard,
            claim,
            file: self.cur_file.display().to_string(),
            line: start.line,
            column: start.column + 1,
            text,
            sides,
            extra_binders: self.extra_binders_stack.clone(),
        });
    }

    fn eval_block(
        &mut self,
        block: &Block,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        frame.push_scope();
        // Hoist block-local `use` declarations before evaluating statements, matching Rust scoping.
        let mut hoisted_globs: Vec<(proc_macro2::Span, bool, String)> = Vec::new();
        for stmt in &block.stmts {
            if let Stmt::Item(syn::Item::Use(u)) = stmt {
                let mut pairs = Vec::new();
                let mut globs = Vec::new();
                loader::flatten_use_tree_with_globs(&u.tree, Vec::new(), &mut pairs, &mut globs);
                let leading_colon = u.leading_colon.is_some();
                for (alias, raw_path, type_only) in pairs {
                    let (root, target) = if leading_colon {
                        (PathRoot::LeadingColon, raw_path)
                    } else {
                        (
                            PathRoot::Relative,
                            loader::resolve_relative_use_path(&frame.mod_path, &raw_path),
                        )
                    };
                    frame.add_local_import(
                        alias,
                        LocalImport {
                            target,
                            root,
                            type_only,
                            is_glob: false,
                        },
                    );
                }
                for raw_glob in globs {
                    hoisted_globs.push((u.span(), leading_colon, raw_glob));
                }
            }
        }
        for (span, leading_colon, raw_glob) in hoisted_globs {
            let resolved = if leading_colon {
                raw_glob
            } else {
                loader::resolve_relative_use_path(&frame.mod_path, &raw_glob)
            };
            let raw_segs: Vec<String> = resolved
                .split("::")
                .filter(|s| !s.is_empty())
                .map(String::from)
                .collect();
            let (groot, segs) = frame.expand_path_segs_rooted(leading_colon, &raw_segs, Ns::Type);
            let en_key = match self
                .index
                .resolve_enum_rooted(&frame.file, &frame.mod_path, groot, &segs)
            {
                Ok(k) => k,
                Err(m) => {
                    frame.pop_scope();
                    return Err(self.unsup(span, m));
                }
            };
            if let Some(en_key) = en_key
                && let Some(en) = self.index.enums.get(&en_key)
            {
                for v in &en.variants {
                    frame.add_local_import(
                        v.name.clone(),
                        LocalImport {
                            target: format!("{en_key}::{}", v.name),
                            root: PathRoot::Canonical,
                            type_only: false,
                            is_glob: true,
                        },
                    );
                }
            } else {
                frame.pop_scope();
                return Err(self.unsup(
                    span,
                    "glob `use` inside function bodies is only supported for enum variants",
                ));
            }
        }
        let mut last = SVal::Unit;
        let mut block_diverged = false;
        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == block.stmts.len();
            let active = ir::and(guard.clone(), ir::not(frame.returned.clone()));
            if block_diverged || active.is_false() {
                if self.call_depth == 0
                    && let Stmt::Macro(sm) = stmt
                    && let Some(mname) = sm.mac.path.segments.last().map(|s| s.ident.to_string())
                    && matches!(mname.as_str(), "assert" | "assert_eq" | "assert_ne" | "reference" | "contract" | "using")
                {
                    self.push_obligation(
                        ObligationKind::Expect,
                        ir::false_expr(),
                        ir::true_expr(),
                        sm.span(),
                        sm.to_token_stream().to_string(),
                        None,
                    );
                }
                continue;
            }
            match stmt {
                Stmt::Local(local) => {
                    let Some(init) = &local.init else {
                        frame.pop_scope();
                        return Err(self.unsup(local.span(), "uninitialized `let` binding is not supported"));
                    };
                    let (pat_inner, ann_ty) = match &local.pat {
                        Pat::Type(pt) => {
                            let rty = frame
                                .resolve_type(self.index, &pt.ty)
                                .map_err(|m| self.unsup(pt.span(), m))?;
                            (pt.pat.as_ref(), Some(rty))
                        }
                        other => (other, None),
                    };
                    let rec_before = self.rec_calls_emitted;
                    let val = self.eval_expr(&init.expr, frame, &active, ann_ty.as_ref())?;
                    if !self.active_rec.is_empty() && self.rec_calls_emitted > rec_before {
                        frame.pop_scope();
                        return Err(self.unsup(
                            local.span(),
                            "binding a recursive call in `let` is not supported (place the recursive call in the return branch)",
                        ));
                    }
                    if matches!(val, SVal::Never) {
                        block_diverged = true;
                        last = SVal::Never;
                        continue;
                    }
                    if let Some(ref want_ty) = ann_ty
                        && !types_compatible(&val.rtype(), want_ty)
                    {
                        frame.pop_scope();
                        return Err(self.unsup(
                            local.span(),
                            "type mismatch between `let` annotation and initializer",
                        ));
                    }
                    if let Some((_, diverge_expr)) = &init.diverge {
                        let active_after = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                        let outer_ids = frame.outer_var_ids();
                        let mut match_frame = frame.clone();
                        let pat_cond = self.match_pattern(pat_inner, &val, &mut match_frame)?;
                        let ok_guard = ir::and(active_after.clone(), pat_cond.clone());
                        let else_guard = ir::and(active_after, ir::not(pat_cond.clone()));

                        let mut else_frame = frame.clone();
                        let else_val = if else_guard.is_false() {
                            if self.call_depth == 0 {
                                self.record_dead_expr_asserts(diverge_expr);
                            }
                            SVal::Never
                        } else {
                            self.eval_expr(diverge_expr, &mut else_frame, &else_guard, None)?
                        };
                        if !else_guard.is_false() && !matches!(else_val, SVal::Never) {
                            frame.pop_scope();
                            return Err(self.unsup(
                                diverge_expr.span(),
                                "`let ... else` branch must diverge via `return` or `panic!`",
                            ));
                        }

                        if else_guard.is_false() {
                            *frame = match_frame;
                            last = SVal::Unit;
                        } else if ok_guard.is_false() {
                            *frame = else_frame;
                            frame.returned = ir::true_expr();
                            block_diverged = true;
                            last = SVal::Never;
                        } else {
                            for id in outer_ids {
                                if let (Some(vm), Some(ve)) =
                                    (match_frame.vars.get(&id), else_frame.vars.get(&id))
                                    && !same_sval(vm, ve)
                                {
                                    let merged = merge_sval(&pat_cond, vm, ve).ok_or_else(|| {
                                        self.unsup(
                                            local.span(),
                                            "cannot merge mutated variable across `let ... else`",
                                        )
                                    })?;
                                    frame.vars.insert(id, merged);
                                }
                            }
                            // Copy pattern bindings introduced in `match_frame` into `frame`.
                            if let (Some(m_top), Some(f_top)) =
                                (match_frame.scopes.last(), frame.scopes.last_mut())
                            {
                                for (k, &id) in m_top {
                                    if f_top.get(k) != Some(&id) {
                                        f_top.insert(k.clone(), id);
                                        if let Some(v) = match_frame.vars.get(&id) {
                                            frame.vars.insert(id, v.clone());
                                        }
                                    }
                                }
                            }
                            frame.returned = ir::ite(
                                pat_cond.clone(),
                                match_frame.returned.clone(),
                                ir::true_expr(),
                            );
                            frame.return_val = match (&match_frame.return_val, &else_frame.return_val)
                            {
                                (Some(a), Some(b)) => Some(
                                    merge_sval(&pat_cond, a, b).ok_or_else(|| {
                                        self.unsup(
                                            local.span(),
                                            "cannot merge return values across `let ... else`",
                                        )
                                    })?,
                                ),
                                (Some(a), None) => Some(a.clone()),
                                (None, Some(b)) => Some(b.clone()),
                                (None, None) => None,
                            };
                            last = SVal::Unit;
                        }
                    } else {
                        self.bind_pat(pat_inner, val, frame)?;
                        last = SVal::Unit;
                    }
                }
                Stmt::Expr(expr, semi) => {
                    let want = if is_last && semi.is_none() {
                        expected
                    } else {
                        None
                    };
                    let rec_before = self.rec_calls_emitted;
                    let v = self.eval_expr(expr, frame, &active, want)?;
                    if semi.is_some()
                        && !self.active_rec.is_empty()
                        && self.rec_calls_emitted > rec_before
                    {
                        frame.pop_scope();
                        return Err(self.unsup(
                            expr.span(),
                            "discarding the result of a recursive call is not supported",
                        ));
                    }
                    if matches!(v, SVal::Never) {
                        block_diverged = true;
                        last = SVal::Never;
                    } else if is_last && semi.is_none() {
                        last = v;
                    } else {
                        last = SVal::Unit;
                    }
                }
                Stmt::Macro(sm) => {
                    let v = self.eval_macro(&sm.mac, sm.span(), frame, &active, None)?;
                    if matches!(v, SVal::Never) {
                        block_diverged = true;
                        last = SVal::Never;
                    } else {
                        last = SVal::Unit;
                    }
                }
                Stmt::Item(syn::Item::Use(_)) => {
                    // Already hoisted on block entry.
                    last = SVal::Unit;
                }
                Stmt::Item(_) => {
                    frame.pop_scope();
                    return Err(self.unsup(stmt.span(), "nested items inside function bodies are not supported"));
                }
            }
        }
        frame.pop_scope();
        Ok(last)
    }

    fn bind_pat(&self, pat: &Pat, val: SVal, frame: &mut Frame) -> Result<(), Unsupported> {
        match pat {
            Pat::Ident(pi) => {
                frame.bind_new(pi.ident.to_string(), val);
                Ok(())
            }
            Pat::Wild(_) => Ok(()),
            Pat::Tuple(pt) => {
                let SVal::Tuple(vals) = val else {
                    return Err(self.unsup(pat.span(), "tuple pattern mismatch"));
                };
                if pt.elems.len() != vals.len() {
                    return Err(self.unsup(pat.span(), "tuple pattern arity mismatch"));
                }
                for (p, v) in pt.elems.iter().zip(vals) {
                    self.bind_pat(p, v, frame)?;
                }
                Ok(())
            }
            _ => Err(self.unsup(pat.span(), "destructuring pattern is not supported")),
        }
    }

    fn eval_macro(
        &mut self,
        mac: &syn::Macro,
        span: proc_macro2::Span,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        let text = mac.to_token_stream().to_string();

        if matches!(name.as_str(), "reference" | "contract" | "using")
            && (mac.path.segments.len() != 2 || mac.path.segments[0].ident != "pudding")
        {
            return Err(self.unsup(span, "use the qualified pudding:: macro path"));
        }

        match name.as_str() {
            "vec" => {
                let elems: syn::punctuated::Punctuated<SynExpr, syn::Token![,]> = mac
                    .parse_body_with(syn::punctuated::Punctuated::parse_terminated)
                    .map_err(|_| self.unsup(span, "could not parse `vec!` arguments"))?;
                let elem_hint = match expected {
                    Some(RType::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                if elems.is_empty() {
                    let ety = elem_hint
                        .cloned()
                        .ok_or_else(|| self.unsup(span, "empty `vec![]` requires a known element type"))?;
                    if let Some(list_ty) = ety.scalar_ir_ty().and_then(Ty::list_of) {
                        return Ok(SVal::List {
                            expr: ir::list_lit(list_ty, Vec::new()),
                            elem_ty: ety,
                        });
                    }
                    return Ok(SVal::FixedList {
                        len: ir::lit_int(0),
                        elems: Vec::new(),
                        elem_ty: ety,
                    });
                }
                if elems.len() > 64 {
                    return Err(self.unsup(span, "`vec![]` supports up to 64 literal elements"));
                }
                let mut vals = Vec::with_capacity(elems.len());
                let mut inferred_elem: Option<RType> = elem_hint.cloned();
                for e in &elems {
                    let v = self.eval_expr(e, frame, guard, inferred_elem.as_ref())?;
                    if inferred_elem.is_none() {
                        inferred_elem = Some(v.rtype());
                    } else if let Some(ref want) = inferred_elem
                        && !types_compatible(&v.rtype(), want)
                    {
                        return Err(self.unsup(e.span(), "mismatched element types in `vec![]`"));
                    }
                    vals.push(v);
                }
                let ety = inferred_elem.unwrap();
                if let Some(list_ty) = ety.scalar_ir_ty().and_then(Ty::list_of) {
                    let mut items = Vec::with_capacity(vals.len());
                    for v in vals {
                        items.push(v.as_ir_expr().ok_or_else(|| {
                            self.unsup(span, "could not lower scalar element in `vec![]`")
                        })?);
                    }
                    return Ok(SVal::List {
                        expr: ir::list_lit(list_ty, items),
                        elem_ty: ety,
                    });
                }
                Ok(SVal::FixedList {
                    len: ir::lit_int(vals.len() as u64),
                    elems: vals,
                    elem_ty: ety,
                })
            }
            "assert" => {
                let args: syn::punctuated::Punctuated<SynExpr, syn::Token![,]> = mac
                    .parse_body_with(syn::punctuated::Punctuated::parse_terminated)
                    .map_err(|_| self.unsup(span, "could not parse `assert!` arguments"))?;
                let first = args
                    .first()
                    .ok_or_else(|| self.unsup(span, "empty `assert!`"))?;
                let v = self.eval_expr(first, frame, guard, Some(&RType::Bool))?;
                let claim = v.as_bool(self, first.span())?;
                self.push_obligation(ObligationKind::Expect, guard.clone(), claim, span, text, None);
                Ok(SVal::Unit)
            }
            "contract" | "using" => {
                let args: syn::punctuated::Punctuated<SynExpr, syn::Token![,]> = mac
                    .parse_body_with(syn::punctuated::Punctuated::parse_terminated)
                    .map_err(|_| self.unsup(span, "invalid contract arguments"))?;
                let [requires, call, SynExpr::Closure(post)] = args.iter().collect::<Vec<_>>()[..] else {
                    return Err(self.unsup(span, "expected a condition, a call and |result| predicate"));
                };
                let Some(Pat::Ident(result)) = post.inputs.first() else {
                    return Err(self.unsup(span, "expected a plain contract result name"));
                };
                if post.inputs.len() != 1 || result.by_ref.is_some() || result.mutability.is_some()
                    || result.subpat.is_some() || post.capture.is_some() || post.asyncness.is_some()
                    || !matches!(post.output, ReturnType::Default)
                {
                    return Err(self.unsup(span, "expected |result| predicate"));
                }
                let result = &result.ident;
                let ensures = &post.body;
                let expanded: SynExpr = if name == "contract" {
                    syn::parse_quote_spanned! {span=> {
                        if (#requires) {
                            let #result = #call;
                            assert!(#ensures);
                        }
                    }}
                } else {
                    syn::parse_quote_spanned! {span=> {
                        assert!(#requires);
                        let #result = #call;
                        assert!(#ensures);
                        #result
                    }}
                };
                self.eval_expr(&expanded, frame, guard, expected)
            }
            "assert_eq" | "assert_ne" | "reference" => {
                let args: syn::punctuated::Punctuated<SynExpr, syn::Token![,]> = mac
                    .parse_body_with(syn::punctuated::Punctuated::parse_terminated)
                    .map_err(|_| self.unsup(span, format!("could not parse `{name}!` arguments")))?;
                if args.len() < 2 {
                    return Err(self.unsup(span, format!("`{name}!` needs two arguments")));
                }
                let lhs_e = &args[0];
                let rhs_e = &args[1];
                let lhs_needs_hint = is_untyped_literal_like(lhs_e) || expr_is_untyped_int(lhs_e);
                let rhs_needs_hint = is_untyped_literal_like(rhs_e) || expr_is_untyped_int(rhs_e);
                let (lhs, rhs) = if lhs_needs_hint && !rhs_needs_hint {
                    let rhs = self.eval_expr(rhs_e, frame, guard, None)?;
                    let lguard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                    let lhs_hint = Some(rhs.rtype());
                    let lhs = self.eval_expr(lhs_e, frame, &lguard, lhs_hint.as_ref())?;
                    (lhs, rhs)
                } else {
                    let lhs = self.eval_expr(lhs_e, frame, guard, None)?;
                    let rguard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                    let rhs_hint = Some(lhs.rtype());
                    let rhs = self.eval_expr(rhs_e, frame, &rguard, rhs_hint.as_ref())?;
                    (lhs, rhs)
                };
                let eq_e = eq_sval(&lhs, &rhs, self.index)
                    .ok_or_else(|| self.unsup(span, format!("cannot compare values in `{name}!`")))?;
                let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                let negated = name == "assert_ne";
                let claim = if negated { ir::not(eq_e) } else { eq_e };
                let sides = match (&lhs, &rhs) {
                    (SVal::Int { expr: a, .. }, SVal::Int { expr: b, .. }) => {
                        Some(ObligationSides {
                            actual: a.clone(),
                            expected: b.clone(),
                            negated,
                            num: true,
                            relation: None,
                        })
                    }
                    (SVal::Bool(a), SVal::Bool(b)) | (SVal::Str(a), SVal::Str(b)) => {
                        Some(ObligationSides {
                            actual: a.clone(),
                            expected: b.clone(),
                            negated,
                            num: false,
                            relation: None,
                        })
                    }
                    _ => None,
                };
                self.push_obligation(ObligationKind::Expect, active_guard, claim, span, text, sides);
                Ok(SVal::Unit)
            }
            "panic" | "unreachable" | "todo" | "unimplemented" => {
                self.push_obligation(
                    ObligationKind::Unreachable,
                    guard.clone(),
                    ir::false_expr(),
                    span,
                    text,
                    None,
                );
                frame.returned = ir::true_expr();
                Ok(SVal::Never)
            }
            _ => Err(self.unsup(span, format!("macro `{name}!` is not supported"))),
        }
    }

    fn eval_expr(
        &mut self,
        expr: &SynExpr,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        match expr {
            SynExpr::Paren(ExprParen { expr, .. }) => self.eval_expr(expr, frame, guard, expected),
            SynExpr::Group(g) => self.eval_expr(&g.expr, frame, guard, expected),
            SynExpr::Lit(ExprLit { lit, .. }) => self.eval_lit(lit, expr.span(), expected),
            SynExpr::Path(ExprPath { path, .. }) => self.eval_path(path, expr.span(), frame, expected),
            SynExpr::Reference(ExprReference { mutability, expr, .. }) => {
                if mutability.is_some() {
                    return Err(self.unsup(expr.span(), "mutable references (`&mut`) are not supported"));
                }
                self.eval_expr(expr, frame, guard, expected)
            }
            SynExpr::Unary(u) => self.eval_unary(u, frame, guard, expected),
            SynExpr::Binary(b) => self.eval_binary(b, frame, guard, expected),
            SynExpr::Assign(a) => self.eval_assign(&a.left, &a.right, a.span(), frame, guard),
            SynExpr::Block(ExprBlock { block, .. }) => self.eval_block(block, frame, guard, expected),
            SynExpr::If(eif) => self.eval_if(eif, frame, guard, expected),
            SynExpr::Match(em) => self.eval_match(em, frame, guard, expected),
            SynExpr::Return(er) => self.eval_return(er, frame, guard),
            SynExpr::Tuple(et) => self.eval_tuple(et, frame, guard, expected),
            SynExpr::Struct(es) => self.eval_struct(es, frame, guard),
            SynExpr::Field(ef) => self.eval_field(ef, frame, guard),
            SynExpr::Call(ec) => self.eval_call(ec, frame, guard, expected),
            SynExpr::MethodCall(emc) => self.eval_method_call(emc, frame, guard, expected),
            SynExpr::Cast(ec) => self.eval_cast(ec, frame, guard),
            SynExpr::ForLoop(fl) => self.eval_for_loop(fl, frame, guard),
            SynExpr::Try(et) => self.eval_try(et, frame, guard),
            SynExpr::Index(ei) => self.eval_index(ei, frame, guard),
            SynExpr::Array(ExprArray { elems, .. }) => {
                let elem_hint = match expected {
                    Some(RType::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                if elems.is_empty() {
                    let ety = elem_hint
                        .cloned()
                        .ok_or_else(|| self.unsup(expr.span(), "empty array literal requires a known element type"))?;
                    if let Some(list_ty) = ety.scalar_ir_ty().and_then(Ty::list_of) {
                        return Ok(SVal::List {
                            expr: ir::list_lit(list_ty, Vec::new()),
                            elem_ty: ety,
                        });
                    }
                    return Ok(SVal::FixedList {
                        len: ir::lit_int(0),
                        elems: Vec::new(),
                        elem_ty: ety,
                    });
                }
                if elems.len() > 64 {
                    return Err(self.unsup(expr.span(), "array literals support up to 64 elements"));
                }
                let mut vals = Vec::with_capacity(elems.len());
                let mut inferred_elem: Option<RType> = elem_hint.cloned();
                for e in elems {
                    let v = self.eval_expr(e, frame, guard, inferred_elem.as_ref())?;
                    if inferred_elem.is_none() {
                        inferred_elem = Some(v.rtype());
                    } else if let Some(ref want) = inferred_elem
                        && !types_compatible(&v.rtype(), want)
                    {
                        return Err(self.unsup(e.span(), "mismatched element types in array literal"));
                    }
                    vals.push(v);
                }
                let ety = inferred_elem.unwrap();
                if let Some(list_ty) = ety.scalar_ir_ty().and_then(Ty::list_of) {
                    let mut items = Vec::with_capacity(vals.len());
                    for v in vals {
                        items.push(v.as_ir_expr().ok_or_else(|| {
                            self.unsup(expr.span(), "could not lower scalar element in array")
                        })?);
                    }
                    return Ok(SVal::List {
                        expr: ir::list_lit(list_ty, items),
                        elem_ty: ety,
                    });
                }
                Ok(SVal::FixedList {
                    len: ir::lit_int(vals.len() as u64),
                    elems: vals,
                    elem_ty: ety,
                })
            }
            SynExpr::Macro(ExprMacro { mac, .. }) => {
                self.eval_macro(mac, expr.span(), frame, guard, expected)
            }
            SynExpr::Unsafe(_) => Err(self.unsup(expr.span(), "`unsafe` blocks are not supported")),
            SynExpr::While(_) | SynExpr::Loop(_) => {
                Err(self.unsup(expr.span(), "unbounded loops (`while`/`loop`) are not supported"))
            }
            SynExpr::Closure(_) => Err(self.unsup(expr.span(), "closures are not supported")),
            SynExpr::Async(_) | SynExpr::Await(_) => {
                Err(self.unsup(expr.span(), "async code is not supported"))
            }
            _ => Err(self.unsup(
                expr.span(),
                format!("expression `{}` is not supported", expr.to_token_stream()),
            )),
        }
    }

    fn eval_lit(
        &self,
        lit: &Lit,
        span: proc_macro2::Span,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        match lit {
            Lit::Bool(b) => Ok(SVal::Bool(ir::lit_bool(b.value))),
            Lit::Str(s) => Ok(SVal::Str(ir::lit_str(s.value()))),
            Lit::Int(li) => {
                let suffix = li.suffix();
                let spec = if !suffix.is_empty() {
                    IntSpec::from_name(suffix)
                        .ok_or_else(|| self.unsup(span, format!("unsupported integer suffix `{suffix}`")))?
                } else if let Some(RType::Int(s)) = expected {
                    s.unwrapped()
                } else {
                    IntSpec::from_name("i64").unwrap()
                };
                let val = li
                    .base10_digits()
                    .parse::<BigInt>()
                    .map_err(|_| self.unsup(span, "could not parse integer literal"))?;
                if val < spec.min || val > spec.max {
                    return Err(self.unsup(
                        span,
                        format!("integer literal `{val}` out of range for `{}`", spec.name),
                    ));
                }
                Ok(SVal::Int {
                    expr: ir::lit_int(val),
                    spec,
                })
            }
            Lit::Float(_) => Err(self.unsup(span, "floating-point literals are not supported")),
            _ => Err(self.unsup(span, "unsupported literal")),
        }
    }

    fn eval_path(
        &mut self,
        path: &syn::Path,
        span: proc_macro2::Span,
        frame: &mut Frame,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let raw_segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        if raw_segs.len() == 1 {
            let name = &raw_segs[0];
            if let Some(v) = frame.get(name) {
                return Ok(v.clone());
            }
            if name == "None" {
                let inner_ty = match expected {
                    Some(RType::Option(inner)) => (**inner).clone(),
                    _ => {
                        return Err(self.unsup(
                            span,
                            "`None` requires a known `Option<T>` type context",
                        ));
                    }
                };
                let def = default_sval(&inner_ty, self.index)
                    .ok_or_else(|| self.unsup(span, "could not construct default for `None`"))?;
                return Ok(SVal::Option {
                    is_some: ir::false_expr(),
                    inner: Box::new(def),
                    inner_ty,
                });
            }
        }
        let (root, segs) =
            frame.expand_path_segs_rooted(path.leading_colon.is_some(), &raw_segs, Ns::Value);
        // Unit enum variant `EnumName::Variant`
        if segs.len() >= 2 {
            let en_name = &segs[segs.len() - 2];
            let var_name = &segs[segs.len() - 1];
            if en_name == "Option" && var_name == "None" {
                let inner_ty = match expected {
                    Some(RType::Option(inner)) => (**inner).clone(),
                    _ => {
                        return Err(self.unsup(
                            span,
                            "`Option::None` requires a known `Option<T>` type context",
                        ));
                    }
                };
                let def = default_sval(&inner_ty, self.index)
                    .ok_or_else(|| self.unsup(span, "could not construct default for `None`"))?;
                return Ok(SVal::Option {
                    is_some: ir::false_expr(),
                    inner: Box::new(def),
                    inner_ty,
                });
            }
            let en_segs = &segs[..segs.len() - 1];
            let en_key = self
                .index
                .resolve_enum_rooted(&frame.file, &frame.mod_path, root, en_segs)
                .map_err(|m| self.unsup(span, m))?;
            if let Some(en_key) = en_key
                && let Some(en) = self.index.enums.get(&en_key)
                && let Some(tag_idx) = en.variants.iter().position(|v| {
                    v.name == *var_name && matches!(v.fields, EnumVariantFields::Unit)
                })
            {
                let payloads = default_enum_payloads(en, self.index, 0).ok_or_else(|| {
                    self.unsup(span, format!("could not construct payloads for enum `{en_key}`"))
                })?;
                return Ok(SVal::Enum {
                    name: en_key,
                    tag: ir::lit_int(tag_idx as u64),
                    payloads,
                });
            }
            // Associated integer constants like `i64::MAX`, `u64::MIN`
            if let Some(spec) = IntSpec::from_name(en_name) {
                if var_name == "MIN" {
                    return Ok(SVal::Int {
                        expr: ir::lit_int(spec.min.clone()),
                        spec,
                    });
                }
                if var_name == "MAX" {
                    return Ok(SVal::Int {
                        expr: ir::lit_int(spec.max.clone()),
                        spec,
                    });
                }
            }
        }
        // In-scope unit enum variant (including renamed `use crate::E::A as Pick;` or `pub use E::*;`)
        if let Some((en_key, var_name)) =
            self.index
                .resolve_enum_variant_in_scope_rooted(&frame.file, &frame.mod_path, root, &segs)
            && let Some(en) = self.index.enums.get(&en_key)
            && let Some(tag_idx) = en.variants.iter().position(|v| {
                v.name == var_name && matches!(v.fields, EnumVariantFields::Unit)
            })
        {
            let payloads = default_enum_payloads(en, self.index, 0).ok_or_else(|| {
                self.unsup(span, format!("could not construct payloads for enum `{en_key}`"))
            })?;
            return Ok(SVal::Enum {
                name: en_key,
                tag: ir::lit_int(tag_idx as u64),
                payloads,
            });
        }
        // Crate/module constant
        if let Some(c) = self
            .index
            .resolve_const_rooted(&frame.file, &frame.mod_path, root, &segs)
            .cloned()
        {
            let rty = resolve_type(self.index, &c.file, &c.module_path, &c.ty)
                .map_err(|m| self.unsup(span, m))?;
            let mut sub_frame = Frame::new(c.file, c.module_path, HashMap::new(), Some(rty.clone()));
            return self.eval_expr(&c.expr, &mut sub_frame, &ir::true_expr(), Some(&rty));
        }

        Err(self.unsup(span, format!("unresolved path `{}`", segs.join("::"))))
    }

    fn eval_unary(
        &mut self,
        u: &ExprUnary,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        match u.op {
            UnOp::Not(_) => {
                let v = self.eval_expr(&u.expr, frame, guard, expected)?;
                match v {
                    SVal::Bool(b) => Ok(SVal::Bool(ir::not(b))),
                    SVal::Int { expr, spec } => {
                        let res = if spec.signed {
                            ir::sub(ir::neg(expr), ir::lit_int(1))
                        } else {
                            ir::sub(ir::lit_int(spec.max.clone()), expr)
                        };
                        Ok(SVal::Int {
                            expr: res,
                            spec: spec.unwrapped(),
                        })
                    }
                    _ => Err(self.unsup(u.span(), "`!` is only supported on `bool` and integer expressions")),
                }
            }
            UnOp::Neg(_) => {
                // Handle negative integer literal cleanly (e.g. `-5` or `-128i8`)
                if let SynExpr::Lit(ExprLit {
                    lit: Lit::Int(li), ..
                }) = u.expr.as_ref()
                {
                    let suffix = li.suffix();
                    let spec = if !suffix.is_empty() {
                        IntSpec::from_name(suffix)
                            .ok_or_else(|| self.unsup(u.span(), "unsupported integer suffix"))?
                    } else if let Some(RType::Int(s)) = expected {
                        s.unwrapped()
                    } else {
                        IntSpec::from_name("i64").unwrap()
                    };
                    if !spec.signed {
                        return Err(self.unsup(u.span(), "cannot negate unsigned integer"));
                    }
                    let val = -li
                        .base10_digits()
                        .parse::<BigInt>()
                        .map_err(|_| self.unsup(u.span(), "could not parse integer literal"))?;
                    if val < spec.min || val > spec.max {
                        return Err(self.unsup(u.span(), "negative integer literal out of range"));
                    }
                    return Ok(SVal::Int {
                        expr: ir::lit_int(val),
                        spec,
                    });
                }
                let v = self.eval_expr(&u.expr, frame, guard, expected)?;
                let (e, spec) = v.as_int(self, u.span())?;
                if !spec.signed {
                    return Err(self.unsup(u.span(), "cannot negate unsigned integer"));
                }
                let res = ir::neg(e);
                let in_bounds = ir::in_int_range(res.clone(), spec.min.clone(), spec.max.clone());
                self.push_obligation(
                    ObligationKind::Overflow,
                    guard.clone(),
                    in_bounds,
                    u.span(),
                    u.to_token_stream().to_string(),
                    None,
                );
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            UnOp::Deref(_) => {
                let v = self.eval_expr(&u.expr, frame, guard, expected)?;
                match v {
                    SVal::Int { expr, spec } => Ok(SVal::Int {
                        expr,
                        spec: spec.unwrapped(),
                    }),
                    other => Ok(other),
                }
            }
            _ => Err(self.unsup(u.span(), "unsupported unary operator")),
        }
    }

    fn eval_binary(
        &mut self,
        b: &ExprBinary,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        // Short-circuit boolean operators (soundly merging RHS mutations/returns under short-circuit condition)
        if matches!(b.op, BinOp::And(_) | BinOp::Or(_)) {
            let is_and = matches!(b.op, BinOp::And(_));
            let lv = self.eval_expr(&b.left, frame, guard, Some(&RType::Bool))?;
            let le = lv.as_bool(self, b.left.span())?;
            let run_rhs = if is_and { le.clone() } else { ir::not(le.clone()) };
            let r_guard = ir::and(
                ir::and(guard.clone(), ir::not(frame.returned.clone())),
                run_rhs.clone(),
            );
            if r_guard.is_false() {
                return Ok(SVal::Bool(if is_and {
                    ir::false_expr()
                } else {
                    ir::true_expr()
                }));
            }
            let mut rhs_frame = frame.clone();
            let rv = self.eval_expr(&b.right, &mut rhs_frame, &r_guard, Some(&RType::Bool))?;
            let re = rv.as_bool(self, b.right.span())?;
            for id in frame.outer_var_ids() {
                if let (Some(old_v), Some(new_v)) = (frame.vars.get(&id), rhs_frame.vars.get(&id))
                    && !same_sval(old_v, new_v)
                {
                    let merged = merge_sval(&run_rhs, new_v, old_v)
                        .ok_or_else(|| self.unsup(b.span(), "cannot merge short-circuit state"))?;
                    frame.vars.insert(id, merged);
                }
            }
            frame.returned = ir::ite(run_rhs.clone(), rhs_frame.returned.clone(), frame.returned.clone());
            frame.return_val = match (&rhs_frame.return_val, &frame.return_val) {
                (Some(a), Some(b_v)) => Some(
                    merge_sval(&run_rhs, a, b_v)
                        .ok_or_else(|| self.unsup(b.span(), "cannot merge short-circuit returns"))?,
                ),
                (Some(a), None) => Some(a.clone()),
                (None, Some(b_v)) => Some(b_v.clone()),
                (None, None) => None,
            };
            return Ok(SVal::Bool(if is_and {
                ir::and(le, re)
            } else {
                ir::or(le, re)
            }));
        }
        // Compound assignments: `+=`, `-=`, `*=`, `&=`, `|=`, `^=`, `<<=`, `>>=`
        if matches!(
            b.op,
            BinOp::AddAssign(_)
                | BinOp::SubAssign(_)
                | BinOp::MulAssign(_)
                | BinOp::BitAndAssign(_)
                | BinOp::BitOrAssign(_)
                | BinOp::BitXorAssign(_)
                | BinOp::ShlAssign(_)
                | BinOp::ShrAssign(_)
        ) {
            let target = self
                .parse_place_target(&b.left, frame, false)
                .ok_or_else(|| {
                    self.unsup(
                        b.span(),
                        "compound assignment is only supported on local variables, `*mut_ref`, or struct fields",
                    )
                })?;
            let cur_hint = self.read_assign_target(&target, frame, b.left.span())?;
            let is_shift = matches!(b.op, BinOp::ShlAssign(_) | BinOp::ShrAssign(_));
            let is_bitwise_logic = matches!(
                b.op,
                BinOp::BitAndAssign(_) | BinOp::BitOrAssign(_) | BinOp::BitXorAssign(_)
            );
            let rhs_hint = if is_shift {
                None
            } else {
                Some(match cur_hint.rtype() {
                    RType::Int(s) => RType::Int(s.unwrapped()),
                    other => other,
                })
            };
            let rv = self.eval_expr(&b.right, frame, guard, rhs_hint.as_ref())?;
            // Re-read the target place AFTER evaluating the RHS (Rust evaluates RHS before reading place).
            let cur = self.read_assign_target(&target, frame, b.left.span())?;
            let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
            if is_bitwise_logic
                && let (SVal::Bool(lb), SVal::Bool(rb)) = (&cur, &rv)
            {
                let res = match b.op {
                    BinOp::BitAndAssign(_) => ir::and(lb.clone(), rb.clone()),
                    BinOp::BitOrAssign(_) => ir::or(lb.clone(), rb.clone()),
                    BinOp::BitXorAssign(_) => ir::not(ir::eq(lb.clone(), rb.clone())),
                    _ => unreachable!(),
                };
                self.write_assign_target(&target, SVal::Bool(res), frame, b.span())?;
                return Ok(SVal::Unit);
            }
            let (le, spec) = cur.as_int(self, b.left.span())?;
            let (re, rspec) = rv.as_int(self, b.right.span())?;
            if !is_shift && spec.name != rspec.name {
                return Err(self.unsup(
                    b.span(),
                    format!(
                        "mismatched integer types `{}` and `{}` in compound assignment",
                        spec.name, rspec.name
                    ),
                ));
            }
            let res = match b.op {
                BinOp::AddAssign(_) => {
                    let r = ir::add(le, re);
                    let in_bounds = ir::in_int_range(r.clone(), spec.min.clone(), spec.max.clone());
                    self.push_obligation(
                        ObligationKind::Overflow,
                        active_guard,
                        in_bounds,
                        b.span(),
                        b.to_token_stream().to_string(),
                        None,
                    );
                    r
                }
                BinOp::SubAssign(_) => {
                    let r = ir::sub(le, re);
                    let in_bounds = ir::in_int_range(r.clone(), spec.min.clone(), spec.max.clone());
                    self.push_obligation(
                        ObligationKind::Overflow,
                        active_guard,
                        in_bounds,
                        b.span(),
                        b.to_token_stream().to_string(),
                        None,
                    );
                    r
                }
                BinOp::MulAssign(_) => {
                    let r = ir::mul(le, re);
                    let in_bounds = ir::in_int_range(r.clone(), spec.min.clone(), spec.max.clone());
                    self.push_obligation(
                        ObligationKind::Overflow,
                        active_guard,
                        in_bounds,
                        b.span(),
                        b.to_token_stream().to_string(),
                        None,
                    );
                    r
                }
                BinOp::BitAndAssign(_) => ir::bit_and(spec.bits, spec.signed, le, re),
                BinOp::BitOrAssign(_) => ir::bit_or(spec.bits, spec.signed, le, re),
                BinOp::BitXorAssign(_) => ir::bit_xor(spec.bits, spec.signed, le, re),
                BinOp::ShlAssign(_) | BinOp::ShrAssign(_) => {
                    let valid_shift = ir::in_int_range(
                        re.clone(),
                        BigInt::zero(),
                        BigInt::from(spec.bits.saturating_sub(1)),
                    );
                    self.push_obligation(
                        ObligationKind::Overflow,
                        active_guard,
                        valid_shift,
                        b.span(),
                        b.to_token_stream().to_string(),
                        None,
                    );
                    if matches!(b.op, BinOp::ShlAssign(_)) {
                        ir::bit_shl(spec.bits, spec.signed, le, re)
                    } else {
                        ir::bit_shr(spec.bits, spec.signed, le, re)
                    }
                }
                _ => unreachable!(),
            };
            self.write_assign_target(
                &target,
                SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                },
                frame,
                b.span(),
            )?;
            return Ok(SVal::Unit);
        }

        // Shift operators (`<<`, `>>`) allow any integer type on RHS independently of LHS.
        // Without an outer integer type hint, an unsuffixed LHS integer literal defaults to `i32` in Rust.
        let is_shift = matches!(b.op, BinOp::Shl(_) | BinOp::Shr(_));
        let is_cmp = matches!(
            b.op,
            BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_)
        );
        let op_expected = if is_cmp { None } else { expected };
        let (lv, rv) = if is_shift {
            let lhint = match op_expected {
                Some(RType::Int(_)) => op_expected.cloned(),
                _ => Some(RType::Int(IntSpec::from_name("i32").unwrap())),
            };
            let lv = self.eval_expr(&b.left, frame, guard, lhint.as_ref())?;
            let rguard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
            let rv = self.eval_expr(&b.right, frame, &rguard, None)?;
            (lv, rv)
        } else {
            // Infer integer type from either side when one side is an unsuffixed literal/expression
            let left_untyped =
                is_untyped_literal_like(&b.left) || expr_is_untyped_int(&b.left);
            let right_untyped =
                is_untyped_literal_like(&b.right) || expr_is_untyped_int(&b.right);
            if op_expected.is_none() && left_untyped && !right_untyped {
                let rv = self.eval_expr(&b.right, frame, guard, None)?;
                let lguard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                let lhint = Some(rv.rtype());
                let lv = self.eval_expr(&b.left, frame, &lguard, lhint.as_ref())?;
                (lv, rv)
            } else {
                let lv = self.eval_expr(&b.left, frame, guard, op_expected)?;
                let rguard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                let rhint = Some(lv.rtype());
                let rv = self.eval_expr(&b.right, frame, &rguard, rhint.as_ref())?;
                (lv, rv)
            }
        };
        let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));

        let text = b.to_token_stream().to_string();

        if matches!(b.op, BinOp::Add(_))
            && let (SVal::Str(la), SVal::Str(rb)) = (&lv, &rv)
        {
            return Ok(SVal::Str(ir::concat(la.clone(), rb.clone())));
        }

        match b.op {
            BinOp::Eq(_) => {
                let eq = eq_sval(&lv, &rv, self.index)
                    .ok_or_else(|| self.unsup(b.span(), "unsupported `==` comparison"))?;
                Ok(SVal::Bool(eq))
            }
            BinOp::Ne(_) => {
                let eq = eq_sval(&lv, &rv, self.index)
                    .ok_or_else(|| self.unsup(b.span(), "unsupported `!=` comparison"))?;
                Ok(SVal::Bool(ir::not(eq)))
            }
            BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) => {
                let (le, ls) = lv.as_int(self, b.left.span())?;
                let (re, rs) = rv.as_int(self, b.right.span())?;
                if ls.name != rs.name {
                    return Err(self.unsup(
                        b.span(),
                        format!(
                            "cannot compare `{}` with `{}`",
                            ls.name, rs.name
                        ),
                    ));
                }
                let res = match b.op {
                    BinOp::Lt(_) => ir::lt(le, re),
                    BinOp::Le(_) => ir::le(le, re),
                    BinOp::Gt(_) => ir::lt(re, le),
                    BinOp::Ge(_) => ir::le(re, le),
                    _ => unreachable!(),
                };
                Ok(SVal::Bool(res))
            }
            BinOp::Add(_) | BinOp::Sub(_) | BinOp::Mul(_) => {
                let (le, lspec) = lv.as_int(self, b.left.span())?;
                let (re, rspec) = rv.as_int(self, b.right.span())?;
                if lspec.name != rspec.name {
                    return Err(self.unsup(
                        b.span(),
                        format!("mismatched integer types `{}` and `{}`", lspec.name, rspec.name),
                    ));
                }
                let res = match b.op {
                    BinOp::Add(_) => ir::add(le, re),
                    BinOp::Sub(_) => ir::sub(le, re),
                    BinOp::Mul(_) => ir::mul(le, re),
                    _ => unreachable!(),
                };
                let in_bounds = ir::in_int_range(res.clone(), lspec.min.clone(), lspec.max.clone());
                self.push_obligation(
                    ObligationKind::Overflow,
                    active_guard,
                    in_bounds,
                    b.span(),
                    text,
                    None,
                );
                Ok(SVal::Int {
                    expr: res,
                    spec: lspec.unwrapped(),
                })
            }
            BinOp::Div(_) | BinOp::Rem(_) => {
                let (le, lspec) = lv.as_int(self, b.left.span())?;
                let (re, rspec) = rv.as_int(self, b.right.span())?;
                if lspec.name != rspec.name {
                    return Err(self.unsup(
                        b.span(),
                        format!("mismatched integer types `{}` and `{}`", lspec.name, rspec.name),
                    ));
                }
                // Division/remainder by zero panics in Rust
                self.push_obligation(
                    ObligationKind::Nothrow,
                    active_guard.clone(),
                    ir::not(ir::eq(re.clone(), ir::lit_int(0))),
                    b.span(),
                    text.clone(),
                    None,
                );
                // Signed MIN / -1 and MIN % -1 panic in Rust!
                if lspec.signed {
                    let min_div_neg1 = ir::and(
                        ir::eq(le.clone(), ir::lit_int(lspec.min.clone())),
                        ir::eq(re.clone(), ir::lit_int(-1)),
                    );
                    self.push_obligation(
                        ObligationKind::Overflow,
                        active_guard,
                        ir::not(min_div_neg1),
                        b.span(),
                        text,
                        None,
                    );
                }
                let res = if matches!(b.op, BinOp::Div(_)) {
                    ir::div(le, re)
                } else {
                    ir::mod_op(le, re)
                };
                Ok(SVal::Int {
                    expr: res,
                    spec: lspec.unwrapped(),
                })
            }
            BinOp::BitAnd(_) | BinOp::BitOr(_) | BinOp::BitXor(_) => {
                if let (SVal::Bool(lb), SVal::Bool(rb)) = (&lv, &rv) {
                    let res = match b.op {
                        BinOp::BitAnd(_) => ir::and(lb.clone(), rb.clone()),
                        BinOp::BitOr(_) => ir::or(lb.clone(), rb.clone()),
                        BinOp::BitXor(_) => ir::not(ir::eq(lb.clone(), rb.clone())),
                        _ => unreachable!(),
                    };
                    return Ok(SVal::Bool(res));
                }
                let (le, lspec) = lv.as_int(self, b.left.span())?;
                let (re, rspec) = rv.as_int(self, b.right.span())?;
                if lspec.name != rspec.name {
                    return Err(self.unsup(
                        b.span(),
                        format!(
                            "mismatched integer types `{}` and `{}`",
                            lspec.name, rspec.name
                        ),
                    ));
                }
                let res = match b.op {
                    BinOp::BitAnd(_) => ir::bit_and(lspec.bits, lspec.signed, le, re),
                    BinOp::BitOr(_) => ir::bit_or(lspec.bits, lspec.signed, le, re),
                    BinOp::BitXor(_) => ir::bit_xor(lspec.bits, lspec.signed, le, re),
                    _ => unreachable!(),
                };
                Ok(SVal::Int {
                    expr: res,
                    spec: lspec.unwrapped(),
                })
            }
            BinOp::Shl(_) | BinOp::Shr(_) => {
                let (le, lspec) = lv.as_int(self, b.left.span())?;
                let (re, _) = rv.as_int(self, b.right.span())?;
                // Rust shift overflow check: 0 <= shift_count < bit_width
                let valid_shift = ir::in_int_range(
                    re.clone(),
                    BigInt::zero(),
                    BigInt::from(lspec.bits.saturating_sub(1)),
                );
                self.push_obligation(
                    ObligationKind::Overflow,
                    active_guard,
                    valid_shift,
                    b.span(),
                    text,
                    None,
                );
                let res = if matches!(b.op, BinOp::Shl(_)) {
                    ir::bit_shl(lspec.bits, lspec.signed, le, re)
                } else {
                    ir::bit_shr(lspec.bits, lspec.signed, le, re)
                };
                Ok(SVal::Int {
                    expr: res,
                    spec: lspec.unwrapped(),
                })
            }
            _ => Err(self.unsup(
                b.span(),
                format!("binary operator `{}` is not supported", b.op.to_token_stream()),
            )),
        }
    }

    fn update_var(
        &self,
        frame: &mut Frame,
        id: usize,
        new_val: SVal,
        span: proc_macro2::Span,
    ) -> Result<(), Unsupported> {
        if frame.returned.is_false() {
            frame.vars.insert(id, new_val);
            return Ok(());
        }
        if frame.returned.is_true() {
            return Ok(());
        }
        if let Some(old_val) = frame.vars.get(&id) {
            let merged = merge_sval(&frame.returned, old_val, &new_val)
                .ok_or_else(|| self.unsup(span, "cannot merge conditional variable update"))?;
            frame.vars.insert(id, merged);
        } else {
            frame.vars.insert(id, new_val);
        }
        Ok(())
    }

    fn parse_place_target(
        &self,
        expr: &SynExpr,
        frame: &Frame,
        allow_bare_mut_ref: bool,
    ) -> Option<AssignTarget> {
        match expr {
            SynExpr::Paren(p) => self.parse_place_target(&p.expr, frame, allow_bare_mut_ref),
            SynExpr::Group(g) => self.parse_place_target(&g.expr, frame, allow_bare_mut_ref),
            SynExpr::Path(ep) if ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                let id = frame.lookup_id(&name)?;
                if !allow_bare_mut_ref && frame.mut_ref_params.contains(&id) {
                    return None;
                }
                Some(AssignTarget::Var(id))
            }
            SynExpr::Unary(ExprUnary {
                op: UnOp::Deref(_),
                expr: inner,
                ..
            }) => {
                if let Some(AssignTarget::Var(id)) = self.parse_place_target(inner, frame, true)
                    && frame.mut_ref_params.contains(&id)
                {
                    return Some(AssignTarget::Var(id));
                }
                None
            }
            SynExpr::Field(ef) => {
                let Member::Named(field_ident) = &ef.member else {
                    return None;
                };
                if let Some(AssignTarget::Var(id)) = self.parse_place_target(&ef.base, frame, true) {
                    return Some(AssignTarget::Field(id, field_ident.to_string()));
                }
                None
            }
            _ => None,
        }
    }

    fn read_assign_target(
        &self,
        target: &AssignTarget,
        frame: &Frame,
        span: proc_macro2::Span,
    ) -> Result<SVal, Unsupported> {
        match target {
            AssignTarget::Var(id) => frame
                .vars
                .get(id)
                .cloned()
                .ok_or_else(|| self.unsup(span, "unknown variable")),
            AssignTarget::Field(id, fname) => match frame.vars.get(id) {
                Some(SVal::Struct { fields, .. }) => fields
                    .get(fname)
                    .cloned()
                    .ok_or_else(|| self.unsup(span, format!("unknown field `{fname}`"))),
                _ => Err(self.unsup(span, "field assignment target is not a struct")),
            },
        }
    }

    fn write_assign_target(
        &self,
        target: &AssignTarget,
        new_val: SVal,
        frame: &mut Frame,
        span: proc_macro2::Span,
    ) -> Result<(), Unsupported> {
        match target {
            AssignTarget::Var(id) => self.update_var(frame, *id, new_val, span),
            AssignTarget::Field(id, fname) => {
                let Some(SVal::Struct { name, mut fields }) = frame.vars.get(id).cloned() else {
                    return Err(self.unsup(span, "field assignment target is not a struct"));
                };
                fields.insert(fname.clone(), new_val);
                self.update_var(frame, *id, SVal::Struct { name, fields }, span)
            }
        }
    }

    fn eval_assign(
        &mut self,
        left: &SynExpr,
        right: &SynExpr,
        span: proc_macro2::Span,
        frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let target = self
            .parse_place_target(left, frame, false)
            .ok_or_else(|| self.unsup(span, "unsupported assignment target"))?;
        let hint = self.read_assign_target(&target, frame, span).ok().map(|v| v.rtype());
        let val = self.eval_expr(right, frame, guard, hint.as_ref())?;
        if let Some(ref want_ty) = hint
            && !types_compatible(&val.rtype(), want_ty)
        {
            return Err(self.unsup(span, "type mismatch in assignment"));
        }
        self.write_assign_target(&target, val, frame, span)?;
        Ok(SVal::Unit)
    }

    fn eval_if(
        &mut self,
        eif: &ExprIf,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let mut then_frame;
        let cond = if let SynExpr::Let(ExprLet { pat, expr, .. }) = eif.cond.as_ref() {
            let scrut = self.eval_expr(expr, frame, guard, None)?;
            then_frame = frame.clone();
            then_frame.push_scope();
            self.match_pattern(pat, &scrut, &mut then_frame)?
        } else {
            let cond_v = self.eval_expr(&eif.cond, frame, guard, Some(&RType::Bool))?;
            then_frame = frame.clone();
            then_frame.push_scope();
            cond_v.as_bool(self, eif.cond.span())?
        };

        let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
        let then_guard = ir::and(active_guard.clone(), cond.clone());
        let else_guard = ir::and(active_guard, ir::not(cond.clone()));

        let then_val = if then_guard.is_false() {
            if self.call_depth == 0 {
                self.record_dead_block_asserts(&eif.then_branch);
            }
            SVal::Unit
        } else {
            self.eval_block(&eif.then_branch, &mut then_frame, &then_guard, expected)?
        };
        then_frame.pop_scope();

        let mut else_frame = frame.clone();
        else_frame.push_scope();
        let else_val = if else_guard.is_false() {
            if self.call_depth == 0
                && let Some((_, else_expr)) = &eif.else_branch
            {
                self.record_dead_expr_asserts(else_expr);
            }
            SVal::Unit
        } else if let Some((_, else_expr)) = &eif.else_branch {
            self.eval_expr(else_expr, &mut else_frame, &else_guard, expected)?
        } else {
            SVal::Unit
        };
        else_frame.pop_scope();

        if then_guard.is_false() {
            *frame = else_frame;
            return Ok(else_val);
        }
        if else_guard.is_false() {
            *frame = then_frame;
            return Ok(then_val);
        }

        for id in frame.outer_var_ids() {
            if let (Some(vt), Some(ve)) = (then_frame.vars.get(&id), else_frame.vars.get(&id)) {
                let merged = merge_sval(&cond, vt, ve).ok_or_else(|| {
                    self.unsup(eif.span(), "cannot merge mutated variable across `if`")
                })?;
                frame.vars.insert(id, merged);
            }
        }

        if matches!(then_val, SVal::Never) {
            then_frame.returned = ir::true_expr();
        }
        if matches!(else_val, SVal::Never) {
            else_frame.returned = ir::true_expr();
        }

        frame.returned = ir::ite(cond.clone(), then_frame.returned.clone(), else_frame.returned.clone());
        frame.return_val = match (&then_frame.return_val, &else_frame.return_val) {
            (Some(a), Some(b)) => Some(
                merge_sval(&cond, a, b)
                    .ok_or_else(|| self.unsup(eif.span(), "cannot merge return values across `if`"))?,
            ),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b.clone()),
            (None, None) => None,
        };

        if then_frame.returned.is_true() && !else_frame.returned.is_true() {
            return Ok(else_val);
        }
        if else_frame.returned.is_true() && !then_frame.returned.is_true() {
            return Ok(then_val);
        }
        if matches!((&then_val, &else_val), (SVal::Unit, SVal::Unit)) {
            return Ok(SVal::Unit);
        }
        merge_sval(&cond, &then_val, &else_val)
            .ok_or_else(|| self.unsup(eif.span(), "incompatible branch types in `if`"))
    }

    fn record_dead_block_asserts(&mut self, block: &Block) {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Macro(sm) => {
                    if let Some(mname) = sm.mac.path.segments.last().map(|s| s.ident.to_string())
                        && matches!(mname.as_str(), "assert" | "assert_eq" | "assert_ne" | "reference" | "contract" | "using")
                    {
                        self.push_obligation(
                            ObligationKind::Expect,
                            ir::false_expr(),
                            ir::true_expr(),
                            sm.span(),
                            sm.to_token_stream().to_string(),
                            None,
                        );
                    }
                }
                Stmt::Expr(e, _) => self.record_dead_expr_asserts(e),
                _ => {}
            }
        }
    }

    fn record_dead_expr_asserts(&mut self, expr: &SynExpr) {
        match expr {
            SynExpr::Block(eb) => self.record_dead_block_asserts(&eb.block),
            SynExpr::If(eif) => {
                self.record_dead_block_asserts(&eif.then_branch);
                if let Some((_, eb)) = &eif.else_branch {
                    self.record_dead_expr_asserts(eb);
                }
            }
            SynExpr::Macro(em) => {
                if let Some(mname) = em.mac.path.segments.last().map(|s| s.ident.to_string())
                    && matches!(mname.as_str(), "assert" | "assert_eq" | "assert_ne" | "reference" | "contract" | "using")
                {
                    self.push_obligation(
                        ObligationKind::Expect,
                        ir::false_expr(),
                        ir::true_expr(),
                        em.span(),
                        em.to_token_stream().to_string(),
                        None,
                    );
                }
            }
            _ => {}
        }
    }

    fn eval_match(
        &mut self,
        em: &ExprMatch,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let scrut = self.eval_expr(&em.expr, frame, guard, None)?;
        let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
        let mut remaining = ir::true_expr();
        let mut arm_results: Vec<(Expr, SVal, Frame)> = Vec::new();
        let outer_ids = frame.outer_var_ids();

        for arm in &em.arms {
            if remaining.is_false() {
                break;
            }
            let mut arm_frame = frame.clone();
            arm_frame.push_scope();
            let pat_cond = self.match_pattern(&arm.pat, &scrut, &mut arm_frame)?;
            let mut arm_cond = ir::and(remaining.clone(), pat_cond);
            if let Some((_, guard_expr)) = &arm.guard {
                let g_active = ir::and(active_guard.clone(), arm_cond.clone());
                let mut g_frame = arm_frame.clone();
                let gv = self.eval_expr(guard_expr, &mut g_frame, &g_active, Some(&RType::Bool))?;
                if !ir::same(&g_frame.returned, &arm_frame.returned)
                    || outer_ids.iter().any(|id| {
                        match (arm_frame.vars.get(id), g_frame.vars.get(id)) {
                            (Some(a), Some(b)) => !same_sval(a, b),
                            _ => false,
                        }
                    })
                {
                    return Err(self.unsup(
                        guard_expr.span(),
                        "side effects or early returns inside `match` arm guards are not supported",
                    ));
                }
                let ge = gv.as_bool(self, guard_expr.span())?;
                arm_cond = ir::and(arm_cond, ge);
            }
            let full_guard = ir::and(active_guard.clone(), arm_cond.clone());
            if !full_guard.is_false() {
                let val = self.eval_expr(&arm.body, &mut arm_frame, &full_guard, expected)?;
                if matches!(val, SVal::Never) {
                    arm_frame.returned = ir::true_expr();
                }
                arm_frame.pop_scope();
                arm_results.push((arm_cond.clone(), val, arm_frame));
            } else if self.call_depth == 0 {
                self.record_dead_expr_asserts(&arm.body);
            }
            remaining = ir::and(remaining, ir::not(arm_cond));
        }

        if arm_results.is_empty() {
            return Ok(SVal::Unit);
        }

        let mut acc_iter = arm_results.into_iter().rev();
        let (_, mut acc_val, mut acc_frame) = acc_iter.next().unwrap();

        for (cond, val, aframe) in acc_iter {
            for id in &outer_ids {
                if let (Some(v1), Some(v2)) = (aframe.vars.get(id), acc_frame.vars.get(id)) {
                    let merged = merge_sval(&cond, v1, v2)
                        .ok_or_else(|| self.unsup(em.span(), "cannot merge match arm state"))?;
                    acc_frame.vars.insert(*id, merged);
                }
            }
            acc_frame.returned =
                ir::ite(cond.clone(), aframe.returned.clone(), acc_frame.returned.clone());
            acc_frame.return_val = match (&aframe.return_val, &acc_frame.return_val) {
                (Some(a), Some(b)) => Some(
                    merge_sval(&cond, a, b)
                        .ok_or_else(|| self.unsup(em.span(), "cannot merge match returns"))?,
                ),
                (Some(a), None) => Some(a.clone()),
                (None, Some(b)) => Some(b.clone()),
                (None, None) => None,
            };
            if !matches!((&val, &acc_val), (SVal::Unit, SVal::Unit)) {
                acc_val = merge_sval(&cond, &val, &acc_val)
                    .ok_or_else(|| self.unsup(em.span(), "incompatible match arm types"))?;
            }
        }

        for id in &outer_ids {
            if let Some(v) = acc_frame.vars.get(id) {
                frame.vars.insert(*id, v.clone());
            }
        }
        frame.returned = acc_frame.returned;
        frame.return_val = acc_frame.return_val;
        Ok(acc_val)
    }

    fn match_pattern(
        &mut self,
        pat: &Pat,
        scrut: &SVal,
        frame: &mut Frame,
    ) -> Result<Expr, Unsupported> {
        match pat {
            Pat::Wild(_) => Ok(ir::true_expr()),
            Pat::Ident(pi) if pi.subpat.is_none() => {
                let name = pi.ident.to_string();
                if name == "None"
                    && let SVal::Option { is_some, .. } = scrut
                {
                    return Ok(ir::not(is_some.clone()));
                }
                if pi.by_ref.is_none() && pi.mutability.is_none() {
                    let (root, expanded) = frame.expand_path_segs_rooted(
                        false,
                        std::slice::from_ref(&name),
                        Ns::Value,
                    );
                    // Only resolve in-scope (imported/re-exported/globbed) unit enum variants;
                    // unimported identifiers bind variables as in Rust.
                    if let SVal::Enum { name: en_name, tag, .. } = scrut
                        && let Some((en_key, var_name)) = self
                            .index
                            .resolve_enum_variant_in_scope_rooted(
                                &frame.file,
                                &frame.mod_path,
                                root,
                                &expanded,
                            )
                        && en_key == *en_name
                        && let Some(en) = self.index.enums.get(en_name)
                        && let Some(idx) = en.variants.iter().position(|v| {
                            v.name == var_name && matches!(v.fields, EnumVariantFields::Unit)
                        })
                    {
                        return Ok(ir::eq(tag.clone(), ir::lit_int(idx as u64)));
                    }
                    let const_opt = if root != PathRoot::Relative
                        || expanded.len() != 1
                        || expanded[0] != name
                    {
                        self.index
                            .resolve_const_rooted(&frame.file, &frame.mod_path, root, &expanded)
                            .cloned()
                    } else {
                        self.index
                            .resolve_const_in_scope(&frame.file, &frame.mod_path, &name)
                            .cloned()
                    };
                    if let Some(c) = const_opt {
                        let rty = resolve_type(self.index, &c.file, &c.module_path, &c.ty)
                            .map_err(|m| self.unsup(pi.span(), m))?;
                        let mut sub_frame =
                            Frame::new(c.file, c.module_path, HashMap::new(), Some(rty.clone()));
                        let cval =
                            self.eval_expr(&c.expr, &mut sub_frame, &ir::true_expr(), Some(&rty))?;
                        return eq_sval(scrut, &cval, self.index)
                            .ok_or_else(|| self.unsup(pi.span(), "constant pattern mismatch"));
                    }
                }
                frame.bind_new(name, scrut.clone());
                Ok(ir::true_expr())
            }
            Pat::Or(po) => {
                let mut cond = ir::false_expr();
                let before_len = frame.vars.len();
                for case in &po.cases {
                    let mut alt_frame = frame.clone();
                    let c = self.match_pattern(case, scrut, &mut alt_frame)?;
                    if alt_frame.vars.len() != before_len {
                        return Err(self.unsup(
                            po.span(),
                            "variable bindings inside `|` or-patterns are not supported",
                        ));
                    }
                    cond = ir::or(cond, c);
                }
                Ok(cond)
            }
            Pat::Lit(pl) => {
                let lv = self.eval_lit(&pl.lit, pl.span(), Some(&scrut.rtype()))?;
                eq_sval(scrut, &lv, self.index)
                    .ok_or_else(|| self.unsup(pl.span(), "literal pattern mismatch"))
            }
            Pat::Range(pr) => {
                let (e, _) = scrut.as_int(self, pr.span())?;
                let mut cond = ir::true_expr();
                if let Some(start) = &pr.start {
                    let lo = eval_const_bigint(start)
                        .ok_or_else(|| self.unsup(pr.span(), "non-constant range pattern"))?;
                    cond = ir::and(cond, ir::le(ir::lit_int(lo), e.clone()));
                }
                if let Some(end) = &pr.end {
                    let hi = eval_const_bigint(end)
                        .ok_or_else(|| self.unsup(pr.span(), "non-constant range pattern"))?;
                    let upper = match pr.limits {
                        RangeLimits::HalfOpen(_) => ir::lt(e, ir::lit_int(hi)),
                        RangeLimits::Closed(_) => ir::le(e, ir::lit_int(hi)),
                    };
                    cond = ir::and(cond, upper);
                }
                Ok(cond)
            }
            Pat::Path(pp) => {
                let raw_segs: Vec<String> =
                    pp.path.segments.iter().map(|s| s.ident.to_string()).collect();
                let (root, segs) = frame.expand_path_segs_rooted(
                    pp.path.leading_colon.is_some(),
                    &raw_segs,
                    Ns::Value,
                );
                if let SVal::Enum { name: en_name, tag, .. } = scrut {
                    if let Some((en_key, var_name)) = self
                        .index
                        .resolve_enum_variant_in_scope_rooted(
                            &frame.file,
                            &frame.mod_path,
                            root,
                            &segs,
                        )
                        && en_key == *en_name
                        && let Some(en) = self.index.enums.get(en_name)
                        && let Some(idx) = en.variants.iter().position(|v| {
                            v.name == var_name && matches!(v.fields, EnumVariantFields::Unit)
                        })
                    {
                        return Ok(ir::eq(tag.clone(), ir::lit_int(idx as u64)));
                    }
                    if segs.len() >= 2
                        && let Ok(Some(en_key)) = self.index.resolve_enum_rooted(
                            &frame.file,
                            &frame.mod_path,
                            root,
                            &segs[..segs.len() - 1],
                        )
                        && en_key == *en_name
                        && let Some(var_name) = segs.last()
                        && let Some(en) = self.index.enums.get(en_name)
                        && let Some(idx) = en.variants.iter().position(|v| {
                            v.name == *var_name && matches!(v.fields, EnumVariantFields::Unit)
                        })
                    {
                        return Ok(ir::eq(tag.clone(), ir::lit_int(idx as u64)));
                    }
                }
                if segs.last().map(String::as_str) == Some("None")
                    && let SVal::Option { is_some, .. } = scrut
                {
                    return Ok(ir::not(is_some.clone()));
                }
                if let Some(c) = self
                    .index
                    .resolve_const_rooted(&frame.file, &frame.mod_path, root, &segs)
                    .cloned()
                {
                    let rty = resolve_type(self.index, &c.file, &c.module_path, &c.ty)
                        .map_err(|m| self.unsup(pp.span(), m))?;
                    let mut sub_frame =
                        Frame::new(c.file, c.module_path, HashMap::new(), Some(rty.clone()));
                    let cval = self.eval_expr(&c.expr, &mut sub_frame, &ir::true_expr(), Some(&rty))?;
                    return eq_sval(scrut, &cval, self.index)
                        .ok_or_else(|| self.unsup(pp.span(), "constant pattern mismatch"));
                }
                Err(self.unsup(pp.span(), "unsupported path pattern in `match`"))
            }
            Pat::Tuple(pt) => {
                let SVal::Tuple(vals) = scrut else {
                    return Err(self.unsup(pt.span(), "tuple pattern on non-tuple value"));
                };
                if pt.elems.len() != vals.len() {
                    return Err(self.unsup(pt.span(), "tuple pattern arity mismatch"));
                }
                let mut cond = ir::true_expr();
                for (p, v) in pt.elems.iter().zip(vals.iter()) {
                    let c = self.match_pattern(p, v, frame)?;
                    cond = ir::and(cond, c);
                }
                Ok(cond)
            }
            Pat::TupleStruct(pts) => {
                let raw_segs: Vec<String> = pts
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                let (root, segs) = frame.expand_path_segs_rooted(
                    pts.path.leading_colon.is_some(),
                    &raw_segs,
                    Ns::Value,
                );
                let last = segs.last().cloned().unwrap_or_default();
                if last == "Some"
                    && pts.elems.len() == 1
                    && let SVal::Option { is_some, inner, .. } = scrut
                {
                    let inner_cond = self.match_pattern(&pts.elems[0], inner, frame)?;
                    return Ok(ir::and(is_some.clone(), inner_cond));
                }
                if last == "Ok"
                    && pts.elems.len() == 1
                    && let SVal::Result { is_ok, ok_val, .. } = scrut
                {
                    let inner_cond = self.match_pattern(&pts.elems[0], ok_val, frame)?;
                    return Ok(ir::and(is_ok.clone(), inner_cond));
                }
                if last == "Err"
                    && pts.elems.len() == 1
                    && let SVal::Result { is_ok, err_val, .. } = scrut
                {
                    let inner_cond = self.match_pattern(&pts.elems[0], err_val, frame)?;
                    return Ok(ir::and(ir::not(is_ok.clone()), inner_cond));
                }
                if let SVal::Enum {
                    name: en_name,
                    tag,
                    payloads,
                } = scrut
                {
                    let var_name_opt = self
                        .index
                        .resolve_enum_variant_in_scope_rooted(
                            &frame.file,
                            &frame.mod_path,
                            root,
                            &segs,
                        )
                        .and_then(|(k, v)| (k == *en_name).then_some(v))
                        .or_else(|| Some(last.clone()));
                    if let Some(var_name) = var_name_opt
                        && let Some(en) = self.index.enums.get(en_name)
                        && let Some(idx) = en.variants.iter().position(|v| v.name == var_name)
                        && let Some(EnumPayload::Tuple(vals)) = payloads.get(idx)
                        && pts.elems.len() == vals.len()
                    {
                        let mut cond = ir::eq(tag.clone(), ir::lit_int(idx as u64));
                        for (p, v) in pts.elems.iter().zip(vals.iter()) {
                            let c = self.match_pattern(p, v, frame)?;
                            cond = ir::and(cond, c);
                        }
                        return Ok(cond);
                    }
                }
                Err(self.unsup(pts.span(), "unsupported tuple-struct pattern in `match`"))
            }
            Pat::Struct(ps) => {
                let raw_segs: Vec<String> = ps
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                let (root, segs) = frame.expand_path_segs_rooted(
                    ps.path.leading_colon.is_some(),
                    &raw_segs,
                    Ns::Type,
                );
                let last = segs.last().cloned().unwrap_or_default();
                if let SVal::Enum {
                    name: en_name,
                    tag,
                    payloads,
                } = scrut
                {
                    let var_name_opt = self
                        .index
                        .resolve_enum_variant_in_scope_rooted(
                            &frame.file,
                            &frame.mod_path,
                            root,
                            &segs,
                        )
                        .and_then(|(k, v)| (k == *en_name).then_some(v))
                        .or_else(|| Some(last.clone()));
                    if let Some(var_name) = var_name_opt
                        && let Some(en) = self.index.enums.get(en_name)
                        && let Some(idx) = en.variants.iter().position(|v| v.name == var_name)
                        && let Some(EnumPayload::Struct(fmap)) = payloads.get(idx)
                    {
                        let mut cond = ir::eq(tag.clone(), ir::lit_int(idx as u64));
                        for fp in &ps.fields {
                            let Member::Named(fi) = &fp.member else {
                                return Err(self.unsup(fp.span(), "unnamed field in enum struct pattern"));
                            };
                            let fname = fi.to_string();
                            let val = fmap.get(&fname).ok_or_else(|| {
                                self.unsup(fp.span(), format!("unknown variant field `{fname}`"))
                            })?;
                            let c = self.match_pattern(&fp.pat, val, frame)?;
                            cond = ir::and(cond, c);
                        }
                        return Ok(cond);
                    }
                }
                if let SVal::Struct { name, fields } = scrut
                    && (name == &last || name.rsplit("::").next() == Some(last.as_str()))
                {
                    let mut cond = ir::true_expr();
                    for fp in &ps.fields {
                        let Member::Named(fi) = &fp.member else {
                            return Err(self.unsup(fp.span(), "unnamed field in struct pattern"));
                        };
                        let fname = fi.to_string();
                        let val = fields.get(&fname).ok_or_else(|| {
                            self.unsup(fp.span(), format!("unknown struct field `{fname}`"))
                        })?;
                        let c = self.match_pattern(&fp.pat, val, frame)?;
                        cond = ir::and(cond, c);
                    }
                    return Ok(cond);
                }
                Err(self.unsup(ps.span(), "unsupported struct pattern in `match`"))
            }
            Pat::Slice(ps) => {
                if ps.elems.iter().any(|p| matches!(p, Pat::Rest(_))) {
                    return Err(self.unsup(
                        ps.span(),
                        "rest (`..`) inside slice patterns is not supported",
                    ));
                }
                match scrut {
                    SVal::FixedList { len, elems, .. } => {
                        if ps.elems.len() > elems.len() {
                            return Ok(ir::false_expr());
                        }
                        let mut cond = ir::eq(len.clone(), ir::lit_int(ps.elems.len() as u64));
                        for (p, el) in ps.elems.iter().zip(elems.iter()) {
                            let c = self.match_pattern(p, el, frame)?;
                            cond = ir::and(cond, c);
                        }
                        Ok(cond)
                    }
                    SVal::List { expr, elem_ty } => {
                        let Some(items) = list_literal_items(expr) else {
                            return Err(self.unsup(
                                ps.span(),
                                "slice patterns are only supported on fixed-length slices/lists",
                            ));
                        };
                        if ps.elems.len() != items.len() {
                            return Ok(ir::false_expr());
                        }
                        let mut cond = ir::true_expr();
                        for (p, item) in ps.elems.iter().zip(items.iter()) {
                            let el = SVal::from_ir_expr(item.clone(), elem_ty).ok_or_else(|| {
                                self.unsup(ps.span(), "unsupported slice pattern element type")
                            })?;
                            let c = self.match_pattern(p, &el, frame)?;
                            cond = ir::and(cond, c);
                        }
                        Ok(cond)
                    }
                    _ => Err(self.unsup(ps.span(), "slice pattern on non-slice value")),
                }
            }
            _ => Err(self.unsup(pat.span(), "unsupported `match` pattern")),
        }
    }

    fn eval_return(
        &mut self,
        er: &ExprReturn,
        frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let want = frame.expected_ret.clone();
        let val = if let Some(expr) = &er.expr {
            self.eval_expr(expr, frame, guard, want.as_ref())?
        } else {
            SVal::Unit
        };
        if let Some(ref want_ty) = want
            && !types_compatible(&val.rtype(), want_ty)
        {
            return Err(self.unsup(er.span(), "return expression type does not match function return type"));
        }
        frame.return_val = match &frame.return_val {
            Some(prev) => Some(
                merge_sval(&frame.returned, prev, &val)
                    .ok_or_else(|| self.unsup(er.span(), "incompatible `return` value types"))?,
            ),
            None => Some(val),
        };
        frame.returned = ir::true_expr();
        Ok(SVal::Never)
    }

    fn eval_tuple(
        &mut self,
        et: &ExprTuple,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        if et.elems.is_empty() {
            return Ok(SVal::Unit);
        }
        let elem_hints = match expected {
            Some(RType::Tuple(ts)) => Some(ts.as_slice()),
            _ => None,
        };
        let mut vals = Vec::with_capacity(et.elems.len());
        for (i, elem) in et.elems.iter().enumerate() {
            let hint = elem_hints.and_then(|hs| hs.get(i));
            vals.push(self.eval_expr(elem, frame, guard, hint)?);
        }
        Ok(SVal::Tuple(vals))
    }

    fn eval_struct(
        &mut self,
        es: &ExprStruct,
        frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let raw_segs: Vec<String> = es.path.segments.iter().map(|s| s.ident.to_string()).collect();
        let (root, segs) =
            frame.expand_path_segs_rooted(es.path.leading_colon.is_some(), &raw_segs, Ns::Type);
        // Enum struct variant: `EnumName::Variant { field: val, ... }` or `mod::Enum::Variant { ... }`
        if segs.len() >= 2 {
            let en_segs = &segs[..segs.len() - 1];
            let var_name = &segs[segs.len() - 1];
            if let Ok(Some(en_key)) = self
                .index
                .resolve_enum_rooted(&frame.file, &frame.mod_path, root, en_segs)
                && let Some(en) = self.index.enums.get(&en_key).cloned()
                && let Some(tag_idx) = en.variants.iter().position(|v| v.name == *var_name)
                && let EnumVariantFields::Struct(field_defs) = &en.variants[tag_idx].fields
            {
                let mut payloads = default_enum_payloads(&en, self.index, 0).ok_or_else(|| {
                    self.unsup(es.span(), format!("could not construct payloads for `{en_key}`"))
                })?;
                let mut fmap = BTreeMap::new();
                for fv in &es.fields {
                    let Member::Named(ident) = &fv.member else {
                        return Err(self.unsup(fv.span(), "unnamed variant field is not supported"));
                    };
                    let fname = ident.to_string();
                    let field_ty = field_defs
                        .iter()
                        .find(|(k, _)| k == &fname)
                        .and_then(|(_, t)| {
                            resolve_type(self.index, &en.file, &en.module_path, t).ok()
                        });
                    let v = self.eval_expr(&fv.expr, frame, guard, field_ty.as_ref())?;
                    fmap.insert(fname, v);
                }
                payloads[tag_idx] = EnumPayload::Struct(fmap);
                return Ok(SVal::Enum {
                    name: en_key,
                    tag: ir::lit_int(tag_idx as u64),
                    payloads,
                });
            }
        }
        let name = self
            .index
            .resolve_struct_rooted(&frame.file, &frame.mod_path, root, &segs)
            .map_err(|m| self.unsup(es.span(), m))?
            .ok_or_else(|| self.unsup(es.span(), format!("unknown struct `{}`", segs.join("::"))))?;
        let st = self
            .index
            .structs
            .get(&name)
            .ok_or_else(|| self.unsup(es.span(), format!("unknown struct `{name}`")))?
            .clone();

        let mut fields = if let Some(rest) = &es.rest {
            match self.eval_expr(rest, frame, guard, Some(&RType::Struct(name.clone())))? {
                SVal::Struct { fields, .. } => fields,
                _ => return Err(self.unsup(rest.span(), "struct update base is not a struct")),
            }
        } else {
            BTreeMap::new()
        };

        for fv in &es.fields {
            let Member::Named(ident) = &fv.member else {
                return Err(self.unsup(fv.span(), "unnamed struct field is not supported"));
            };
            let fname = ident.to_string();
            let field_ty = st
                .fields
                .iter()
                .find(|(k, _)| k == &fname)
                .and_then(|(_, t)| resolve_type(self.index, &st.file, &st.module_path, t).ok());
            let v = self.eval_expr(&fv.expr, frame, guard, field_ty.as_ref())?;
            fields.insert(fname, v);
        }

        Ok(SVal::Struct { name, fields })
    }

    fn eval_field(
        &mut self,
        ef: &ExprField,
        frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let base = self.eval_expr(&ef.base, frame, guard, None)?;
        match (&base, &ef.member) {
            (SVal::Struct { fields, name }, Member::Named(ident)) => fields
                .get(&ident.to_string())
                .cloned()
                .ok_or_else(|| self.unsup(ef.span(), format!("unknown field `{ident}` on `{name}`"))),
            (SVal::Tuple(vals), Member::Unnamed(idx)) => vals
                .get(idx.index as usize)
                .cloned()
                .ok_or_else(|| self.unsup(ef.span(), "tuple index out of bounds")),
            _ => Err(self.unsup(ef.span(), "unsupported field access")),
        }
    }

    fn eval_call(
        &mut self,
        ec: &ExprCall,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let SynExpr::Path(ep) = ec.func.as_ref() else {
            return Err(self.unsup(ec.span(), "indirect function calls are not supported"));
        };
        let raw_segs: Vec<String> = ep.path.segments.iter().map(|s| s.ident.to_string()).collect();
        let (root, segs) =
            frame.expand_path_segs_rooted(ep.path.leading_colon.is_some(), &raw_segs, Ns::Value);

        // Built-in `Some(x)` / `Option::Some(x)`
        if (segs.len() == 1 && segs[0] == "Some")
            || (segs.len() == 2 && segs[0] == "Option" && segs[1] == "Some")
        {
            if ec.args.len() != 1 {
                return Err(self.unsup(ec.span(), "`Some` expects 1 argument"));
            }
            let inner_hint = match expected {
                Some(RType::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            let val = self.eval_expr(&ec.args[0], frame, guard, inner_hint)?;
            let inner_ty = val.rtype();
            return Ok(SVal::Option {
                is_some: ir::true_expr(),
                inner: Box::new(val),
                inner_ty,
            });
        }

        // Built-in `Ok(x)` / `Result::Ok(x)` and `Err(e)` / `Result::Err(e)`
        if (segs.len() == 1 && segs[0] == "Ok")
            || (segs.len() == 2 && segs[0] == "Result" && segs[1] == "Ok")
        {
            if ec.args.len() != 1 {
                return Err(self.unsup(ec.span(), "`Ok` expects 1 argument"));
            }
            let (ok_hint, err_ty) = match expected {
                Some(RType::Result(ok_t, err_t)) => (Some(ok_t.as_ref()), (**err_t).clone()),
                _ => (None, RType::Unit),
            };
            let val = self.eval_expr(&ec.args[0], frame, guard, ok_hint)?;
            let ok_ty = val.rtype();
            let err_val = default_sval(&err_ty, self.index)
                .ok_or_else(|| self.unsup(ec.span(), "could not construct default error type for `Ok`"))?;
            return Ok(SVal::Result {
                is_ok: ir::true_expr(),
                ok_val: Box::new(val),
                err_val: Box::new(err_val),
                ok_ty,
                err_ty,
            });
        }

        if (segs.len() == 1 && segs[0] == "Err")
            || (segs.len() == 2 && segs[0] == "Result" && segs[1] == "Err")
        {
            if ec.args.len() != 1 {
                return Err(self.unsup(ec.span(), "`Err` expects 1 argument"));
            }
            let (ok_ty, err_hint) = match expected {
                Some(RType::Result(ok_t, err_t)) => ((**ok_t).clone(), Some(err_t.as_ref())),
                _ => (RType::Unit, None),
            };
            let val = self.eval_expr(&ec.args[0], frame, guard, err_hint)?;
            let err_ty = val.rtype();
            let ok_val = default_sval(&ok_ty, self.index)
                .ok_or_else(|| self.unsup(ec.span(), "could not construct default ok type for `Err`"))?;
            return Ok(SVal::Result {
                is_ok: ir::false_expr(),
                ok_val: Box::new(ok_val),
                err_val: Box::new(val),
                ok_ty,
                err_ty,
            });
        }

        // Built-in `String::new()` and `String::from(s)`
        if segs.len() == 2 && segs[0] == "String" && segs[1] == "new" && ec.args.is_empty() {
            return Ok(SVal::Str(ir::lit_str("")));
        }
        if segs.len() == 2 && segs[0] == "String" && segs[1] == "from" && ec.args.len() == 1 {
            let v = self.eval_expr(&ec.args[0], frame, guard, Some(&RType::Str))?;
            let se = v.as_str(self, ec.args[0].span())?;
            return Ok(SVal::Str(se));
        }

        // Built-in `Vec::new()`
        if segs.len() == 2 && segs[0] == "Vec" && segs[1] == "new" && ec.args.is_empty() {
            let ety = match expected {
                Some(RType::List(t)) => (**t).clone(),
                _ => {
                    return Err(self.unsup(
                        ec.span(),
                        "`Vec::new()` requires a known `Vec<T>` type annotation",
                    ));
                }
            };
            if let Some(list_ty) = ety.scalar_ir_ty().and_then(Ty::list_of) {
                return Ok(SVal::List {
                    expr: ir::list_lit(list_ty, Vec::new()),
                    elem_ty: ety,
                });
            }
            return Ok(SVal::FixedList {
                len: ir::lit_int(0),
                elems: Vec::new(),
                elem_ty: ety,
            });
        }

        // Lossless primitive integer widening `T::from(x)` (including `bool -> T`).
        if segs.len() == 2
            && segs[1] == "from"
            && ec.args.len() == 1
            && let Some(dspec) = IntSpec::from_name(&segs[0])
        {
            let src_val = self.eval_expr(&ec.args[0], frame, guard, None)?;
            match src_val {
                SVal::Int { expr, spec: sspec } => {
                    if sspec.min < dspec.min || sspec.max > dspec.max {
                        return Err(self.unsup(
                            ec.span(),
                            format!(
                                "lossy or unsupported conversion `{}::from({})`",
                                dspec.name, sspec.name
                            ),
                        ));
                    }
                    return Ok(SVal::Int {
                        expr,
                        spec: dspec.unwrapped(),
                    });
                }
                SVal::Bool(b) => {
                    return Ok(SVal::Int {
                        expr: ir::ite(b, ir::lit_int(1), ir::lit_int(0)),
                        spec: dspec.unwrapped(),
                    });
                }
                _ => {
                    return Err(self.unsup(
                        ec.span(),
                        format!("unsupported argument to `{}::from()`", dspec.name),
                    ));
                }
            }
        }

        // Enum tuple variant constructor: `EnumName::Variant(a, b)`, `mod::Enum::Variant(a, b)`,
        // or re-exported / imported alias `Pick(a, b)` (`pub use E::A as Pick;`).
        let resolved_tuple_variant = self
            .index
            .resolve_enum_variant_in_scope_rooted(&frame.file, &frame.mod_path, root, &segs)
            .or_else(|| {
                if segs.len() >= 2 {
                    let en_segs = &segs[..segs.len() - 1];
                    let var_name = &segs[segs.len() - 1];
                    self.index
                        .resolve_enum_rooted(&frame.file, &frame.mod_path, root, en_segs)
                        .ok()
                        .flatten()
                        .map(|en_key| (en_key, var_name.clone()))
                } else {
                    None
                }
            });
        if let Some((en_key, var_name)) = resolved_tuple_variant
            && let Some(en) = self.index.enums.get(&en_key).cloned()
            && let Some(tag_idx) = en.variants.iter().position(|v| v.name == var_name)
            && let EnumVariantFields::Tuple(field_tys) = &en.variants[tag_idx].fields
        {
            if ec.args.len() != field_tys.len() {
                return Err(self.unsup(
                    ec.span(),
                    format!("variant `{en_key}::{var_name}` argument count mismatch"),
                ));
            }
            let mut payloads = default_enum_payloads(&en, self.index, 0).ok_or_else(|| {
                self.unsup(ec.span(), format!("could not construct payloads for `{en_key}`"))
            })?;
            let mut vals = Vec::with_capacity(field_tys.len());
            for (arg_e, fty) in ec.args.iter().zip(field_tys.iter()) {
                let hint = resolve_type(self.index, &en.file, &en.module_path, fty).ok();
                vals.push(self.eval_expr(arg_e, frame, guard, hint.as_ref())?);
            }
            payloads[tag_idx] = EnumPayload::Tuple(vals);
            return Ok(SVal::Enum {
                name: en_key,
                tag: ir::lit_int(tag_idx as u64),
                payloads,
            });
        }

        // `Dst::from(x)` via indexed `impl From<Src> for Dst`, unless an inherent `Dst::from` exists.
        if segs.len() >= 2
            && segs.last().map(String::as_str) == Some("from")
            && ec.args.len() == 1
            && self
                .index
                .resolve_fn_rooted(&frame.file, &frame.mod_path, root, &segs)
                .is_none()
        {
            let ty_segs = &segs[..segs.len() - 1];
            let dst_ty = if let Ok(Some(st_key)) = self
                .index
                .resolve_struct_rooted(&frame.file, &frame.mod_path, root, ty_segs)
            {
                Some(RType::Struct(st_key))
            } else if let Ok(Some(en_key)) = self
                .index
                .resolve_enum_rooted(&frame.file, &frame.mod_path, root, ty_segs)
            {
                Some(RType::Enum(en_key))
            } else {
                None
            };
            if let Some(dst_ty) = dst_ty {
                let src_val = self.eval_expr(&ec.args[0], frame, guard, None)?;
                if src_val.rtype() == dst_ty {
                    return Ok(src_val);
                }
                if let Some(converted) =
                    self.apply_from_conversion(src_val, &dst_ty, ec.span(), guard)?
                {
                    return Ok(converted);
                }
            }
        }

        // Resolve crate function or inherent associated function
        let entry = self
            .index
            .resolve_fn_rooted(&frame.file, &frame.mod_path, root, &segs)
            .cloned()
            .ok_or_else(|| {
                self.unsup(
                    ec.span(),
                    format!("calling `{}` is not supported (not found in crate)", segs.join("::")),
                )
            })?;

        self.inline_fn(&entry, None, None, &ec.args, ec.span(), frame, guard, expected)
    }

    fn eval_method_call(
        &mut self,
        emc: &ExprMethodCall,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let recv = self.eval_expr(&emc.receiver, frame, guard, None)?;
        let guard = &ir::and(guard.clone(), ir::not(frame.returned.clone()));
        let method = emc.method.to_string();
        let text = emc.to_token_stream().to_string();

        // User-defined inherent method on struct or enum
        let type_name = match &recv {
            SVal::Struct { name, .. } | SVal::Enum { name, .. } => Some(name.clone()),
            _ => None,
        };
        if let Some(tn) = type_name
            && let Some(entry) = self.index.resolve_method(&tn, &method).cloned()
        {
            let recv_target = self.parse_place_target(&emc.receiver, frame, true);
            return self.inline_fn(
                &entry,
                Some(recv),
                recv_target,
                &emc.args,
                emc.span(),
                frame,
                guard,
                expected,
            );
        }

        if method == "into" && emc.args.is_empty() {
            if let Some(dst_ty) = expected {
                if recv.rtype() == *dst_ty {
                    return Ok(recv);
                }
                if let Some(converted) =
                    self.apply_from_conversion(recv, dst_ty, emc.span(), guard)?
                {
                    return Ok(converted);
                }
            }
            return Err(self.unsup(
                emc.span(),
                "`.into()` requires a known target type with a matching `impl From` in this workspace",
            ));
        }

        match (&recv, method.as_str()) {
            (SVal::Int { expr, spec }, "value") if spec.bounded_wrapper && emc.args.is_empty() => {
                Ok(SVal::Int {
                    expr: expr.clone(),
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "abs") if emc.args.is_empty() => {
                if !spec.signed {
                    return Err(self.unsup(emc.span(), "`.abs()` is only defined on signed ints"));
                }
                self.push_obligation(
                    ObligationKind::Overflow,
                    guard.clone(),
                    ir::not(ir::eq(expr.clone(), ir::lit_int(spec.min.clone()))),
                    emc.span(),
                    text,
                    None,
                );
                let res = ir::ite(
                    ir::lt(expr.clone(), ir::lit_int(0)),
                    ir::neg(expr.clone()),
                    expr.clone(),
                );
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "min" | "max") if emc.args.len() == 1 => {
                let other = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let (oe, ospec) = other.as_int(self, emc.args[0].span())?;
                if spec.name != ospec.name {
                    return Err(self.unsup(emc.span(), "mismatched integer types in `.min`/`.max`"));
                }
                let cond = if method == "min" {
                    ir::le(expr.clone(), oe.clone())
                } else {
                    ir::le(oe.clone(), expr.clone())
                };
                Ok(SVal::Int {
                    expr: ir::ite(cond, expr.clone(), oe),
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "clamp") if emc.args.len() == 2 => {
                let lo_v = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let hi_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                let hi_v = self.eval_expr(
                    &emc.args[1],
                    frame,
                    &hi_guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                let (lo, lo_spec) = lo_v.as_int(self, emc.args[0].span())?;
                let (hi, hi_spec) = hi_v.as_int(self, emc.args[1].span())?;
                if spec.name != lo_spec.name || spec.name != hi_spec.name {
                    return Err(self.unsup(emc.span(), "mismatched integer types in `.clamp()`"));
                }
                self.push_obligation(
                    ObligationKind::Nothrow,
                    active_guard,
                    ir::le(lo.clone(), hi.clone()),
                    emc.span(),
                    text,
                    None,
                );
                let res = ir::ite(
                    ir::lt(expr.clone(), lo.clone()),
                    lo,
                    ir::ite(ir::lt(hi.clone(), expr.clone()), hi, expr.clone()),
                );
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "div_ceil") if !spec.signed && emc.args.len() == 1 => {
                let dv = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                let (d, dspec) = dv.as_int(self, emc.args[0].span())?;
                if spec.name != dspec.name {
                    return Err(self.unsup(emc.span(), "mismatched integer types in `.div_ceil()`"));
                }
                self.push_obligation(
                    ObligationKind::Nothrow,
                    active_guard,
                    ir::not(ir::eq(d.clone(), ir::lit_int(0))),
                    emc.span(),
                    text,
                    None,
                );
                // Exact Rust `uN::div_ceil`: (a / d) + if a % d > 0 { 1 } else { 0 }
                let q = ir::div(expr.clone(), d.clone());
                let r = ir::mod_op(expr.clone(), d);
                let res = ir::add(
                    q,
                    ir::ite(ir::eq(r, ir::lit_int(0)), ir::lit_int(0), ir::lit_int(1)),
                );
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (
                SVal::Int { expr, spec },
                "saturating_add" | "saturating_sub" | "saturating_mul",
            ) if emc.args.len() == 1 => {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if spec.name != ospec.name {
                    return Err(self.unsup(
                        emc.span(),
                        format!("mismatched integer types in `.{method}()`"),
                    ));
                }
                let raw = match method.as_str() {
                    "saturating_add" => ir::add(expr.clone(), o),
                    "saturating_sub" => ir::sub(expr.clone(), o),
                    "saturating_mul" => ir::mul(expr.clone(), o),
                    _ => unreachable!(),
                };
                let lo = ir::lit_int(spec.min.clone());
                let hi = ir::lit_int(spec.max.clone());
                let clamped = if !spec.signed {
                    match method.as_str() {
                        "saturating_add" | "saturating_mul" => {
                            ir::ite(ir::lt(hi.clone(), raw.clone()), hi, raw)
                        }
                        "saturating_sub" => ir::ite(ir::lt(raw.clone(), lo.clone()), lo, raw),
                        _ => unreachable!(),
                    }
                } else {
                    ir::ite(
                        ir::lt(raw.clone(), lo.clone()),
                        lo,
                        ir::ite(ir::lt(hi.clone(), raw.clone()), hi, raw),
                    )
                };
                Ok(SVal::Int {
                    expr: clamped,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "saturating_neg") if spec.signed && emc.args.is_empty() => {
                let min_e = ir::lit_int(spec.min.clone());
                let max_e = ir::lit_int(spec.max.clone());
                let res = ir::ite(ir::eq(expr.clone(), min_e), max_e, ir::neg(expr.clone()));
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "saturating_abs") if spec.signed && emc.args.is_empty() => {
                let min_e = ir::lit_int(spec.min.clone());
                let max_e = ir::lit_int(spec.max.clone());
                let res = ir::ite(
                    ir::eq(expr.clone(), min_e),
                    max_e,
                    ir::ite(
                        ir::lt(expr.clone(), ir::lit_int(0)),
                        ir::neg(expr.clone()),
                        expr.clone(),
                    ),
                );
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "saturating_div") if emc.args.len() == 1 => {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if spec.name != ospec.name {
                    return Err(self.unsup(emc.span(), "mismatched integer types in `.saturating_div()`"));
                }
                self.push_obligation(
                    ObligationKind::Nothrow,
                    active_guard,
                    ir::not(ir::eq(o.clone(), ir::lit_int(0))),
                    emc.span(),
                    text,
                    None,
                );
                let res = if spec.signed {
                    let is_min_neg1 = ir::and(
                        ir::eq(expr.clone(), ir::lit_int(spec.min.clone())),
                        ir::eq(o.clone(), ir::lit_int(-1)),
                    );
                    let safe_d = ir::ite(is_min_neg1.clone(), ir::lit_int(1), o);
                    ir::ite(is_min_neg1, ir::lit_int(spec.max.clone()), ir::div(expr.clone(), safe_d))
                } else {
                    ir::div(expr.clone(), o)
                };
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "wrapping_add" | "wrapping_sub")
                if emc.args.len() == 1 =>
            {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if spec.name != ospec.name {
                    return Err(self.unsup(emc.span(), format!("mismatched integer types in `.{method}()`")));
                }
                let raw = if method == "wrapping_add" {
                    ir::add(expr.clone(), o)
                } else {
                    ir::sub(expr.clone(), o)
                };
                let width: BigInt = (&spec.max - &spec.min) + 1;
                let lo = ir::lit_int(spec.min.clone());
                let hi = ir::lit_int(spec.max.clone());
                let wrapped = ir::ite(
                    ir::lt(hi, raw.clone()),
                    ir::sub(raw.clone(), ir::lit_int(width.clone())),
                    ir::ite(
                        ir::lt(raw.clone(), lo),
                        ir::add(raw.clone(), ir::lit_int(width)),
                        raw,
                    ),
                );
                Ok(SVal::Int {
                    expr: wrapped,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "wrapping_mul") if emc.args.len() == 1 => {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if spec.name != ospec.name {
                    return Err(self.unsup(emc.span(), "mismatched integer types in `.wrapping_mul()`"));
                }
                let raw = ir::mul(expr.clone(), o);
                let width: BigInt = (&spec.max - &spec.min) + 1;
                let wrapped = if spec.signed {
                    let w_e = ir::lit_int(width.clone());
                    let u = ir::sub(raw.clone(), ir::mul(ir::fdiv(raw, w_e.clone()), w_e.clone()));
                    ir::ite(ir::lt(ir::lit_int(spec.max.clone()), u.clone()), ir::sub(u.clone(), w_e), u)
                } else {
                    ir::mod_op(raw, ir::lit_int(width))
                };
                Ok(SVal::Int {
                    expr: wrapped,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "wrapping_div" | "wrapping_rem") if emc.args.len() == 1 => {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if spec.name != ospec.name {
                    return Err(self.unsup(emc.span(), format!("mismatched integer types in `.{method}()`")));
                }
                self.push_obligation(
                    ObligationKind::Nothrow,
                    active_guard,
                    ir::not(ir::eq(o.clone(), ir::lit_int(0))),
                    emc.span(),
                    text,
                    None,
                );
                let is_div = method == "wrapping_div";
                let res = if spec.signed {
                    let is_min_neg1 = ir::and(
                        ir::eq(expr.clone(), ir::lit_int(spec.min.clone())),
                        ir::eq(o.clone(), ir::lit_int(-1)),
                    );
                    let safe_d = ir::ite(is_min_neg1.clone(), ir::lit_int(1), o);
                    let normal = if is_div {
                        ir::div(expr.clone(), safe_d)
                    } else {
                        ir::mod_op(expr.clone(), safe_d)
                    };
                    let ov_val = if is_div {
                        ir::lit_int(spec.min.clone())
                    } else {
                        ir::lit_int(0)
                    };
                    ir::ite(is_min_neg1, ov_val, normal)
                } else if is_div {
                    ir::div(expr.clone(), o)
                } else {
                    ir::mod_op(expr.clone(), o)
                };
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "wrapping_neg") if emc.args.is_empty() => {
                let res = if spec.signed {
                    let min_e = ir::lit_int(spec.min.clone());
                    ir::ite(ir::eq(expr.clone(), min_e.clone()), min_e, ir::neg(expr.clone()))
                } else {
                    let width: BigInt = (&spec.max - &spec.min) + 1;
                    ir::ite(
                        ir::eq(expr.clone(), ir::lit_int(0)),
                        ir::lit_int(0),
                        ir::sub(ir::lit_int(width), expr.clone()),
                    )
                };
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "wrapping_abs") if spec.signed && emc.args.is_empty() => {
                let min_e = ir::lit_int(spec.min.clone());
                let res = ir::ite(
                    ir::eq(expr.clone(), min_e.clone()),
                    min_e,
                    ir::ite(
                        ir::lt(expr.clone(), ir::lit_int(0)),
                        ir::neg(expr.clone()),
                        expr.clone(),
                    ),
                );
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "wrapping_shl" | "wrapping_shr") if emc.args.len() == 1 => {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(IntSpec::from_name("u32").unwrap())),
                )?;
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if ospec.name != "u32" {
                    return Err(self.unsup(emc.span(), format!("`.{method}()` expects a `u32` shift count")));
                }
                let masked = ir::mod_op(o, ir::lit_int(spec.bits));
                let res = if method == "wrapping_shl" {
                    ir::bit_shl(spec.bits, spec.signed, expr.clone(), masked)
                } else {
                    ir::bit_shr(spec.bits, spec.signed, expr.clone(), masked)
                };
                Ok(SVal::Int {
                    expr: res,
                    spec: spec.unwrapped(),
                })
            }
            (SVal::Int { expr, spec }, "abs_diff") if emc.args.len() == 1 => {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if spec.name != ospec.name {
                    return Err(self.unsup(emc.span(), "mismatched integer types in `.abs_diff()`"));
                }
                let unsigned_name = match spec.name {
                    "i8" | "u8" => "u8",
                    "i16" | "u16" => "u16",
                    "i32" | "u32" => "u32",
                    "i64" | "u64" => "u64",
                    "i128" | "u128" => "u128",
                    "isize" | "usize" => "usize",
                    _ => unreachable!(),
                };
                let res = ir::ite(
                    ir::le(o.clone(), expr.clone()),
                    ir::sub(expr.clone(), o.clone()),
                    ir::sub(o, expr.clone()),
                );
                Ok(SVal::Int {
                    expr: res,
                    spec: IntSpec::from_name(unsigned_name).unwrap(),
                })
            }
            (
                SVal::Int { expr, spec },
                "checked_add" | "checked_sub" | "checked_mul" | "checked_div" | "checked_rem",
            ) if emc.args.len() == 1 => {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(spec.unwrapped())),
                )?;
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if spec.name != ospec.name {
                    return Err(self.unsup(emc.span(), format!("mismatched integer types in `.{method}()`")));
                }
                let (is_some, val_expr) = match method.as_str() {
                    "checked_add" => {
                        let r = ir::add(expr.clone(), o);
                        (ir::in_int_range(r.clone(), spec.min.clone(), spec.max.clone()), r)
                    }
                    "checked_sub" => {
                        let r = ir::sub(expr.clone(), o);
                        (ir::in_int_range(r.clone(), spec.min.clone(), spec.max.clone()), r)
                    }
                    "checked_mul" => {
                        let r = ir::mul(expr.clone(), o);
                        (ir::in_int_range(r.clone(), spec.min.clone(), spec.max.clone()), r)
                    }
                    "checked_div" | "checked_rem" => {
                        let nz = ir::not(ir::eq(o.clone(), ir::lit_int(0)));
                        let ok = if spec.signed {
                            ir::and(
                                nz,
                                ir::not(ir::and(
                                    ir::eq(expr.clone(), ir::lit_int(spec.min.clone())),
                                    ir::eq(o.clone(), ir::lit_int(-1)),
                                )),
                            )
                        } else {
                            nz
                        };
                        let safe_d = ir::ite(ok.clone(), o, ir::lit_int(1));
                        let r = if method == "checked_div" {
                            ir::div(expr.clone(), safe_d)
                        } else {
                            ir::mod_op(expr.clone(), safe_d)
                        };
                        (ok, r)
                    }
                    _ => unreachable!(),
                };
                let unwrapped = spec.unwrapped();
                Ok(SVal::Option {
                    is_some,
                    inner: Box::new(SVal::Int {
                        expr: val_expr,
                        spec: unwrapped.clone(),
                    }),
                    inner_ty: RType::Int(unwrapped),
                })
            }
            (SVal::Int { expr, spec }, "checked_neg") if emc.args.is_empty() => {
                let (is_some, val_expr) = if spec.signed {
                    let ok = ir::not(ir::eq(expr.clone(), ir::lit_int(spec.min.clone())));
                    let v = ir::ite(ok.clone(), ir::neg(expr.clone()), ir::lit_int(0));
                    (ok, v)
                } else {
                    (ir::eq(expr.clone(), ir::lit_int(0)), ir::lit_int(0))
                };
                let unwrapped = spec.unwrapped();
                Ok(SVal::Option {
                    is_some,
                    inner: Box::new(SVal::Int {
                        expr: val_expr,
                        spec: unwrapped.clone(),
                    }),
                    inner_ty: RType::Int(unwrapped),
                })
            }
            (SVal::Int { expr, spec }, "checked_abs") if spec.signed && emc.args.is_empty() => {
                let ok = ir::not(ir::eq(expr.clone(), ir::lit_int(spec.min.clone())));
                let abs_e = ir::ite(
                    ir::lt(expr.clone(), ir::lit_int(0)),
                    ir::neg(expr.clone()),
                    expr.clone(),
                );
                let val_expr = ir::ite(ok.clone(), abs_e, ir::lit_int(0));
                let unwrapped = spec.unwrapped();
                Ok(SVal::Option {
                    is_some: ok,
                    inner: Box::new(SVal::Int {
                        expr: val_expr,
                        spec: unwrapped.clone(),
                    }),
                    inner_ty: RType::Int(unwrapped),
                })
            }
            (SVal::Int { expr, spec }, "checked_shl" | "checked_shr") if emc.args.len() == 1 => {
                let ov = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(IntSpec::from_name("u32").unwrap())),
                )?;
                let (o, ospec) = ov.as_int(self, emc.args[0].span())?;
                if ospec.name != "u32" {
                    return Err(self.unsup(emc.span(), format!("`.{method}()` expects a `u32` shift count")));
                }
                let ok = ir::in_int_range(
                    o.clone(),
                    BigInt::zero(),
                    BigInt::from(spec.bits.saturating_sub(1)),
                );
                let safe_k = ir::ite(ok.clone(), o, ir::lit_int(0));
                let val_expr = if method == "checked_shl" {
                    ir::bit_shl(spec.bits, spec.signed, expr.clone(), safe_k)
                } else {
                    ir::bit_shr(spec.bits, spec.signed, expr.clone(), safe_k)
                };
                let unwrapped = spec.unwrapped();
                Ok(SVal::Option {
                    is_some: ok,
                    inner: Box::new(SVal::Int {
                        expr: val_expr,
                        spec: unwrapped.clone(),
                    }),
                    inner_ty: RType::Int(unwrapped),
                })
            }
            (SVal::Option { is_some, inner, inner_ty }, "copied" | "cloned")
                if emc.args.is_empty() =>
            {
                if method == "cloned" && !self.sval_has_identity_clone(inner) {
                    return Err(self.unsup(
                        emc.span(),
                        "`.cloned()` requires every nested struct/enum payload to use `#[derive(Clone)]`",
                    ));
                }
                Ok(SVal::Option {
                    is_some: is_some.clone(),
                    inner: inner.clone(),
                    inner_ty: inner_ty.clone(),
                })
            }
            (SVal::Option { is_some, .. }, "is_some") if emc.args.is_empty() => {
                Ok(SVal::Bool(is_some.clone()))
            }
            (SVal::Option { is_some, .. }, "is_none") if emc.args.is_empty() => {
                Ok(SVal::Bool(ir::not(is_some.clone())))
            }
            (SVal::Option { is_some, inner, .. }, "unwrap") if emc.args.is_empty() => {
                self.push_obligation(
                    ObligationKind::Nothrow,
                    guard.clone(),
                    is_some.clone(),
                    emc.span(),
                    text,
                    None,
                );
                Ok((**inner).clone())
            }
            (SVal::Option { is_some, inner, inner_ty }, "unwrap_or") if emc.args.len() == 1 => {
                let default = self.eval_expr(&emc.args[0], frame, guard, Some(inner_ty))?;
                merge_sval(is_some, inner, &default)
                    .ok_or_else(|| self.unsup(emc.span(), "incompatible types in `unwrap_or`"))
            }
            (SVal::Option { is_some, inner, inner_ty }, "unwrap_or_else") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`unwrap_or_else` expects a closure"));
                };
                let none_cond = ir::not(is_some.clone());
                let default = self.eval_combinator_closure(
                    cl,
                    None,
                    &none_cond,
                    frame,
                    guard,
                    Some(inner_ty),
                )?;
                merge_sval(is_some, inner, &default)
                    .ok_or_else(|| self.unsup(emc.span(), "incompatible types in `unwrap_or_else`"))
            }
            (SVal::Option { is_some, inner, .. }, "map") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`Option::map` expects a closure"));
                };
                let mapped =
                    self.eval_combinator_closure(cl, Some((**inner).clone()), is_some, frame, guard, None)?;
                let out_ty = mapped.rtype();
                Ok(SVal::Option {
                    is_some: is_some.clone(),
                    inner: Box::new(mapped),
                    inner_ty: out_ty,
                })
            }
            (SVal::Option { is_some, inner, .. }, "and_then") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`Option::and_then` expects a closure"));
                };
                let mapped =
                    self.eval_combinator_closure(cl, Some((**inner).clone()), is_some, frame, guard, None)?;
                let SVal::Option {
                    is_some: b_some,
                    inner: b_inner,
                    inner_ty: b_ty,
                } = mapped
                else {
                    return Err(self.unsup(cl.span(), "`Option::and_then` closure must return `Option<U>`"));
                };
                Ok(SVal::Option {
                    is_some: ir::and(is_some.clone(), b_some),
                    inner: b_inner,
                    inner_ty: b_ty,
                })
            }
            (SVal::Option { is_some, inner, inner_ty }, "filter") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`Option::filter` expects a closure"));
                };
                let pred_v = self.eval_combinator_closure(
                    cl,
                    Some((**inner).clone()),
                    is_some,
                    frame,
                    guard,
                    Some(&RType::Bool),
                )?;
                let pred = pred_v.as_bool(self, cl.span())?;
                Ok(SVal::Option {
                    is_some: ir::and(is_some.clone(), pred),
                    inner: inner.clone(),
                    inner_ty: inner_ty.clone(),
                })
            }
            (SVal::Option { is_some, inner, inner_ty }, "ok_or") if emc.args.len() == 1 => {
                let err_val = self.eval_expr(&emc.args[0], frame, guard, None)?;
                let err_ty = err_val.rtype();
                Ok(SVal::Result {
                    is_ok: is_some.clone(),
                    ok_val: inner.clone(),
                    err_val: Box::new(err_val),
                    ok_ty: inner_ty.clone(),
                    err_ty,
                })
            }
            (SVal::Option { is_some, inner, inner_ty }, "ok_or_else") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`ok_or_else` expects a closure"));
                };
                let none_cond = ir::not(is_some.clone());
                let err_val =
                    self.eval_combinator_closure(cl, None, &none_cond, frame, guard, None)?;
                let err_ty = err_val.rtype();
                Ok(SVal::Result {
                    is_ok: is_some.clone(),
                    ok_val: inner.clone(),
                    err_val: Box::new(err_val),
                    ok_ty: inner_ty.clone(),
                    err_ty,
                })
            }
            (SVal::Result { is_ok, .. }, "is_ok") if emc.args.is_empty() => {
                Ok(SVal::Bool(is_ok.clone()))
            }
            (SVal::Result { is_ok, .. }, "is_err") if emc.args.is_empty() => {
                Ok(SVal::Bool(ir::not(is_ok.clone())))
            }
            (SVal::Result { is_ok, ok_val, ok_ty, .. }, "ok") if emc.args.is_empty() => {
                Ok(SVal::Option {
                    is_some: is_ok.clone(),
                    inner: ok_val.clone(),
                    inner_ty: ok_ty.clone(),
                })
            }
            (SVal::Result { is_ok, err_val, err_ty, .. }, "err") if emc.args.is_empty() => {
                Ok(SVal::Option {
                    is_some: ir::not(is_ok.clone()),
                    inner: err_val.clone(),
                    inner_ty: err_ty.clone(),
                })
            }
            (SVal::Result { is_ok, ok_val, .. }, "unwrap") if emc.args.is_empty() => {
                self.push_obligation(
                    ObligationKind::Nothrow,
                    guard.clone(),
                    is_ok.clone(),
                    emc.span(),
                    text,
                    None,
                );
                Ok((**ok_val).clone())
            }
            (SVal::Result { is_ok, err_val, .. }, "unwrap_err") if emc.args.is_empty() => {
                self.push_obligation(
                    ObligationKind::Nothrow,
                    guard.clone(),
                    ir::not(is_ok.clone()),
                    emc.span(),
                    text,
                    None,
                );
                Ok((**err_val).clone())
            }
            (SVal::Result { is_ok, ok_val, ok_ty, .. }, "unwrap_or") if emc.args.len() == 1 => {
                let default = self.eval_expr(&emc.args[0], frame, guard, Some(ok_ty))?;
                merge_sval(is_ok, ok_val, &default)
                    .ok_or_else(|| self.unsup(emc.span(), "incompatible types in `unwrap_or`"))
            }
            (SVal::Result { is_ok, ok_val, err_val, ok_ty, .. }, "unwrap_or_else")
                if emc.args.len() == 1 =>
            {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`unwrap_or_else` expects a closure"));
                };
                let err_cond = ir::not(is_ok.clone());
                let default = self.eval_combinator_closure(
                    cl,
                    Some((**err_val).clone()),
                    &err_cond,
                    frame,
                    guard,
                    Some(ok_ty),
                )?;
                merge_sval(is_ok, ok_val, &default)
                    .ok_or_else(|| self.unsup(emc.span(), "incompatible types in `unwrap_or_else`"))
            }
            (SVal::Result { is_ok, ok_val, err_val, err_ty, .. }, "map")
                if emc.args.len() == 1 =>
            {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`Result::map` expects a closure"));
                };
                let mapped =
                    self.eval_combinator_closure(cl, Some((**ok_val).clone()), is_ok, frame, guard, None)?;
                let new_ok_ty = mapped.rtype();
                Ok(SVal::Result {
                    is_ok: is_ok.clone(),
                    ok_val: Box::new(mapped),
                    err_val: err_val.clone(),
                    ok_ty: new_ok_ty,
                    err_ty: err_ty.clone(),
                })
            }
            (SVal::Result { is_ok, ok_val, err_val, ok_ty, .. }, "map_err")
                if emc.args.len() == 1 =>
            {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`Result::map_err` expects a closure"));
                };
                let err_cond = ir::not(is_ok.clone());
                let mapped = self.eval_combinator_closure(
                    cl,
                    Some((**err_val).clone()),
                    &err_cond,
                    frame,
                    guard,
                    None,
                )?;
                let new_err_ty = mapped.rtype();
                Ok(SVal::Result {
                    is_ok: is_ok.clone(),
                    ok_val: ok_val.clone(),
                    err_val: Box::new(mapped),
                    ok_ty: ok_ty.clone(),
                    err_ty: new_err_ty,
                })
            }
            (SVal::Result { is_ok, ok_val, err_val, err_ty, .. }, "and_then")
                if emc.args.len() == 1 =>
            {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`Result::and_then` expects a closure"));
                };
                let mapped =
                    self.eval_combinator_closure(cl, Some((**ok_val).clone()), is_ok, frame, guard, None)?;
                let SVal::Result {
                    is_ok: b_ok,
                    ok_val: b_ok_val,
                    err_val: b_err_val,
                    ok_ty: b_ok_ty,
                    ..
                } = mapped
                else {
                    return Err(self.unsup(cl.span(), "`Result::and_then` closure must return `Result<U, E>`"));
                };
                let merged_err = if b_ok.is_true() {
                    (**err_val).clone()
                } else {
                    merge_sval(is_ok, &b_err_val, err_val).ok_or_else(|| {
                        self.unsup(cl.span(), "mismatched error types in `Result::and_then`")
                    })?
                };
                Ok(SVal::Result {
                    is_ok: ir::and(is_ok.clone(), b_ok),
                    ok_val: b_ok_val,
                    err_val: Box::new(merged_err),
                    ok_ty: b_ok_ty,
                    err_ty: err_ty.clone(),
                })
            }
            (SVal::List { expr, .. }, "len") if emc.args.is_empty() => Ok(SVal::Int {
                expr: ir::list_len(expr.clone()),
                spec: IntSpec::from_name("usize").unwrap(),
            }),
            (SVal::List { expr, .. }, "is_empty") if emc.args.is_empty() => Ok(SVal::Bool(
                ir::eq(ir::list_len(expr.clone()), ir::lit_int(0)),
            )),
            (SVal::List { expr, elem_ty }, "contains") if emc.args.len() == 1 => {
                let needle = self.eval_expr(&emc.args[0], frame, guard, Some(elem_ty))?;
                let ne = needle
                    .as_ir_expr()
                    .ok_or_else(|| self.unsup(emc.args[0].span(), "unsupported `.contains()` argument"))?;
                Ok(SVal::Bool(ir::list_elem(expr.clone(), ne)))
            }
            (SVal::List { expr, elem_ty }, "get") if emc.args.len() == 1 => {
                let idx_v = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(IntSpec::from_name("usize").unwrap())),
                )?;
                let (idx_e, _) = idx_v.as_int(self, emc.args[0].span())?;
                let items = list_literal_items(expr)
                    .ok_or_else(|| self.unsup(emc.span(), "`.get(i)` is only supported on fixed-length arrays/lists"))?;
                if items.len() > 64 {
                    return Err(self.unsup(emc.span(), "symbolic indexing supports up to 64 elements"));
                }
                let in_bounds = ir::and(
                    ir::le(ir::lit_int(0), idx_e.clone()),
                    ir::lt(idx_e.clone(), ir::lit_int(items.len() as u64)),
                );
                let val_expr = select_list_item(items, &idx_e, elem_ty)
                    .ok_or_else(|| self.unsup(emc.span(), "unsupported element type in `.get(i)`"))?;
                let inner = SVal::from_ir_expr(val_expr, elem_ty)
                    .ok_or_else(|| self.unsup(emc.span(), "unsupported element type in `.get(i)`"))?;
                Ok(SVal::Option {
                    is_some: in_bounds,
                    inner: Box::new(inner),
                    inner_ty: elem_ty.clone(),
                })
            }
            (SVal::List { expr, elem_ty }, "first") if emc.args.is_empty() => {
                let head = SVal::from_ir_expr(ir::list_head(expr.clone()), elem_ty)
                    .ok_or_else(|| self.unsup(emc.span(), "unsupported `.first()` element type"))?;
                let non_empty = ir::lt(ir::lit_int(0), ir::list_len(expr.clone()));
                Ok(SVal::Option {
                    is_some: non_empty,
                    inner: Box::new(head),
                    inner_ty: elem_ty.clone(),
                })
            }
            (SVal::List { expr, elem_ty }, "iter" | "into_iter") if emc.args.is_empty() => {
                Ok(SVal::Iter {
                    expr: expr.clone(),
                    elem_ty: elem_ty.clone(),
                })
            }
            (SVal::List { expr, elem_ty }, "as_slice" | "to_vec") if emc.args.is_empty() => {
                Ok(SVal::List {
                    expr: expr.clone(),
                    elem_ty: elem_ty.clone(),
                })
            }
            (SVal::List { expr, elem_ty }, "push") if emc.args.len() == 1 => {
                let target = self
                    .parse_place_target(&emc.receiver, frame, true)
                    .ok_or_else(|| {
                        self.unsup(emc.span(), "`.push()` is only supported on local `Vec` variables or struct fields")
                    })?;
                let item = self.eval_expr(&emc.args[0], frame, guard, Some(elem_ty))?;
                let item_e = item
                    .as_ir_expr()
                    .ok_or_else(|| self.unsup(emc.args[0].span(), "unsupported `.push()` element"))?;
                let list_ty = expr.ty();
                let next = ir::list_concat(expr.clone(), ir::list_lit(list_ty, vec![item_e]));
                self.write_assign_target(
                    &target,
                    SVal::List {
                        expr: next,
                        elem_ty: elem_ty.clone(),
                    },
                    frame,
                    emc.span(),
                )?;
                Ok(SVal::Unit)
            }
            (SVal::List { expr, elem_ty }, "reverse") if emc.args.is_empty() => {
                let target = self
                    .parse_place_target(&emc.receiver, frame, true)
                    .ok_or_else(|| {
                        self.unsup(emc.span(), "`.reverse()` is only supported on local `Vec` variables or struct fields")
                    })?;
                self.write_assign_target(
                    &target,
                    SVal::List {
                        expr: ir::list_reverse(expr.clone()),
                        elem_ty: elem_ty.clone(),
                    },
                    frame,
                    emc.span(),
                )?;
                Ok(SVal::Unit)
            }
            (SVal::FixedList { len, .. }, "len") if emc.args.is_empty() => Ok(SVal::Int {
                expr: len.clone(),
                spec: IntSpec::from_name("usize").unwrap(),
            }),
            (SVal::FixedList { len, .. }, "is_empty") if emc.args.is_empty() => Ok(SVal::Bool(
                ir::eq(len.clone(), ir::lit_int(0)),
            )),
            (SVal::FixedList { len, elems, elem_ty }, "contains") if emc.args.len() == 1 => {
                let needle = self.eval_expr(&emc.args[0], frame, guard, Some(elem_ty))?;
                let mut hit = ir::false_expr();
                for (i, el) in elems.iter().enumerate() {
                    let in_len = ir::lt(ir::lit_int(i as u64), len.clone());
                    let eq = eq_sval(el, &needle, self.index).ok_or_else(|| {
                        self.unsup(emc.span(), "unsupported `.contains()` element comparison")
                    })?;
                    hit = ir::or(hit, ir::and(in_len, eq));
                }
                Ok(SVal::Bool(hit))
            }
            (SVal::FixedList { len, elems, elem_ty }, "get") if emc.args.len() == 1 => {
                let idx_v = self.eval_expr(
                    &emc.args[0],
                    frame,
                    guard,
                    Some(&RType::Int(IntSpec::from_name("usize").unwrap())),
                )?;
                let (idx_e, _) = idx_v.as_int(self, emc.args[0].span())?;
                let in_bounds = ir::and(
                    ir::le(ir::lit_int(0), idx_e.clone()),
                    ir::lt(idx_e.clone(), len.clone()),
                );
                let mut selected = default_sval(elem_ty, self.index)
                    .ok_or_else(|| self.unsup(emc.span(), "unsupported element type in `.get(i)`"))?;
                for (i, el) in elems.iter().enumerate().rev() {
                    let is_i = ir::eq(idx_e.clone(), ir::lit_int(i as u64));
                    selected = merge_sval(&is_i, el, &selected)
                        .ok_or_else(|| self.unsup(emc.span(), "cannot select element in `.get(i)`"))?;
                }
                Ok(SVal::Option {
                    is_some: in_bounds,
                    inner: Box::new(selected),
                    inner_ty: elem_ty.clone(),
                })
            }
            (SVal::FixedList { len, elems, elem_ty }, "first") if emc.args.is_empty() => {
                let non_empty = ir::lt(ir::lit_int(0), len.clone());
                let head = if let Some(first) = elems.first() {
                    first.clone()
                } else {
                    default_sval(elem_ty, self.index)
                        .ok_or_else(|| self.unsup(emc.span(), "unsupported `.first()` element type"))?
                };
                Ok(SVal::Option {
                    is_some: non_empty,
                    inner: Box::new(head),
                    inner_ty: elem_ty.clone(),
                })
            }
            (SVal::FixedList { len, elems, elem_ty }, "iter" | "into_iter")
                if emc.args.is_empty() =>
            {
                Ok(SVal::FixedIter {
                    offset: ir::lit_int(0),
                    len: len.clone(),
                    elems: elems.clone(),
                    elem_ty: elem_ty.clone(),
                    maps: Vec::new(),
                })
            }
            (SVal::FixedList { len, elems, elem_ty }, "as_slice" | "to_vec")
                if emc.args.is_empty() =>
            {
                if method == "to_vec" && !elems.iter().all(|e| self.sval_has_identity_clone(e)) {
                    return Err(self.unsup(
                        emc.span(),
                        "`.to_vec()` requires elements with `#[derive(Clone)]`",
                    ));
                }
                Ok(SVal::FixedList {
                    len: len.clone(),
                    elems: elems.clone(),
                    elem_ty: elem_ty.clone(),
                })
            }
            (SVal::FixedList { len, elems, elem_ty }, "push") if emc.args.len() == 1 => {
                let target = self
                    .parse_place_target(&emc.receiver, frame, true)
                    .ok_or_else(|| {
                        self.unsup(emc.span(), "`.push()` is only supported on local `Vec` variables or struct fields")
                    })?;
                if elems.len() >= 64 {
                    return Err(self.unsup(emc.span(), "non-scalar `Vec` supports up to 64 elements"));
                }
                let item = self.eval_expr(&emc.args[0], frame, guard, Some(elem_ty))?;
                if !types_compatible(&item.rtype(), elem_ty) {
                    return Err(self.unsup(emc.args[0].span(), "mismatched `.push()` element type"));
                }
                let mut next_elems = elems.clone();
                let is_exact_len = matches!(
                    len.as_lit(),
                    Some(Scalar::Int(n)) if *n == BigInt::from(elems.len())
                );
                if !is_exact_len {
                    for (i, slot) in next_elems.iter_mut().enumerate() {
                        let at_i = ir::eq(len.clone(), ir::lit_int(i as u64));
                        *slot = merge_sval(&at_i, &item, slot)
                            .ok_or_else(|| self.unsup(emc.span(), "cannot merge `.push()` element"))?;
                    }
                }
                next_elems.push(item);
                let next_len = ir::add(len.clone(), ir::lit_int(1));
                self.write_assign_target(
                    &target,
                    SVal::FixedList {
                        len: next_len,
                        elems: next_elems,
                        elem_ty: elem_ty.clone(),
                    },
                    frame,
                    emc.span(),
                )?;
                Ok(SVal::Unit)
            }
            (SVal::FixedList { len, elems, elem_ty }, "reverse") if emc.args.is_empty() => {
                let is_exact_len = matches!(
                    len.as_lit(),
                    Some(Scalar::Int(n)) if *n == BigInt::from(elems.len())
                );
                if !is_exact_len {
                    return Err(self.unsup(
                        emc.span(),
                        "`.reverse()` on variable-length non-scalar `Vec` is not supported",
                    ));
                }
                let target = self
                    .parse_place_target(&emc.receiver, frame, true)
                    .ok_or_else(|| {
                        self.unsup(emc.span(), "`.reverse()` is only supported on local `Vec` variables or struct fields")
                    })?;
                let mut rev = elems.clone();
                rev.reverse();
                self.write_assign_target(
                    &target,
                    SVal::FixedList {
                        len: len.clone(),
                        elems: rev,
                        elem_ty: elem_ty.clone(),
                    },
                    frame,
                    emc.span(),
                )?;
                Ok(SVal::Unit)
            }
            (SVal::FixedIter { offset, len, elems, elem_ty, maps }, "copied" | "cloned")
                if emc.args.is_empty() =>
            {
                if method == "cloned" {
                    if maps.is_empty() {
                        if !elems.iter().all(|e| self.sval_has_identity_clone(e)) {
                            return Err(self.unsup(
                                emc.span(),
                                "`.cloned()` requires elements with `#[derive(Clone)]`",
                            ));
                        }
                    } else {
                        let probed = self.probe_fixed_iter_output(elem_ty, maps, frame, emc.span())?;
                        if !self.sval_has_identity_clone(&probed) {
                            return Err(self.unsup(
                                emc.span(),
                                "`.cloned()` requires elements with `#[derive(Clone)]`",
                            ));
                        }
                    }
                }
                Ok(SVal::FixedIter {
                    offset: offset.clone(),
                    len: len.clone(),
                    elems: elems.clone(),
                    elem_ty: elem_ty.clone(),
                    maps: maps.clone(),
                })
            }
            (SVal::FixedIter { offset, len, elems, elem_ty, maps }, "rev") if emc.args.is_empty() => {
                let exact_bounds = match (offset.as_lit(), len.as_lit()) {
                    (Some(Scalar::Int(o)), Some(Scalar::Int(l))) => {
                        match (o.to_usize(), l.to_usize()) {
                            (Some(ou), Some(lu)) if ou <= lu && lu <= elems.len() => Some((ou, lu)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let Some((ou, lu)) = exact_bounds else {
                    return Err(self.unsup(
                        emc.span(),
                        "`.rev()` on variable-length non-scalar iterator is not supported",
                    ));
                };
                let mut rev = elems[ou..lu].to_vec();
                rev.reverse();
                Ok(SVal::FixedIter {
                    offset: ir::lit_int(0),
                    len: ir::lit_int(rev.len() as u64),
                    elems: rev,
                    elem_ty: elem_ty.clone(),
                    maps: maps.clone(),
                })
            }
            (SVal::FixedIter { offset, len, elems, elem_ty, maps }, "collect") if emc.args.is_empty() => {
                let turbo_elem_ty = emc.turbofish.as_ref().and_then(|tf| {
                    let GenericArgument::Type(ty) = tf.args.first()? else {
                        return None;
                    };
                    match frame.resolve_type(self.index, ty).ok()? {
                        RType::List(inner) => Some(*inner),
                        _ => None,
                    }
                });
                let collect_hint = turbo_elem_ty.or_else(|| match expected {
                    Some(RType::List(inner)) => Some((**inner).clone()),
                    _ => None,
                });

                let mut mapped = Vec::with_capacity(elems.len());
                let mut cur_maps = maps.clone();
                let mut out_ty: Option<RType> = collect_hint.clone();
                for (i, el) in elems.iter().enumerate() {
                    let in_range = ir::and(
                        ir::le(offset.clone(), ir::lit_int(i as u64)),
                        ir::lt(ir::lit_int(i as u64), len.clone()),
                    );
                    if in_range.is_false() {
                        if let Some(ref ty) = out_ty
                            && let Some(def) = default_sval(ty, self.index)
                        {
                            mapped.push(def);
                        } else if cur_maps.is_empty() {
                            mapped.push(el.clone());
                        } else {
                            let probed =
                                self.probe_fixed_iter_output(elem_ty, &cur_maps, frame, emc.span())?;
                            out_ty = Some(probed.rtype());
                            mapped.push(probed);
                        }
                        continue;
                    }
                    let v = self.apply_deferred_maps(
                        el.clone(),
                        &mut cur_maps,
                        &in_range,
                        frame,
                        guard,
                        out_ty.as_ref(),
                    )?;
                    if out_ty.is_none() {
                        out_ty = Some(v.rtype());
                    }
                    mapped.push(v);
                }

                let out_elem_ty = if let Some(ty) = out_ty {
                    ty
                } else if cur_maps.is_empty() {
                    elem_ty.clone()
                } else {
                    self.probe_fixed_iter_output(elem_ty, &cur_maps, frame, emc.span())?
                        .rtype()
                };

                // Keep scalar results interoperable with ordinary `SVal::List` values.
                if let Some(list_expr) =
                    fixed_list_to_scalar_ir(offset, len, &mapped, &out_elem_ty)
                {
                    return Ok(SVal::List {
                        expr: list_expr,
                        elem_ty: out_elem_ty,
                    });
                }

                if let Some(Scalar::Int(o)) = offset.as_lit()
                    && let Some(ou) = o.to_usize()
                    && ou <= mapped.len()
                {
                    let rem_elems = mapped[ou..].to_vec();
                    let rem_len = if ou == 0 {
                        len.clone()
                    } else {
                        ir::ite(
                            ir::lt(offset.clone(), len.clone()),
                            ir::sub(len.clone(), offset.clone()),
                            ir::lit_int(0),
                        )
                    };
                    return Ok(SVal::FixedList {
                        len: rem_len,
                        elems: rem_elems,
                        elem_ty: out_elem_ty,
                    });
                }
                Err(self.unsup(
                    emc.span(),
                    "collecting a non-scalar iterator after symbolic partial consumption is not supported",
                ))
            }
            (SVal::FixedIter { offset, len, elems, maps, .. }, "count") if emc.args.is_empty() => {
                if !maps.is_empty() {
                    let mut cur_maps = maps.clone();
                    for (i, el) in elems.iter().enumerate() {
                        let in_range = ir::and(
                            ir::le(offset.clone(), ir::lit_int(i as u64)),
                            ir::lt(ir::lit_int(i as u64), len.clone()),
                        );
                        if ir::and(guard.clone(), in_range.clone()).is_false() {
                            continue;
                        }
                        let _ = self.apply_deferred_maps(
                            el.clone(),
                            &mut cur_maps,
                            &in_range,
                            frame,
                            guard,
                            None,
                        )?;
                    }
                }
                let rem = if matches!(offset.as_lit(), Some(Scalar::Int(o)) if o.is_zero()) {
                    len.clone()
                } else {
                    ir::ite(
                        ir::lt(offset.clone(), len.clone()),
                        ir::sub(len.clone(), offset.clone()),
                        ir::lit_int(0),
                    )
                };
                Ok(SVal::Int {
                    expr: rem,
                    spec: IntSpec::from_name("usize").unwrap(),
                })
            }
            (SVal::FixedIter { offset, len, elems, elem_ty, maps }, "all") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`.all()` expects a closure"));
                };
                let recv_target =
                    self.parse_place_target(strip_mut_ref(&emc.receiver), frame, true);
                if recv_target.is_none() && !is_fresh_iter_expr(&emc.receiver) {
                    return Err(self.unsup(
                        emc.span(),
                        "calling `.all()` on a non-local iterator place is not supported",
                    ));
                }
                let mut running = ir::true_expr();
                let mut next_offset = len.clone();
                let mut cur_maps = maps.clone();
                for (i, el) in elems.iter().enumerate() {
                    let in_range = ir::and(
                        ir::le(offset.clone(), ir::lit_int(i as u64)),
                        ir::lt(ir::lit_int(i as u64), len.clone()),
                    );
                    let cond_i = ir::and(running.clone(), in_range.clone());
                    if ir::and(guard.clone(), cond_i.clone()).is_false() {
                        continue;
                    }
                    let mapped_el = self.apply_deferred_maps(
                        el.clone(),
                        &mut cur_maps,
                        &cond_i,
                        frame,
                        guard,
                        None,
                    )?;
                    let v = self.eval_combinator_closure(
                        cl,
                        Some(mapped_el),
                        &cond_i,
                        frame,
                        guard,
                        Some(&RType::Bool),
                    )?;
                    let pred_i = v.as_bool(self, cl.span())?;
                    let fail_i = ir::and(cond_i, ir::not(pred_i.clone()));
                    if !fail_i.is_false() {
                        next_offset =
                            ir::ite(fail_i, ir::lit_int((i + 1) as u64), next_offset);
                    }
                    running = ir::and(running, ir::or(ir::not(in_range), pred_i));
                }
                if let Some(target) = recv_target {
                    self.write_assign_target(
                        &target,
                        SVal::FixedIter {
                            offset: next_offset,
                            len: len.clone(),
                            elems: elems.clone(),
                            elem_ty: elem_ty.clone(),
                            maps: cur_maps,
                        },
                        frame,
                        emc.span(),
                    )?;
                }
                Ok(SVal::Bool(running))
            }
            (SVal::FixedIter { offset, len, elems, elem_ty, maps }, "any") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`.any()` expects a closure"));
                };
                let recv_target =
                    self.parse_place_target(strip_mut_ref(&emc.receiver), frame, true);
                if recv_target.is_none() && !is_fresh_iter_expr(&emc.receiver) {
                    return Err(self.unsup(
                        emc.span(),
                        "calling `.any()` on a non-local iterator place is not supported",
                    ));
                }
                let mut found = ir::false_expr();
                let mut next_offset = len.clone();
                let mut cur_maps = maps.clone();
                for (i, el) in elems.iter().enumerate() {
                    let in_range = ir::and(
                        ir::le(offset.clone(), ir::lit_int(i as u64)),
                        ir::lt(ir::lit_int(i as u64), len.clone()),
                    );
                    let cond_i = ir::and(ir::not(found.clone()), in_range.clone());
                    if ir::and(guard.clone(), cond_i.clone()).is_false() {
                        continue;
                    }
                    let mapped_el = self.apply_deferred_maps(
                        el.clone(),
                        &mut cur_maps,
                        &cond_i,
                        frame,
                        guard,
                        None,
                    )?;
                    let v = self.eval_combinator_closure(
                        cl,
                        Some(mapped_el),
                        &cond_i,
                        frame,
                        guard,
                        Some(&RType::Bool),
                    )?;
                    let pred_i = v.as_bool(self, cl.span())?;
                    let hit_i = ir::and(cond_i, pred_i);
                    if !hit_i.is_false() {
                        next_offset =
                            ir::ite(hit_i.clone(), ir::lit_int((i + 1) as u64), next_offset);
                        found = ir::or(found, hit_i);
                    }
                }
                if let Some(target) = recv_target {
                    self.write_assign_target(
                        &target,
                        SVal::FixedIter {
                            offset: next_offset,
                            len: len.clone(),
                            elems: elems.clone(),
                            elem_ty: elem_ty.clone(),
                            maps: cur_maps,
                        },
                        frame,
                        emc.span(),
                    )?;
                }
                Ok(SVal::Bool(found))
            }
            (SVal::FixedIter { offset, len, elems, elem_ty, maps }, "find") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`.find()` expects a closure"));
                };
                let recv_target =
                    self.parse_place_target(strip_mut_ref(&emc.receiver), frame, true);
                if recv_target.is_none() && !is_fresh_iter_expr(&emc.receiver) {
                    return Err(self.unsup(
                        emc.span(),
                        "calling `.find()` on a non-local iterator place is not supported",
                    ));
                }
                let out_elem_ty = if maps.is_empty() {
                    elem_ty.clone()
                } else {
                    self.probe_fixed_iter_output(elem_ty, maps, frame, emc.span())?
                        .rtype()
                };
                let mut found = ir::false_expr();
                let mut found_val = default_sval(&out_elem_ty, self.index)
                    .ok_or_else(|| self.unsup(emc.span(), "unsupported element type in `.find()`"))?;
                let mut next_offset = len.clone();
                let mut cur_maps = maps.clone();
                for (i, el) in elems.iter().enumerate() {
                    let in_range = ir::and(
                        ir::le(offset.clone(), ir::lit_int(i as u64)),
                        ir::lt(ir::lit_int(i as u64), len.clone()),
                    );
                    let cond_i = ir::and(ir::not(found.clone()), in_range);
                    if ir::and(guard.clone(), cond_i.clone()).is_false() {
                        continue;
                    }
                    let mapped_el = self.apply_deferred_maps(
                        el.clone(),
                        &mut cur_maps,
                        &cond_i,
                        frame,
                        guard,
                        Some(&out_elem_ty),
                    )?;
                    let v = self.eval_combinator_closure(
                        cl,
                        Some(mapped_el.clone()),
                        &cond_i,
                        frame,
                        guard,
                        Some(&RType::Bool),
                    )?;
                    let pred_i = v.as_bool(self, cl.span())?;
                    let hit_i = ir::and(cond_i, pred_i);
                    if !hit_i.is_false() {
                        found_val = merge_sval(&hit_i, &mapped_el, &found_val)
                            .ok_or_else(|| self.unsup(emc.span(), "cannot merge `.find()` element"))?;
                        next_offset =
                            ir::ite(hit_i.clone(), ir::lit_int((i + 1) as u64), next_offset);
                        found = ir::or(found, hit_i);
                    }
                }
                if let Some(target) = recv_target {
                    self.write_assign_target(
                        &target,
                        SVal::FixedIter {
                            offset: next_offset,
                            len: len.clone(),
                            elems: elems.clone(),
                            elem_ty: elem_ty.clone(),
                            maps: cur_maps,
                        },
                        frame,
                        emc.span(),
                    )?;
                }
                Ok(SVal::Option {
                    is_some: found,
                    inner: Box::new(found_val),
                    inner_ty: out_elem_ty,
                })
            }
            (SVal::FixedIter { offset, len, elems, elem_ty, maps }, "map") if emc.args.len() == 1 => {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), "`.map()` expects a closure"));
                };
                // Defer closure execution until the iterator is actually consumed (matching Rust laziness),
                // binding lexical scope IDs at closure creation time.
                let mut next_maps = maps.clone();
                let id = NEXT_BIND_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                next_maps.push(DeferredMap {
                    id,
                    closure: cl.clone(),
                    captured_scopes: frame.scopes.clone(),
                    captured_local_imports: frame.local_imports.clone(),
                    move_snapshot: if cl.capture.is_some() {
                        Some(frame.vars.clone())
                    } else {
                        None
                    },
                });
                Ok(SVal::FixedIter {
                    offset: offset.clone(),
                    len: len.clone(),
                    elems: elems.clone(),
                    elem_ty: elem_ty.clone(),
                    maps: next_maps,
                })
            }
            (SVal::Iter { expr, elem_ty }, "copied" | "cloned") if emc.args.is_empty() => {
                Ok(SVal::Iter {
                    expr: expr.clone(),
                    elem_ty: elem_ty.clone(),
                })
            }
            (SVal::Iter { expr, elem_ty }, "rev") if emc.args.is_empty() => Ok(SVal::Iter {
                expr: ir::list_reverse(expr.clone()),
                elem_ty: elem_ty.clone(),
            }),
            (SVal::Iter { expr, elem_ty }, "collect") if emc.args.is_empty() => Ok(SVal::List {
                expr: expr.clone(),
                elem_ty: elem_ty.clone(),
            }),
            (SVal::Iter { expr, .. }, "count") if emc.args.is_empty() => Ok(SVal::Int {
                expr: ir::list_len(expr.clone()),
                spec: IntSpec::from_name("usize").unwrap(),
            }),
            (SVal::Iter { expr, elem_ty }, "any" | "all" | "filter" | "map")
                if emc.args.len() == 1 =>
            {
                let SynExpr::Closure(cl) = &emc.args[0] else {
                    return Err(self.unsup(emc.args[0].span(), format!("`.{method}()` expects a closure")));
                };
                let (p_name, body_val) =
                    self.eval_unary_iter_closure(cl, elem_ty, expr, frame, guard)?;
                match method.as_str() {
                    "any" => {
                        let pred = body_val.as_bool(self, cl.span())?;
                        Ok(SVal::Bool(ir::list_any(expr.clone(), p_name, pred)))
                    }
                    "all" => {
                        let pred = body_val.as_bool(self, cl.span())?;
                        Ok(SVal::Bool(ir::list_all(expr.clone(), p_name, pred)))
                    }
                    "filter" => {
                        let pred = body_val.as_bool(self, cl.span())?;
                        Ok(SVal::Iter {
                            expr: ir::list_filter(expr.clone(), p_name, pred),
                            elem_ty: elem_ty.clone(),
                        })
                    }
                    "map" => {
                        let out_elem = body_val.rtype();
                        let out_list_ty = out_elem
                            .scalar_ir_ty()
                            .and_then(Ty::list_of)
                            .ok_or_else(|| self.unsup(cl.span(), "`.map()` must return a scalar"))?;
                        let body_e = body_val
                            .as_ir_expr()
                            .ok_or_else(|| self.unsup(cl.span(), "`.map()` must return a scalar"))?;
                        Ok(SVal::Iter {
                            expr: ir::list_map(expr.clone(), p_name, body_e, out_list_ty),
                            elem_ty: out_elem,
                        })
                    }
                    _ => unreachable!(),
                }
            }
            (SVal::Iter { expr, elem_ty }, "fold") if emc.args.len() == 2 => {
                let init_val = self.eval_expr(&emc.args[0], frame, guard, expected)?;
                let init_ty = init_val.rtype();
                let init_e = init_val
                    .as_ir_expr()
                    .ok_or_else(|| self.unsup(emc.args[0].span(), "`.fold()` accumulator must be a scalar"))?;
                let SynExpr::Closure(cl) = &emc.args[1] else {
                    return Err(self.unsup(emc.args[1].span(), "`.fold()` expects a closure"));
                };
                if cl.inputs.len() != 2 {
                    return Err(self.unsup(cl.span(), "`.fold()` closure expects 2 parameters"));
                }
                let acc_ident = closure_param_ident(&cl.inputs[0])
                    .ok_or_else(|| self.unsup(cl.inputs[0].span(), "unsupported closure parameter pattern"))?;
                let elem_ident = closure_param_ident(&cl.inputs[1])
                    .ok_or_else(|| self.unsup(cl.inputs[1].span(), "unsupported closure parameter pattern"))?;

                let acc_ir_ty = init_e.ty();
                let elem_ir_ty = elem_ty
                    .scalar_ir_ty()
                    .ok_or_else(|| self.unsup(cl.span(), "unsupported fold element type"))?;
                let (acc_vname, acc_var) = self.fresh_var("_a", acc_ir_ty);
                let (elem_vname, elem_var) = self.fresh_var("_e", elem_ir_ty);

                let acc_sval = SVal::from_ir_expr(acc_var.clone(), &init_ty)
                    .ok_or_else(|| self.unsup(cl.span(), "unsupported fold accumulator type"))?;
                let elem_sval = SVal::from_ir_expr(elem_var.clone(), elem_ty)
                    .ok_or_else(|| self.unsup(cl.span(), "unsupported fold element type"))?;

                let outer_ids = frame.outer_var_ids();
                let mut cl_frame = frame.clone();
                cl_frame.push_scope();
                cl_frame.bind_new(acc_ident, acc_sval);
                cl_frame.bind_new(elem_ident, elem_sval);
                cl_frame.returned = ir::false_expr();
                cl_frame.return_val = None;
                cl_frame.expected_ret = Some(init_ty.clone());

                let mut cl_guard = ir::and(guard.clone(), ir::list_elem(expr.clone(), elem_var.clone()));
                if let RType::Int(spec) = &init_ty {
                    let (lo, hi) = spec.effective_bounds();
                    cl_guard = ir::and(cl_guard, ir::in_int_range(acc_var.clone(), lo, hi));
                }
                if let RType::Int(spec) = elem_ty {
                    let (lo, hi) = spec.effective_bounds();
                    cl_guard = ir::and(cl_guard, ir::in_int_range(elem_var.clone(), lo, hi));
                }

                let acc_binder = Binder {
                    name: acc_vname.clone(),
                    label: "acc".into(),
                    ty: acc_ir_ty,
                    domain: None,
                    num: matches!(init_ty, RType::Int(_)),
                    range: match &init_ty {
                        RType::Int(s) => Some(s.effective_bounds()),
                        _ => None,
                    },
                };
                let elem_binder = Binder {
                    name: elem_vname.clone(),
                    label: "elem".into(),
                    ty: elem_ir_ty,
                    domain: None,
                    num: matches!(elem_ty, RType::Int(_)),
                    range: match elem_ty {
                        RType::Int(s) => Some(s.effective_bounds()),
                        _ => None,
                    },
                };
                self.extra_binders_stack.push(acc_binder);
                self.extra_binders_stack.push(elem_binder);
                let body_res = self.eval_expr(&cl.body, &mut cl_frame, &cl_guard, Some(&init_ty));
                self.extra_binders_stack.pop();
                self.extra_binders_stack.pop();
                let tail_val = body_res?;
                for id in outer_ids {
                    if let (Some(a), Some(b)) = (frame.vars.get(&id), cl_frame.vars.get(&id))
                        && !same_sval(a, b)
                    {
                        return Err(self.unsup(
                            cl.span(),
                            "mutating captured variables inside `.fold()` closure is not supported",
                        ));
                    }
                }
                let body_val = if cl_frame.returned.is_false() {
                    tail_val
                } else if let Some(rval) = cl_frame.return_val {
                    if cl_frame.returned.is_true() || matches!(tail_val, SVal::Unit | SVal::Never) {
                        rval
                    } else {
                        merge_sval(&cl_frame.returned, &rval, &tail_val)
                            .ok_or_else(|| self.unsup(cl.span(), "could not merge `.fold()` early return"))?
                    }
                } else {
                    tail_val
                };
                let body_e = body_val
                    .as_ir_expr()
                    .ok_or_else(|| self.unsup(cl.span(), "`.fold()` body must return a scalar"))?;
                let folded = ir::list_fold(expr.clone(), init_e, acc_vname, elem_vname, body_e);
                SVal::from_ir_expr(folded, &init_ty)
                    .ok_or_else(|| self.unsup(cl.span(), "unsupported fold return type"))
            }
            (SVal::Str(s), "len") if emc.args.is_empty() => Ok(SVal::Int {
                expr: ir::str_len_utf8(s.clone()),
                spec: IntSpec::from_name("usize").unwrap(),
            }),
            (SVal::Str(s), "is_empty") if emc.args.is_empty() => {
                Ok(SVal::Bool(ir::eq(s.clone(), ir::lit_str(""))))
            }
            (SVal::Str(s), "as_str" | "clone" | "to_string" | "to_owned")
                if emc.args.is_empty() =>
            {
                Ok(SVal::Str(s.clone()))
            }
            (SVal::Str(s), "push_str") if emc.args.len() == 1 => {
                let target = self
                    .parse_place_target(&emc.receiver, frame, true)
                    .ok_or_else(|| {
                        self.unsup(emc.span(), "`.push_str()` is only supported on local `String` variables or struct fields")
                    })?;
                let rhs = self.eval_expr(&emc.args[0], frame, guard, Some(&RType::Str))?;
                let re = rhs.as_str(self, emc.args[0].span())?;
                self.write_assign_target(
                    &target,
                    SVal::Str(ir::concat(s.clone(), re)),
                    frame,
                    emc.span(),
                )?;
                Ok(SVal::Unit)
            }
            (SVal::Str(s), "starts_with") if emc.args.len() == 1 => {
                let pre = self.eval_expr(&emc.args[0], frame, guard, Some(&RType::Str))?;
                let pe = pre.as_str(self, emc.args[0].span())?;
                Ok(SVal::Bool(ir::starts_with(s.clone(), pe)))
            }
            (SVal::Str(s), "ends_with") if emc.args.len() == 1 => {
                let suf = self.eval_expr(&emc.args[0], frame, guard, Some(&RType::Str))?;
                let se = suf.as_str(self, emc.args[0].span())?;
                Ok(SVal::Bool(ir::ends_with(s.clone(), se)))
            }
            (SVal::Str(s), "contains") if emc.args.len() == 1 => {
                let sub = self.eval_expr(&emc.args[0], frame, guard, Some(&RType::Str))?;
                let se = sub.as_str(self, emc.args[0].span())?;
                Ok(SVal::Bool(ir::includes(s.clone(), se)))
            }
            (_, "clone") if emc.args.is_empty() => {
                if !self.sval_has_identity_clone(&recv) {
                    return Err(self.unsup(
                        emc.span(),
                        "`.clone()` requires every nested struct/enum payload to use `#[derive(Clone)]`",
                    ));
                }
                Ok(recv)
            }
            _ => Err(self.unsup(emc.span(), format!("method `.{method}()` is not supported"))),
        }
    }

    fn sval_has_identity_clone(&self, val: &SVal) -> bool {
        match val {
            SVal::Unit
            | SVal::Never
            | SVal::Bool(_)
            | SVal::Int { .. }
            | SVal::Str(_)
            | SVal::List { .. } => true,
            SVal::Iter { .. } | SVal::FixedIter { .. } => false,
            SVal::FixedList { elems, .. } => {
                elems.iter().all(|v| self.sval_has_identity_clone(v))
            }
            SVal::Option { inner, .. } => self.sval_has_identity_clone(inner),
            SVal::Result {
                ok_val, err_val, ..
            } => self.sval_has_identity_clone(ok_val) && self.sval_has_identity_clone(err_val),
            SVal::Tuple(items) => items.iter().all(|v| self.sval_has_identity_clone(v)),
            SVal::Struct { name, fields } => {
                self.index.has_derived_clone(name)
                    && fields.values().all(|v| self.sval_has_identity_clone(v))
            }
            SVal::Enum { name, payloads, .. } => {
                self.index.has_derived_clone(name)
                    && payloads.iter().all(|p| match p {
                        EnumPayload::Unit => true,
                        EnumPayload::Tuple(vs) => {
                            vs.iter().all(|v| self.sval_has_identity_clone(v))
                        }
                        EnumPayload::Struct(fs) => {
                            fs.values().all(|v| self.sval_has_identity_clone(v))
                        }
                    })
            }
        }
    }

    fn eval_cast(
        &mut self,
        ec: &ExprCast,
        frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let target = frame
            .resolve_type(self.index, &ec.ty)
            .map_err(|m| self.unsup(ec.span(), m))?;
        let RType::Int(tspec) = target else {
            return Err(self.unsup(ec.span(), "only integer casts are supported"));
        };
        let v = self.eval_expr(&ec.expr, frame, guard, None)?;
        let (e, sspec) = v.as_int(self, ec.expr.span())?;
        // Only allow casts where the value stays strictly within target bounds (otherwise Rust truncates/wraps)
        if sspec.min < tspec.min || sspec.max > tspec.max {
            return Err(self.unsup(
                ec.span(),
                format!(
                    "narrowing or sign-changing cast `{} as {}` is not supported (use checked conversions)",
                    sspec.name, tspec.name
                ),
            ));
        }
        Ok(SVal::Int {
            expr: e,
            spec: tspec.unwrapped(),
        })
    }

    fn eval_try(
        &mut self,
        et: &ExprTry,
        frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let val = self.eval_expr(&et.expr, frame, guard, None)?;
        let active = ir::and(guard.clone(), ir::not(frame.returned.clone()));
        match val {
            SVal::Option { is_some, inner, .. } => {
                let Some(RType::Option(ret_inner)) = frame.expected_ret.clone() else {
                    return Err(self.unsup(
                        et.span(),
                        "`?` on `Option` requires an enclosing function returning `Option<T>`",
                    ));
                };
                let early_none = SVal::Option {
                    is_some: ir::false_expr(),
                    inner: Box::new(
                        default_sval(&ret_inner, self.index)
                            .ok_or_else(|| self.unsup(et.span(), "unsupported `Option` return type for `?`"))?,
                    ),
                    inner_ty: *ret_inner,
                };
                let not_some = ir::not(is_some);
                let fail_guard = ir::and(active, not_some.clone());
                if !fail_guard.is_false() {
                    frame.return_val = match &frame.return_val {
                        Some(prev) => Some(
                            merge_sval(&frame.returned, prev, &early_none)
                                .ok_or_else(|| self.unsup(et.span(), "could not merge `?` return"))?,
                        ),
                        None => Some(early_none),
                    };
                    frame.returned = ir::or(frame.returned.clone(), not_some);
                }
                Ok(*inner)
            }
            SVal::Result {
                is_ok,
                ok_val,
                err_val,
                err_ty,
                ..
            } => {
                let Some(RType::Result(ret_ok, ret_err)) = frame.expected_ret.clone() else {
                    return Err(self.unsup(
                        et.span(),
                        "`?` on `Result` requires an enclosing function returning `Result<T, E>`",
                    ));
                };
                let not_ok = ir::not(is_ok);
                let fail_guard = ir::and(active, not_ok.clone());
                let converted_err = if err_ty == *ret_err {
                    *err_val
                } else {
                    self.apply_from_conversion(*err_val, &ret_err, et.span(), &fail_guard)?
                        .ok_or_else(|| {
                            self.unsup(
                                et.span(),
                                "`?` error conversion requires an `impl From` in this workspace",
                            )
                        })?
                };
                let early_err = SVal::Result {
                    is_ok: ir::false_expr(),
                    ok_val: Box::new(
                        default_sval(&ret_ok, self.index)
                            .ok_or_else(|| self.unsup(et.span(), "unsupported `Result` return type for `?`"))?,
                    ),
                    err_val: Box::new(converted_err),
                    ok_ty: *ret_ok,
                    err_ty: *ret_err,
                };
                if !fail_guard.is_false() {
                    frame.return_val = match &frame.return_val {
                        Some(prev) => Some(
                            merge_sval(&frame.returned, prev, &early_err)
                                .ok_or_else(|| self.unsup(et.span(), "could not merge `?` return"))?,
                        ),
                        None => Some(early_err),
                    };
                    frame.returned = ir::or(frame.returned.clone(), not_ok);
                }
                Ok(*ok_val)
            }
            _ => Err(self.unsup(et.span(), "`?` is only supported on `Option` and `Result`")),
        }
    }

    fn eval_index(
        &mut self,
        ei: &ExprIndex,
        frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let base = self.eval_expr(&ei.expr, frame, guard, None)?;
        let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
        let idx_v = self.eval_expr(
            &ei.index,
            frame,
            &active_guard,
            Some(&RType::Int(IntSpec::from_name("usize").unwrap())),
        )?;
        let (idx_e, _) = idx_v.as_int(self, ei.index.span())?;
        let active_guard = ir::and(guard.clone(), ir::not(frame.returned.clone()));
        match base {
            SVal::List { expr, elem_ty } => {
                let items = list_literal_items(&expr).ok_or_else(|| {
                    self.unsup(ei.span(), "indexing is only supported on fixed-length arrays/lists")
                })?;
                if items.len() > 64 {
                    return Err(self.unsup(ei.span(), "symbolic indexing supports up to 64 elements"));
                }
                let in_bounds = ir::and(
                    ir::le(ir::lit_int(0), idx_e.clone()),
                    ir::lt(idx_e.clone(), ir::lit_int(items.len() as u64)),
                );
                self.push_obligation(
                    ObligationKind::Nothrow,
                    active_guard,
                    in_bounds,
                    ei.span(),
                    ei.to_token_stream().to_string(),
                    None,
                );
                let val_expr = select_list_item(items, &idx_e, &elem_ty)
                    .ok_or_else(|| self.unsup(ei.span(), "unsupported element type in indexing"))?;
                SVal::from_ir_expr(val_expr, &elem_ty)
                    .ok_or_else(|| self.unsup(ei.span(), "unsupported element type in indexing"))
            }
            SVal::FixedList { len, elems, elem_ty } => {
                let in_bounds = ir::and(
                    ir::le(ir::lit_int(0), idx_e.clone()),
                    ir::lt(idx_e.clone(), len),
                );
                self.push_obligation(
                    ObligationKind::Nothrow,
                    active_guard,
                    in_bounds,
                    ei.span(),
                    ei.to_token_stream().to_string(),
                    None,
                );
                let mut selected = default_sval(&elem_ty, self.index)
                    .ok_or_else(|| self.unsup(ei.span(), "unsupported element type in indexing"))?;
                for (i, el) in elems.iter().enumerate().rev() {
                    let is_i = ir::eq(idx_e.clone(), ir::lit_int(i as u64));
                    selected = merge_sval(&is_i, el, &selected)
                        .ok_or_else(|| self.unsup(ei.span(), "cannot select element in indexing"))?;
                }
                Ok(selected)
            }
            _ => Err(self.unsup(ei.span(), "indexing is only supported on fixed-length arrays/lists")),
        }
    }

    fn eval_for_loop(
        &mut self,
        fl: &ExprForLoop,
        frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let SynExpr::Range(ExprRange {
            start: Some(start_e),
            end: Some(end_e),
            limits,
            ..
        }) = fl.expr.as_ref()
        else {
            return Err(self.unsup(fl.span(), "only constant integer range `for` loops are supported"));
        };
        let lo = eval_const_bigint(start_e)
            .ok_or_else(|| self.unsup(fl.span(), "loop start must be a constant integer"))?;
        let hi_raw = eval_const_bigint(end_e)
            .ok_or_else(|| self.unsup(fl.span(), "loop end must be a constant integer"))?;
        let hi_excl = match limits {
            RangeLimits::HalfOpen(_) => hi_raw,
            RangeLimits::Closed(_) => hi_raw + BigInt::from(1),
        };
        let count = if hi_excl > lo {
            &hi_excl - &lo
        } else {
            BigInt::zero()
        };
        if count > BigInt::from(64) {
            return Err(self.unsup(
                fl.span(),
                format!("`for` loop has {count} iterations; the limit is 64"),
            ));
        }
        let start_suf = literal_int_suffix(start_e);
        let end_suf = literal_int_suffix(end_e);
        let spec_name = match (start_suf, end_suf) {
            (Some(a), Some(b)) if a != b => {
                return Err(self.unsup(fl.span(), "mismatched integer suffixes in `for` range"));
            }
            (Some(a), _) | (_, Some(a)) => a,
            (None, None) => "i32",
        };
        let spec = IntSpec::from_name(spec_name)
            .ok_or_else(|| self.unsup(fl.span(), format!("unsupported integer type `{spec_name}`")))?;
        let mut cur = lo;
        while cur < hi_excl {
            let active = ir::and(guard.clone(), ir::not(frame.returned.clone()));
            if active.is_false() {
                break;
            }
            frame.push_scope();
            self.bind_pat(
                &fl.pat,
                SVal::Int {
                    expr: ir::lit_int(cur.clone()),
                    spec: spec.clone(),
                },
                frame,
            )?;
            let res = self.eval_block(&fl.body, frame, &active, None);
            frame.pop_scope();
            res?;
            cur += 1;
        }
        Ok(SVal::Unit)
    }

    fn eval_unary_iter_closure(
        &mut self,
        cl: &ExprClosure,
        elem_ty: &RType,
        list_expr: &Expr,
        frame: &Frame,
        guard: &Expr,
    ) -> Result<(String, SVal), Unsupported> {
        if cl.inputs.len() != 1 {
            return Err(self.unsup(cl.span(), "iterator closure expects 1 parameter"));
        }
        let param_ident = closure_param_ident(&cl.inputs[0])
            .ok_or_else(|| self.unsup(cl.inputs[0].span(), "unsupported closure parameter pattern"))?;
        let elem_ir_ty = elem_ty
            .scalar_ir_ty()
            .ok_or_else(|| self.unsup(cl.span(), "unsupported iterator element type"))?;
        let (vname, var_expr) = self.fresh_var("_e", elem_ir_ty);
        let elem_sval = SVal::from_ir_expr(var_expr.clone(), elem_ty)
            .ok_or_else(|| self.unsup(cl.span(), "unsupported iterator element type"))?;

        let outer_ids = frame.outer_var_ids();
        let mut cl_frame = frame.clone();
        cl_frame.push_scope();
        cl_frame.bind_new(param_ident, elem_sval);
        cl_frame.returned = ir::false_expr();
        cl_frame.return_val = None;
        cl_frame.expected_ret = None;

        let mut cl_guard = ir::and(guard.clone(), ir::list_elem(list_expr.clone(), var_expr.clone()));
        if let RType::Int(spec) = elem_ty {
            let (lo, hi) = spec.effective_bounds();
            cl_guard = ir::and(cl_guard, ir::in_int_range(var_expr.clone(), lo, hi));
        }
        let elem_binder = Binder {
            name: vname.clone(),
            label: "elem".into(),
            ty: elem_ir_ty,
            domain: None,
            num: matches!(elem_ty, RType::Int(_)),
            range: match elem_ty {
                RType::Int(s) => Some(s.effective_bounds()),
                _ => None,
            },
        };
        self.extra_binders_stack.push(elem_binder);
        let res = self.eval_expr(&cl.body, &mut cl_frame, &cl_guard, None);
        self.extra_binders_stack.pop();
        let tail_val = res?;
        for id in outer_ids {
            if let (Some(a), Some(b)) = (frame.vars.get(&id), cl_frame.vars.get(&id))
                && !same_sval(a, b)
            {
                return Err(self.unsup(
                    cl.span(),
                    "mutating captured variables inside iterator closures is not supported",
                ));
            }
        }
        let out_val = if cl_frame.returned.is_false() {
            tail_val
        } else if let Some(rval) = cl_frame.return_val {
            if cl_frame.returned.is_true() || matches!(tail_val, SVal::Unit | SVal::Never) {
                rval
            } else {
                merge_sval(&cl_frame.returned, &rval, &tail_val)
                    .ok_or_else(|| self.unsup(cl.span(), "could not merge iterator closure early return"))?
            }
        } else {
            tail_val
        };
        Ok((vname, out_val))
    }

    fn apply_deferred_maps(
        &mut self,
        mut val: SVal,
        maps: &mut [DeferredMap],
        cond: &Expr,
        frame: &mut Frame,
        guard: &Expr,
        final_expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let len = maps.len();
        for (idx, step) in maps.iter_mut().enumerate() {
            let exp = if idx + 1 == len {
                final_expected
            } else {
                None
            };
            if let Some(snap) = &mut step.move_snapshot {
                let mut move_frame = frame.clone();
                move_frame.scopes = step.captured_scopes.clone();
                move_frame.local_imports = step.captured_local_imports.clone();
                move_frame.vars = snap.clone();
                let res = self.eval_combinator_closure(
                    &step.closure,
                    Some(val),
                    cond,
                    &mut move_frame,
                    guard,
                    exp,
                )?;
                // `move` closures copy/own captured locals and do not mutate outer locals;
                // refuse if a `&mut` parameter was mutated through a `move` closure.
                for id in &frame.mut_ref_params {
                    if let (Some(a), Some(b)) = (snap.get(id), move_frame.vars.get(id))
                        && !same_sval(a, b)
                    {
                        return Err(self.unsup(
                            step.closure.span(),
                            "mutating a `&mut` parameter inside a `move` `.map()` closure is not supported",
                        ));
                    }
                }
                // Retain updated move-capture state across subsequent items and consumer calls.
                *snap = move_frame.vars;
                val = res;
            } else {
                // Evaluate borrowing closure using the lexical binding IDs captured at creation time
                // while reading and mutating live values in `frame.vars`.
                let saved_scopes =
                    std::mem::replace(&mut frame.scopes, step.captured_scopes.clone());
                let saved_imports = std::mem::replace(
                    &mut frame.local_imports,
                    step.captured_local_imports.clone(),
                );
                let res = self.eval_combinator_closure(
                    &step.closure,
                    Some(val),
                    cond,
                    frame,
                    guard,
                    exp,
                );
                frame.scopes = saved_scopes;
                frame.local_imports = saved_imports;
                val = res?;
            }
        }
        Ok(val)
    }

    fn probe_fixed_iter_output(
        &mut self,
        elem_ty: &RType,
        maps: &[DeferredMap],
        frame: &Frame,
        span: proc_macro2::Span,
    ) -> Result<SVal, Unsupported> {
        // Run type inference in a fully isolated child `Translator` with a live guard so block-bodied
        // closures evaluate their tail expressions without leaking obligations, binders, or cached
        // recursive definitions into the caller.
        let mut probe = Translator::new(self.index, self.cur_file.clone());
        let seed = probe
            .make_input("_probe", elem_ty, span)
            .ok()
            .or_else(|| default_sval(elem_ty, self.index))
            .ok_or_else(|| {
                self.unsup(span, "could not infer output element type for empty mapped iterator")
            })?;
        let mut probe_frame = frame.clone();
        let mut probe_maps = maps.to_vec();
        probe.apply_deferred_maps(
            seed,
            &mut probe_maps,
            &ir::true_expr(),
            &mut probe_frame,
            &ir::true_expr(),
            None,
        )
    }

    fn eval_combinator_closure(
        &mut self,
        cl: &ExprClosure,
        arg: Option<SVal>,
        cond: &Expr,
        frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let outer_ids = frame.outer_var_ids();
        let mut cl_frame = frame.clone();
        cl_frame.push_scope();
        cl_frame.returned = ir::false_expr();
        cl_frame.return_val = None;
        cl_frame.expected_ret = expected.cloned();

        match arg {
            None => {
                if !cl.inputs.is_empty() {
                    return Err(self.unsup(cl.span(), "closure expects 0 parameters"));
                }
            }
            Some(val) => {
                if cl.inputs.len() != 1 {
                    return Err(self.unsup(cl.span(), "closure expects 1 parameter"));
                }
                let pat = match &cl.inputs[0] {
                    Pat::Type(pt) => pt.pat.as_ref(),
                    other => other,
                };
                self.bind_pat(pat, val, &mut cl_frame)?;
            }
        }

        let cl_guard = ir::and(
            ir::and(guard.clone(), ir::not(frame.returned.clone())),
            cond.clone(),
        );
        let tail_val = self.eval_expr(&cl.body, &mut cl_frame, &cl_guard, expected)?;

        for id in outer_ids {
            if let (Some(old_v), Some(new_v)) = (frame.vars.get(&id), cl_frame.vars.get(&id))
                && !same_sval(old_v, new_v)
            {
                let merged = merge_sval(&cl_guard, new_v, old_v).ok_or_else(|| {
                    self.unsup(cl.span(), "cannot merge captured variable from closure")
                })?;
                frame.vars.insert(id, merged);
            }
        }

        if cl_frame.returned.is_false() {
            Ok(tail_val)
        } else if let Some(rval) = cl_frame.return_val {
            if cl_frame.returned.is_true() || matches!(tail_val, SVal::Unit | SVal::Never) {
                Ok(rval)
            } else {
                merge_sval(&cl_frame.returned, &rval, &tail_val)
                    .ok_or_else(|| self.unsup(cl.span(), "could not merge closure early return"))
            }
        } else {
            Ok(tail_val)
        }
    }

    fn apply_from_conversion(
        &mut self,
        val: SVal,
        dst_ty: &RType,
        span: proc_macro2::Span,
        guard: &Expr,
    ) -> Result<Option<SVal>, Unsupported> {
        // Built-in lossless primitive integer widening & `bool -> integer` conversions.
        if let RType::Int(dspec) = dst_ty {
            match &val {
                SVal::Int { expr, spec: sspec }
                    if sspec.min >= dspec.min && sspec.max <= dspec.max =>
                {
                    return Ok(Some(SVal::Int {
                        expr: expr.clone(),
                        spec: dspec.unwrapped(),
                    }));
                }
                SVal::Bool(b) => {
                    return Ok(Some(SVal::Int {
                        expr: ir::ite(b.clone(), ir::lit_int(1), ir::lit_int(0)),
                        spec: dspec.unwrapped(),
                    }));
                }
                _ => {}
            }
        }
        let src_ty = val.rtype();
        let matched = self.index.from_impls.iter().find(|fi| {
            resolve_type(self.index, &fi.file, &fi.module_path, &fi.src_ty).ok().as_ref()
                == Some(&src_ty)
                && resolve_type(self.index, &fi.file, &fi.module_path, &fi.dst_ty)
                    .ok()
                    .as_ref()
                    == Some(dst_ty)
        });
        let Some(fi) = matched.cloned() else {
            return Ok(None);
        };
        if self.call_depth >= 16 {
            return Err(self.unsup(span, "recursion or deep call chain exceeded inlining limit"));
        }
        let mut from_type_params = HashMap::new();
        from_type_params.insert("Self".to_string(), dst_ty.clone());
        let mut callee_frame = Frame::new(
            fi.file.clone(),
            fi.module_path,
            from_type_params,
            Some(dst_ty.clone()),
        );
        if let Some(FnArg::Typed(pt)) = fi.item.sig.inputs.first() {
            match pt.pat.as_ref() {
                Pat::Ident(pi) => {
                    callee_frame.bind_new(pi.ident.to_string(), val);
                }
                Pat::Wild(_) => {}
                _ => {
                    return Err(self.unsup(pt.span(), "complex parameter pattern in `From::from`"));
                }
            }
        }
        let saved_file = std::mem::replace(&mut self.cur_file, fi.file);
        self.call_depth += 1;
        let tail_res = self.eval_block(&fi.item.block, &mut callee_frame, guard, Some(dst_ty));
        self.call_depth -= 1;
        self.cur_file = saved_file;
        let tail_val = tail_res?;
        let out = if callee_frame.returned.is_false() {
            tail_val
        } else if let Some(rval) = callee_frame.return_val {
            if callee_frame.returned.is_true() || matches!(tail_val, SVal::Unit | SVal::Never) {
                rval
            } else {
                merge_sval(&callee_frame.returned, &rval, &tail_val)
                    .ok_or_else(|| self.unsup(span, "could not merge `From::from` returns"))?
            }
        } else {
            tail_val
        };
        Ok(Some(out))
    }

    #[allow(clippy::too_many_arguments)]
    fn inline_fn(
        &mut self,
        entry: &FnEntry,
        receiver: Option<SVal>,
        receiver_target: Option<AssignTarget>,
        args: &syn::punctuated::Punctuated<SynExpr, syn::Token![,]>,
        call_span: proc_macro2::Span,
        caller_frame: &mut Frame,
        guard: &Expr,
        expected: Option<&RType>,
    ) -> Result<SVal, Unsupported> {
        let sig = &entry.item.sig;
        if let Some(reached) = &mut self.reached {
            reached.insert((entry.file.clone(), sig.ident.span().byte_range().start));
        }
        if sig.asyncness.is_some() || sig.unsafety.is_some() {
            return Err(self.unsup(call_span, "async or unsafe helper functions are not supported"));
        }
        let mut generic_names: HashSet<String> = HashSet::new();
        for gp in &sig.generics.params {
            match gp {
                syn::GenericParam::Type(tp) => {
                    generic_names.insert(tp.ident.to_string());
                }
                syn::GenericParam::Lifetime(_) => {}
                syn::GenericParam::Const(_) => {
                    return Err(self.unsup(
                        call_span,
                        "const-generic helper functions are not supported",
                    ));
                }
            }
        }

        let fn_key = format!(
            "{}::{}::{}::{}",
            entry.file.display(),
            entry.module_path.join("::"),
            entry.owner_type.as_deref().unwrap_or(""),
            sig.ident
        );

        if let Some((lean_name, ret_ty)) = self.active_rec.get(&fn_key).cloned() {
            let ret_ir_ty = ret_ty
                .ir_ty()
                .ok_or_else(|| self.unsup(call_span, "recursive return type must be scalar"))?;
            let mut arg_exprs = Vec::with_capacity(args.len());
            for (input, arg_expr) in sig.inputs.iter().zip(args.iter()) {
                let FnArg::Typed(pt) = input else {
                    return Err(self.unsup(call_span, "recursive methods with `self` are not supported"));
                };
                let pty = resolve_type(self.index, &entry.file, &entry.module_path, &pt.ty)
                    .map_err(|m| self.unsup(call_span, m))?;
                let active_g = ir::and(guard.clone(), ir::not(caller_frame.returned.clone()));
                let val = self.eval_expr(arg_expr, caller_frame, &active_g, Some(&pty))?;
                if !types_compatible(&val.rtype(), &pty) {
                    return Err(self.unsup(arg_expr.span(), "recursive argument type mismatch"));
                }
                let e = val
                    .as_ir_expr()
                    .ok_or_else(|| self.unsup(arg_expr.span(), "recursive arguments must be scalar"))?;
                arg_exprs.push(e);
            }
            self.rec_calls_emitted += 1;
            let call_e = ir::call_fn(lean_name, ret_ir_ty, arg_exprs);
            return SVal::from_ir_expr(call_e, &ret_ty)
                .ok_or_else(|| self.unsup(call_span, "unsupported recursive return type"));
        }

        if let Some((lean_name, ret_ty)) = self.fn_defs_by_key.get(&fn_key).cloned() {
            let ret_ir_ty = ret_ty.ir_ty().unwrap();
            let mut arg_exprs = Vec::with_capacity(args.len());
            for (input, arg_expr) in sig.inputs.iter().zip(args.iter()) {
                let FnArg::Typed(pt) = input else {
                    return Err(self.unsup(call_span, "recursive methods with `self` are not supported"));
                };
                let pty = resolve_type(self.index, &entry.file, &entry.module_path, &pt.ty)
                    .map_err(|m| self.unsup(call_span, m))?;
                let active_g = ir::and(guard.clone(), ir::not(caller_frame.returned.clone()));
                let val = self.eval_expr(arg_expr, caller_frame, &active_g, Some(&pty))?;
                if !types_compatible(&val.rtype(), &pty) {
                    return Err(self.unsup(arg_expr.span(), "recursive argument type mismatch"));
                }
                let e = val
                    .as_ir_expr()
                    .ok_or_else(|| self.unsup(arg_expr.span(), "recursive arguments must be scalar"))?;
                arg_exprs.push(e);
            }
            let call_e = ir::call_fn(lean_name, ret_ir_ty, arg_exprs);
            return SVal::from_ir_expr(call_e, &ret_ty)
                .ok_or_else(|| self.unsup(call_span, "unsupported recursive return type"));
        }

        if receiver.is_none() && fn_calls_self(&entry.item) {
            if !generic_names.is_empty() {
                return Err(self.unsup(
                    call_span,
                    "generic recursive functions are not supported",
                ));
            }
            return self.lower_recursive_fn(entry, &fn_key, args, call_span, caller_frame, guard);
        }

        if self.call_depth >= 16 {
            return Err(self.unsup(
                call_span,
                "recursion or deep call chain exceeded inlining limit",
            ));
        }

        let mut callee_type_params: HashMap<String, RType> = HashMap::new();
        if let Some(owner) = &entry.owner_type {
            if self.index.structs.contains_key(owner) {
                callee_type_params.insert("Self".to_string(), RType::Struct(owner.clone()));
            } else if self.index.enums.contains_key(owner) {
                callee_type_params.insert("Self".to_string(), RType::Enum(owner.clone()));
            }
        }
        let mut callee_frame = Frame::new(
            entry.file.clone(),
            entry.module_path.clone(),
            callee_type_params.clone(),
            None,
        );
        let mut mut_writebacks: Vec<(usize, AssignTarget)> = Vec::new();
        let mut borrowed_roots: HashSet<usize> = HashSet::new();
        let mut arg_iter = args.iter();

        for input in &sig.inputs {
            match input {
                FnArg::Receiver(r) => {
                    let recv_val = receiver
                        .clone()
                        .ok_or_else(|| self.unsup(call_span, "missing method receiver"))?;
                    let self_id = callee_frame.bind_new("self".to_string(), recv_val);
                    if r.reference.is_some() && r.mutability.is_some() {
                        let target = receiver_target.clone().ok_or_else(|| {
                            self.unsup(
                                call_span,
                                "calling `&mut self` method on a non-variable receiver is not supported",
                            )
                        })?;
                        let root = match &target {
                            AssignTarget::Var(id) | AssignTarget::Field(id, _) => *id,
                        };
                        if !borrowed_roots.insert(root) {
                            return Err(self.unsup(call_span, "aliased mutable borrow is not supported"));
                        }
                        callee_frame.mut_ref_params.insert(self_id);
                        mut_writebacks.push((self_id, target));
                    }
                }
                FnArg::Typed(pt) => {
                    let arg_expr = arg_iter
                        .next()
                        .ok_or_else(|| self.unsup(call_span, "argument count mismatch"))?;
                    let Pat::Ident(pi) = pt.pat.as_ref() else {
                        return Err(self.unsup(pt.span(), "complex parameter patterns are not supported"));
                    };
                    let pname = pi.ident.to_string();

                    if let Some(inner_ty) = unwrap_mut_ref_type(&pt.ty) {
                        let target = self
                            .extract_mut_ref_arg(arg_expr, caller_frame)
                            .ok_or_else(|| {
                                self.unsup(
                                    arg_expr.span(),
                                    "`&mut` argument must be `&mut local_var` or a reborrowed `&mut` parameter",
                                )
                            })?;
                        let root = match &target {
                            AssignTarget::Var(id) | AssignTarget::Field(id, _) => *id,
                        };
                        if !borrowed_roots.insert(root) {
                            return Err(self.unsup(
                                arg_expr.span(),
                                "aliased mutable borrow of the same variable in one call is not supported",
                            ));
                        }
                        let val = self.read_assign_target(&target, caller_frame, arg_expr.span())?;
                        if !generic_names.is_empty() {
                            unify_generic_type(
                                inner_ty,
                                &val.rtype(),
                                &generic_names,
                                &mut callee_type_params,
                            )
                            .map_err(|m| self.unsup(arg_expr.span(), m))?;
                        }
                        let param_ty = resolve_type_env(
                            self.index,
                            &entry.file,
                            &entry.module_path,
                            inner_ty,
                            &callee_type_params,
                        )
                        .map_err(|m| self.unsup(call_span, m))?;
                        if !types_compatible(&val.rtype(), &param_ty) {
                            return Err(self.unsup(arg_expr.span(), "`&mut` argument type mismatch"));
                        }
                        let pid = callee_frame.bind_new(pname, val);
                        callee_frame.mut_ref_params.insert(pid);
                        mut_writebacks.push((pid, target));
                    } else {
                        let hint = if !type_mentions_generic(&pt.ty, &generic_names) {
                            Some(
                                resolve_type_env(
                                    self.index,
                                    &entry.file,
                                    &entry.module_path,
                                    &pt.ty,
                                    &callee_type_params,
                                )
                                .map_err(|m| self.unsup(call_span, m))?,
                            )
                        } else {
                            resolve_type_env(
                                self.index,
                                &entry.file,
                                &entry.module_path,
                                &pt.ty,
                                &callee_type_params,
                            )
                            .ok()
                        };
                        let active_g = ir::and(guard.clone(), ir::not(caller_frame.returned.clone()));
                        let val = self.eval_expr(arg_expr, caller_frame, &active_g, hint.as_ref())?;
                        if !generic_names.is_empty() {
                            unify_generic_type(
                                &pt.ty,
                                &val.rtype(),
                                &generic_names,
                                &mut callee_type_params,
                            )
                            .map_err(|m| self.unsup(arg_expr.span(), m))?;
                        }
                        if let Ok(resolved_param) = resolve_type_env(
                            self.index,
                            &entry.file,
                            &entry.module_path,
                            &pt.ty,
                            &callee_type_params,
                        ) && !types_compatible(&val.rtype(), &resolved_param)
                        {
                            return Err(self.unsup(arg_expr.span(), "function argument type mismatch"));
                        }
                        callee_frame.bind_new(pname, val);
                    }
                }
            }
        }

        if !generic_names.is_empty()
            && let (ReturnType::Type(_, rty_syn), Some(exp)) = (&sig.output, expected)
        {
            unify_generic_type(rty_syn, exp, &generic_names, &mut callee_type_params)
                .map_err(|m| self.unsup(call_span, m))?;
        }

        let ret_ty = match &sig.output {
            ReturnType::Default => RType::Unit,
            ReturnType::Type(_, ty) => resolve_type_env(
                self.index,
                &entry.file,
                &entry.module_path,
                ty,
                &callee_type_params,
            )
            .map_err(|m| self.unsup(call_span, m))?,
        };

        callee_frame.type_params = callee_type_params;
        callee_frame.expected_ret = Some(ret_ty.clone());

        let call_guard = ir::and(guard.clone(), ir::not(caller_frame.returned.clone()));
        let saved_file = std::mem::replace(&mut self.cur_file, entry.file.clone());
        self.call_depth += 1;

        let tail_res = self.eval_block(&entry.item.block, &mut callee_frame, &call_guard, Some(&ret_ty));

        self.call_depth -= 1;
        self.cur_file = saved_file;

        let tail_val = tail_res?;

        for (callee_param_id, caller_target) in mut_writebacks {
            if let Some(updated) = callee_frame.vars.get(&callee_param_id).cloned() {
                self.write_assign_target(&caller_target, updated, caller_frame, call_span)?;
            }
        }

        let result_val = if callee_frame.returned.is_false() {
            tail_val
        } else if let Some(rval) = callee_frame.return_val {
            if callee_frame.returned.is_true() || matches!(tail_val, SVal::Unit | SVal::Never) {
                rval
            } else {
                merge_sval(&callee_frame.returned, &rval, &tail_val)
                    .ok_or_else(|| self.unsup(call_span, "could not merge early return with tail value"))?
            }
        } else {
            tail_val
        };

        if !types_compatible(&result_val.rtype(), &ret_ty) {
            return Err(self.unsup(
                call_span,
                "inlined function return value type does not match declared return type",
            ));
        }
        Ok(result_val)
    }

    fn extract_mut_ref_arg(&self, expr: &SynExpr, frame: &Frame) -> Option<AssignTarget> {
        match expr {
            SynExpr::Paren(p) => self.extract_mut_ref_arg(&p.expr, frame),
            SynExpr::Group(g) => self.extract_mut_ref_arg(&g.expr, frame),
            SynExpr::Reference(ExprReference {
                mutability: Some(_),
                expr: inner,
                ..
            }) => self.parse_place_target(inner, frame, true),
            SynExpr::Path(ep) if ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                let id = frame.lookup_id(&name)?;
                if frame.mut_ref_params.contains(&id) {
                    Some(AssignTarget::Var(id))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn lower_recursive_fn(
        &mut self,
        entry: &FnEntry,
        fn_key: &str,
        args: &syn::punctuated::Punctuated<SynExpr, syn::Token![,]>,
        call_span: proc_macro2::Span,
        caller_frame: &mut Frame,
        guard: &Expr,
    ) -> Result<SVal, Unsupported> {
        let sig = &entry.item.sig;
        let ret_ty = match &sig.output {
            ReturnType::Default => {
                return Err(self.unsup(call_span, "recursive functions must return a scalar value"));
            }
            ReturnType::Type(_, ty) => resolve_type(self.index, &entry.file, &entry.module_path, ty)
                .map_err(|m| self.unsup(call_span, m))?,
        };
        let ret_ir_ty = ret_ty
            .ir_ty()
            .ok_or_else(|| self.unsup(call_span, "recursive return type must be scalar"))?;

        let mut fn_params = Vec::new();
        let mut param_binders = Vec::new();
        let mut callee_frame = Frame::new(
            entry.file.clone(),
            entry.module_path.clone(),
            HashMap::new(),
            Some(ret_ty.clone()),
        );
        let mut body_guard = ir::true_expr();
        let mut measure: Option<String> = None;

        for input in &sig.inputs {
            let FnArg::Typed(pt) = input else {
                return Err(self.unsup(call_span, "recursive methods with `self` are not supported"));
            };
            let Pat::Ident(pi) = pt.pat.as_ref() else {
                return Err(self.unsup(pt.span(), "recursive parameters must be plain identifiers"));
            };
            let pty = resolve_type(self.index, &entry.file, &entry.module_path, &pt.ty)
                .map_err(|m| self.unsup(call_span, m))?;
            let pir_ty = pty
                .ir_ty()
                .ok_or_else(|| self.unsup(pt.span(), "recursive parameters must be scalar"))?;
            let pname = pi.ident.to_string();
            let lean_p = format!("_p_{pname}");
            let var_e = ir::variable(lean_p.clone(), pir_ty);
            if measure.is_none() {
                if pir_ty == Ty::Int {
                    measure = Some(format!("{lean_p}.natAbs"));
                } else if pir_ty.is_list() {
                    measure = Some(format!("{lean_p}.length"));
                }
            }
            if let RType::Int(spec) = &pty {
                let (lo, hi) = spec.effective_bounds();
                body_guard = ir::and(body_guard, ir::in_int_range(var_e.clone(), lo.clone(), hi.clone()));
                param_binders.push(Binder {
                    name: lean_p.clone(),
                    label: pname.clone(),
                    ty: pir_ty,
                    domain: None,
                    num: true,
                    range: Some((lo, hi)),
                });
            } else {
                param_binders.push(Binder {
                    name: lean_p.clone(),
                    label: pname.clone(),
                    ty: pir_ty,
                    domain: None,
                    num: false,
                    range: None,
                });
            }
            fn_params.push(FnParam {
                name: lean_p,
                ty: pir_ty,
                num: matches!(pty, RType::Int(_)),
            });
            let sval = SVal::from_ir_expr(var_e, &pty)
                .ok_or_else(|| self.unsup(pt.span(), "unsupported recursive parameter type"))?;
            callee_frame.bind_new(pname, sval);
        }

        let measure = measure
            .ok_or_else(|| self.unsup(call_span, "could not infer termination measure for recursive function"))?;
        let base_lean_name = format!("_rec_{}", sig.ident);
        let lean_name = if self.fn_defs.iter().any(|d| d.name == base_lean_name)
            || self.active_rec.values().any(|(n, _)| n == &base_lean_name)
        {
            format!(
                "_rec_{}_{}",
                self.fn_defs.len() + self.active_rec.len(),
                sig.ident
            )
        } else {
            base_lean_name
        };

        self.active_rec
            .insert(fn_key.to_string(), (lean_name.clone(), ret_ty.clone()));
        let saved_file = std::mem::replace(&mut self.cur_file, entry.file.clone());
        let saved_extra_len = self.extra_binders_stack.len();
        self.extra_binders_stack.extend(param_binders);

        let tail_res = self.eval_block(&entry.item.block, &mut callee_frame, &body_guard, Some(&ret_ty));

        self.extra_binders_stack.truncate(saved_extra_len);
        self.cur_file = saved_file;
        self.active_rec.remove(fn_key);

        let tail_val = tail_res?;
        let final_val = if callee_frame.returned.is_false() {
            tail_val
        } else if let Some(rval) = callee_frame.return_val {
            if callee_frame.returned.is_true() || matches!(tail_val, SVal::Unit | SVal::Never) {
                rval
            } else {
                merge_sval(&callee_frame.returned, &rval, &tail_val)
                    .ok_or_else(|| self.unsup(call_span, "could not merge recursive returns"))?
            }
        } else {
            tail_val
        };
        if !types_compatible(&final_val.rtype(), &ret_ty) {
            return Err(self.unsup(call_span, "recursive body return type mismatch"));
        }
        let mut body_expr = final_val
            .as_ir_expr()
            .ok_or_else(|| self.unsup(call_span, "recursive body must return a scalar"))?;

        // For unsigned integer parameters, guard the Lean `def` body with `0 ≤ p` so Lean's
        // termination checker knows `p` cannot be negative (identical for all valid Rust unsigned inputs).
        let mut nonneg_guard = ir::true_expr();
        for (input, fp) in sig.inputs.iter().zip(fn_params.iter()) {
            if let FnArg::Typed(pt) = input
                && let Ok(RType::Int(spec)) =
                    resolve_type(self.index, &entry.file, &entry.module_path, &pt.ty)
                && !spec.signed
            {
                nonneg_guard = ir::and(
                    nonneg_guard,
                    ir::le(ir::lit_int(0), ir::variable(&fp.name, Ty::Int)),
                );
            }
        }
        if !nonneg_guard.is_true() {
            let fallback = match ret_ir_ty {
                Ty::Bool => ir::false_expr(),
                Ty::Int => ir::lit_int(0),
                Ty::Str => ir::lit_str(""),
                other => ir::list_lit(other, Vec::new()),
            };
            body_expr = ir::ite(nonneg_guard, body_expr, fallback);
        }

        self.fn_defs.push(FnDef {
            name: lean_name.clone(),
            params: fn_params,
            ret_ty: ret_ir_ty,
            ret_num: matches!(ret_ty, RType::Int(_)),
            body: body_expr,
            measure,
        });
        self.fn_defs_by_key
            .insert(fn_key.to_string(), (lean_name.clone(), ret_ty.clone()));

        let mut arg_exprs = Vec::with_capacity(args.len());
        for (input, arg_expr) in sig.inputs.iter().zip(args.iter()) {
            let FnArg::Typed(pt) = input else {
                unreachable!()
            };
            let pty = resolve_type(self.index, &entry.file, &entry.module_path, &pt.ty)
                .map_err(|m| self.unsup(call_span, m))?;
            let active_g = ir::and(guard.clone(), ir::not(caller_frame.returned.clone()));
            let val = self.eval_expr(arg_expr, caller_frame, &active_g, Some(&pty))?;
            if !types_compatible(&val.rtype(), &pty) {
                return Err(self.unsup(arg_expr.span(), "recursive argument type mismatch"));
            }
            let e = val
                .as_ir_expr()
                .ok_or_else(|| self.unsup(arg_expr.span(), "recursive arguments must be scalar"))?;
            arg_exprs.push(e);
        }
        let call_e = ir::call_fn(lean_name, ret_ir_ty, arg_exprs);
        SVal::from_ir_expr(call_e, &ret_ty)
            .ok_or_else(|| self.unsup(call_span, "unsupported recursive return type"))
    }
}

fn literal_int_suffix(expr: &SynExpr) -> Option<&'static str> {
    match expr {
        SynExpr::Paren(p) => literal_int_suffix(&p.expr),
        SynExpr::Group(g) => literal_int_suffix(&g.expr),
        SynExpr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => literal_int_suffix(&u.expr),
        SynExpr::Lit(ExprLit { lit: Lit::Int(li), .. }) => {
            let suf = li.suffix();
            if suf.is_empty() {
                None
            } else {
                IntSpec::from_name(suf).map(|s| s.name)
            }
        }
        _ => None,
    }
}

fn list_literal_items(e: &Expr) -> Option<&[Expr]> {
    if let ir::ExprNode::Op {
        op: ir::Op::ListLit,
        args,
        ..
    } = e.as_ref()
    {
        Some(args.as_slice())
    } else {
        None
    }
}

fn select_list_item(items: &[Expr], idx: &Expr, elem_ty: &RType) -> Option<Expr> {
    let default = match elem_ty.scalar_ir_ty()? {
        Ty::Bool => ir::false_expr(),
        Ty::Int => ir::lit_int(0),
        Ty::Str => ir::lit_str(""),
        _ => return None,
    };
    let mut acc = default;
    for (i, item) in items.iter().enumerate().rev() {
        acc = ir::ite(ir::eq(idx.clone(), ir::lit_int(i as u64)), item.clone(), acc);
    }
    Some(acc)
}

fn closure_param_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Reference(pr) => closure_param_ident(&pr.pat),
        Pat::Type(pt) => closure_param_ident(&pt.pat),
        _ => None,
    }
}

fn fn_calls_self(item: &syn::ItemFn) -> bool {
    use syn::visit::{self, Visit};
    struct SelfCallFinder<'a> {
        name: &'a str,
        found: bool,
    }
    impl<'a, 'ast> Visit<'ast> for SelfCallFinder<'a> {
        fn visit_expr_call(&mut self, node: &'ast ExprCall) {
            if let SynExpr::Path(ep) = node.func.as_ref()
                && ep.path.segments.last().is_some_and(|s| s.ident == self.name)
            {
                self.found = true;
            }
            visit::visit_expr_call(self, node);
        }
    }
    let name = item.sig.ident.to_string();
    let mut finder = SelfCallFinder {
        name: &name,
        found: false,
    };
    finder.visit_block(&item.block);
    finder.found
}

pub fn translate_law(index: &CrateIndex, law: &LawMeta) -> Result<TranslatedLaw, Unsupported> {
    translate_tracking(index, law, None)
}

pub fn translate_tracking<'a>(
    index: &'a CrateIndex,
    law: &LawMeta,
    reached: Option<&'a mut HashSet<(PathBuf, usize)>>,
) -> Result<TranslatedLaw, Unsupported> {
    let mut tr = Translator::new(index, law.file.clone());
    tr.reached = reached;
    let mut frame = Frame::new(
        law.file.clone(),
        law.module_path.clone(),
        HashMap::new(),
        Some(RType::Unit),
    );

    for input in &law.item.sig.inputs {
        let FnArg::Typed(pt) = input else {
            return Err(tr.unsup(input.span(), "law cannot take `self`"));
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            return Err(tr.unsup(pt.pat.span(), "law parameters must be plain identifiers"));
        };
        let name = pi.ident.to_string();
        let rty = resolve_type(index, &law.file, &law.module_path, &pt.ty)
            .map_err(|m| tr.unsup(pt.ty.span(), m))?;
        let val = tr.make_input(&name, &rty, pt.span())?;
        frame.bind_new(name, val);
    }

    // Attach symbolic integer & list element bounds to the initial path guard (matching TS `translate.ts`).
    let mut initial_guard = ir::true_expr();
    for b in &tr.binders {
        if b.ty == Ty::Int
            && b.domain.is_none()
            && let Some((lo, hi)) = &b.range
        {
            let v = ir::variable(&b.name, Ty::Int);
            initial_guard = ir::and(
                initial_guard,
                ir::in_int_range(v, lo.clone(), hi.clone()),
            );
        } else if b.ty == Ty::ListInt
            && let Some((lo, hi)) = &b.range
        {
            let xs = ir::variable(&b.name, Ty::ListInt);
            let el = ir::variable("_e", Ty::Int);
            initial_guard = ir::and(
                initial_guard,
                ir::list_all(xs, "_e", ir::in_int_range(el, lo.clone(), hi.clone())),
            );
        }
    }

    tr.eval_block(&law.item.block, &mut frame, &initial_guard, Some(&RType::Unit))?;

    Ok(TranslatedLaw {
        binders: tr.binders,
        obligations: tr.obligations,
        fn_defs: tr.fn_defs,
    })
}

fn unwrap_mut_ref_type(ty: &Type) -> Option<&Type> {
    match ty {
        Type::Reference(tr) if tr.mutability.is_some() => Some(&tr.elem),
        Type::Paren(p) => unwrap_mut_ref_type(&p.elem),
        Type::Group(g) => unwrap_mut_ref_type(&g.elem),
        _ => None,
    }
}

fn same_deferred_maps(a: &[DeferredMap], b: &[DeferredMap]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter().zip(b.iter()).all(|(x, y)| {
        if x.id != y.id {
            return false;
        }
        match (&x.move_snapshot, &y.move_snapshot) {
            (None, None) => true,
            (Some(sa), Some(sb)) => {
                sa.len() == sb.len()
                    && sa
                        .iter()
                        .all(|(k, va)| sb.get(k).is_some_and(|vb| same_sval(va, vb)))
            }
            _ => false,
        }
    })
}

fn fixed_list_to_scalar_ir(
    offset: &Expr,
    len: &Expr,
    elems: &[SVal],
    elem_ty: &RType,
) -> Option<Expr> {
    let list_ty = Ty::list_of(elem_ty.scalar_ir_ty()?)?;
    let ir_elems: Vec<Expr> = elems
        .iter()
        .map(SVal::as_ir_expr)
        .collect::<Option<Vec<_>>>()?;
    if let (Some(Scalar::Int(o)), Some(Scalar::Int(l))) = (offset.as_lit(), len.as_lit())
        && let (Some(ou), Some(lu)) = (o.to_usize(), l.to_usize())
        && lu <= ir_elems.len()
    {
        if ou >= lu {
            return Some(ir::list_lit(list_ty, Vec::new()));
        }
        return Some(ir::list_lit(list_ty, ir_elems[ou..lu].to_vec()));
    }
    let mut acc = ir::list_lit(list_ty, Vec::new());
    for i in (0..ir_elems.len()).rev() {
        let in_range = ir::and(
            ir::le(offset.clone(), ir::lit_int(i as u64)),
            ir::lt(ir::lit_int(i as u64), len.clone()),
        );
        if in_range.is_false() {
            continue;
        }
        let one = ir::list_lit(list_ty, vec![ir_elems[i].clone()]);
        acc = if in_range.is_true() {
            ir::list_concat(one, acc)
        } else {
            ir::ite(in_range, ir::list_concat(one, acc.clone()), acc)
        };
    }
    Some(acc)
}

fn strip_mut_ref(mut expr: &SynExpr) -> &SynExpr {
    loop {
        match expr {
            SynExpr::Paren(p) => expr = &p.expr,
            SynExpr::Group(g) => expr = &g.expr,
            SynExpr::Reference(r) if r.mutability.is_some() => expr = &r.expr,
            _ => return expr,
        }
    }
}

fn is_fresh_iter_expr(mut expr: &SynExpr) -> bool {
    loop {
        match expr {
            SynExpr::Paren(p) => expr = &p.expr,
            SynExpr::Group(g) => expr = &g.expr,
            SynExpr::MethodCall(mc) => {
                return matches!(
                    mc.method.to_string().as_str(),
                    "iter" | "into_iter" | "copied" | "cloned" | "rev" | "map" | "filter"
                );
            }
            _ => return false,
        }
    }
}

fn expr_is_pure_lit_expr(e: &SynExpr) -> bool {
    match e {
        SynExpr::Lit(_) => true,
        SynExpr::Paren(p) => expr_is_pure_lit_expr(&p.expr),
        SynExpr::Group(g) => expr_is_pure_lit_expr(&g.expr),
        SynExpr::Unary(u) => matches!(u.op, UnOp::Neg(_) | UnOp::Not(_)) && expr_is_pure_lit_expr(&u.expr),
        SynExpr::Binary(b) => expr_is_pure_lit_expr(&b.left) && expr_is_pure_lit_expr(&b.right),
        _ => false,
    }
}

fn expr_is_untyped_int(e: &SynExpr) -> bool {
    match e {
        SynExpr::Lit(ExprLit {
            lit: Lit::Int(li), ..
        }) => li.suffix().is_empty(),
        SynExpr::Paren(p) => expr_is_untyped_int(&p.expr),
        SynExpr::Group(g) => expr_is_untyped_int(&g.expr),
        SynExpr::Unary(u) => {
            matches!(u.op, UnOp::Neg(_) | UnOp::Not(_)) && expr_is_untyped_int(&u.expr)
        }
        SynExpr::Binary(b) => match b.op {
            BinOp::Shl(_) | BinOp::Shr(_) => {
                expr_is_untyped_int(&b.left) && expr_is_pure_lit_expr(&b.right)
            }
            BinOp::Add(_)
            | BinOp::Sub(_)
            | BinOp::Mul(_)
            | BinOp::Div(_)
            | BinOp::Rem(_)
            | BinOp::BitAnd(_)
            | BinOp::BitOr(_)
            | BinOp::BitXor(_) => expr_is_untyped_int(&b.left) && expr_is_untyped_int(&b.right),
            _ => false,
        },
        _ => false,
    }
}

fn is_untyped_literal_like(e: &SynExpr) -> bool {
    match e {
        SynExpr::Lit(ExprLit {
            lit: Lit::Int(li), ..
        }) => li.suffix().is_empty(),
        SynExpr::Unary(u) => matches!(u.op, UnOp::Neg(_)) && is_untyped_literal_like(&u.expr),
        SynExpr::Paren(p) => is_untyped_literal_like(&p.expr),
        SynExpr::Call(c) => {
            if let SynExpr::Path(p) = c.func.as_ref()
                && let Some(last) = p.path.segments.last()
                && matches!(last.ident.to_string().as_str(), "Some" | "Ok" | "Err")
            {
                return c.args.iter().all(is_untyped_literal_like);
            }
            false
        }
        SynExpr::Path(p) => p
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "None"),
        _ => false,
    }
}
