use crate::loader::{CrateIndex, LawMeta};
use crate::translate::{RType, resolve_type};
use pudding_core::protocol::{Finding, FindingKind};
use quote::{format_ident, quote};
use syn::{FnArg, Pat};

pub fn generate(index: &CrateIndex, law: &LawMeta, finding: &Finding) -> Option<String> {
    if !matches!(
        finding.kind,
        FindingKind::Counterexample | FindingKind::Throws | FindingKind::Inexact
    ) {
        return None;
    }
    let inputs = finding.inputs.as_ref()?;
    let sig = &law.item.sig;
    if inputs.is_empty() || inputs.len() != sig.inputs.len() {
        return None;
    }
    let mut args = vec![];
    for arg in &sig.inputs {
        let FnArg::Typed(param) = arg else {
            return None;
        };
        let Pat::Ident(id) = param.pat.as_ref() else {
            return None;
        };
        let value = inputs.get(&id.ident.to_string())?;
        let ty = &param.ty;
        let literal = match resolve_type(index, &law.file, &law.module_path, ty).ok()? {
            RType::Int(spec) => {
                value.parse::<num_bigint::BigInt>().ok()?;
                let v = syn::parse_str::<syn::Expr>(value).ok()?;
                if spec.bounded_wrapper {
                    quote!(<#ty>::new(#v).unwrap())
                } else {
                    quote!(#v)
                }
            }
            RType::Bool => {
                let v = value.parse::<bool>().ok()?;
                quote!(#v)
            }
            RType::Str => {
                let v = serde_json::from_str::<String>(value).ok()?;
                quote!(#v.into())
            }
            _ => return None,
        };
        args.push(literal);
    }
    let body = &law.item.block;
    let name = format_ident!("regression_{}", sig.ident);
    let params = &sig.inputs;
    let replay = format_ident!("__pudding_replay_{}", sig.ident);
    Some(
        quote! {
            #[test]
            fn #name() {
                fn #replay(#params) #body
                #replay(#(#args),*);
            }
        }
        .to_string(),
    )
}
