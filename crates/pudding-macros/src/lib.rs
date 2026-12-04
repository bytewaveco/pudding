use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{
    Data, DeriveInput, Fields, FnArg, Ident, ItemFn, LitStr, Pat, Token, parse_macro_input,
};

struct LawArgs {
    name: Option<String>,
    proof: Option<String>,
    strict: bool,
}

impl Parse for LawArgs {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut args = LawArgs {
            name: None,
            proof: None,
            strict: false,
        };
        while !input.is_empty() {
            let ident: Ident = input.parse()?;
            match ident.to_string().as_str() {
                "strict" => args.strict = true,
                "name" => {
                    let _eq: Token![=] = input.parse()?;
                    let lit: LitStr = input.parse()?;
                    args.name = Some(lit.value());
                }
                "proof" => {
                    let _eq: Token![=] = input.parse()?;
                    let lit: LitStr = input.parse()?;
                    args.proof = Some(lit.value());
                }
                other => {
                    return Err(syn::Error::new(
                        ident.span(),
                        format!("unknown #[pudding::law] option `{other}`"),
                    ));
                }
            }
            if input.peek(Token![,]) {
                let _comma: Token![,] = input.parse()?;
            }
        }
        Ok(args)
    }
}

/// Marks a Rust function as a Pudding law.
///
/// Under `cargo pudding`, the function and its callees are symbolically translated
/// to obligations and proved by Lean 4. Under `cargo test`, it expands to an ordinary
/// `#[test]` that cross-checks proved laws or executes the law against the real code
/// (`checked` on small finite domains, `sampled` + shrunk on unbounded domains).
#[proc_macro_attribute]
pub fn law(attr: TokenStream, item: TokenStream) -> TokenStream {
    let args = parse_macro_input!(attr as LawArgs);
    let func = parse_macro_input!(item as ItemFn);

    if let Some(asyncness) = &func.sig.asyncness {
        return syn::Error::new_spanned(asyncness, "#[pudding::law] functions cannot be `async`")
            .to_compile_error()
            .into();
    }
    if !func.sig.generics.params.is_empty() {
        return syn::Error::new_spanned(
            &func.sig.generics,
            "#[pudding::law] functions cannot be generic",
        )
        .to_compile_error()
        .into();
    }
    if let syn::ReturnType::Type(_, ret_ty) = &func.sig.output {
        let is_unit = matches!(ret_ty.as_ref(), syn::Type::Tuple(t) if t.elems.is_empty());
        if !is_unit {
            return syn::Error::new_spanned(
                &func.sig.output,
                "#[pudding::law] functions must return `()`",
            )
            .to_compile_error()
            .into();
        }
    }

    let fn_ident = &func.sig.ident;
    let vis = &func.vis;
    let attrs = &func.attrs;
    let block = &func.block;
    let law_name = args.name.unwrap_or_else(|| fn_ident.to_string());
    let strict = args.strict;
    let proof_tokens = match args.proof {
        Some(ref p) => quote!(Some(#p)),
        None => quote!(None),
    };

    let mut param_names: Vec<String> = Vec::new();
    let mut param_pats: Vec<&syn::Pat> = Vec::new();
    let mut param_tys: Vec<Box<syn::Type>> = Vec::new();

    for (idx, input) in func.sig.inputs.iter().enumerate() {
        match input {
            FnArg::Typed(pat_ty) => {
                let name = match pat_ty.pat.as_ref() {
                    Pat::Ident(pi) => pi.ident.to_string(),
                    _ => format!("arg{idx}"),
                };
                param_names.push(name);
                param_pats.push(pat_ty.pat.as_ref());
                param_tys.push(pat_ty.ty.clone());
            }
            FnArg::Receiver(r) => {
                return syn::Error::new_spanned(r, "#[pudding::law] functions cannot take `self`")
                    .to_compile_error()
                    .into();
            }
        }
    }

    if param_pats.len() > 8 {
        return syn::Error::new_spanned(
            &func.sig.inputs,
            "#[pudding::law] supports at most 8 parameters",
        )
        .to_compile_error()
        .into();
    }

    let runner_body = if param_pats.is_empty() {
        quote! {
            ::pudding::runtime::run_unit_law(
                #law_name,
                concat!(module_path!(), "::", stringify!(#fn_ident)),
                file!(),
                line!(),
                #strict,
                #proof_tokens,
                || { #block },
            );
        }
    } else if param_pats.len() == 1 {
        let p0 = param_pats[0];
        let t0 = &param_tys[0];
        let n0 = &param_names[0];
        quote! {
            ::pudding::runtime::run_law::<#t0, _>(
                #law_name,
                concat!(module_path!(), "::", stringify!(#fn_ident)),
                file!(),
                line!(),
                #strict,
                #proof_tokens,
                &[#n0],
                |#p0: #t0| { #block },
            );
        }
    } else {
        let tuple_ty = quote! { ( #(#param_tys,)* ) };
        let tuple_pat = quote! { ( #(#param_pats,)* ) };
        quote! {
            ::pudding::runtime::run_law::<#tuple_ty, _>(
                #law_name,
                concat!(module_path!(), "::", stringify!(#fn_ident)),
                file!(),
                line!(),
                #strict,
                #proof_tokens,
                &[ #(#param_names),* ],
                |#tuple_pat: #tuple_ty| { #block },
            );
        }
    };

    let expanded = quote! {
        #(#attrs)*
        #[test]
        #vis fn #fn_ident() {
            #runner_body
        }
    };

    expanded.into()
}

/// Derives `pudding::Domain` for a struct or enum so it can be used as a law input.
#[proc_macro_derive(Domain)]
pub fn derive_domain(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = &input.ident;
    let mut generics = input.generics.clone();
    {
        let where_clause = generics.make_where_clause();
        for param in &input.generics.params {
            if let syn::GenericParam::Type(tp) = param {
                let ident = &tp.ident;
                where_clause
                    .predicates
                    .push(syn::parse_quote!(#ident: ::pudding::Domain));
            }
        }
    }
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let body = match &input.data {
        Data::Enum(data_enum) => {
            let variants: Vec<_> = data_enum.variants.iter().collect();
            if variants.is_empty() {
                return syn::Error::new_spanned(name, "cannot derive Domain for empty enum")
                    .to_compile_error()
                    .into();
            }
            let num_variants = variants.len();
            let first_unit_variant = variants.iter().find_map(|v| {
                matches!(v.fields, Fields::Unit).then_some(&v.ident)
            });
            let mut finite_arms = Vec::new();
            let mut sample_arms = Vec::new();
            let mut shrink_arms = Vec::new();

            for (idx, v) in variants.iter().enumerate() {
                let v_ident = &v.ident;
                let fallback_unit = first_unit_variant
                    .filter(|u| *u != v_ident)
                    .map(|u| quote! { __pudding_out.push(#name::#u); });
                match &v.fields {
                    Fields::Unit => {
                        finite_arms.push(quote! {
                            __pudding_total = __pudding_total.checked_add(1)?;
                            if __pudding_total > ::pudding::MAX_FINITE_ENUM {
                                return None;
                            }
                            __pudding_out.push(#name::#v_ident);
                        });
                        sample_arms.push(quote! {
                            #idx => #name::#v_ident,
                        });
                        shrink_arms.push(quote! {
                            #name::#v_ident => {
                                #fallback_unit
                            }
                        });
                    }
                    Fields::Unnamed(fields) => {
                        let tys: Vec<_> = fields.unnamed.iter().map(|f| &f.ty).collect();
                        let vars: Vec<_> = (0..tys.len())
                            .map(|i| format_ident!("__pudding_f_{i}"))
                            .collect();
                        let vec_idents: Vec<_> = (0..tys.len())
                            .map(|i| format_ident!("__pudding_vals_{i}"))
                            .collect();
                        let mut loop_body = quote! {
                            __pudding_out.push(#name::#v_ident( #(#vars.clone()),* ));
                        };
                        for (var, vec_ident) in vars.iter().zip(vec_idents.iter()).rev() {
                            loop_body = quote! {
                                for #var in &#vec_ident {
                                    #loop_body
                                }
                            };
                        }
                        finite_arms.push(quote! { {
                            #( let #vec_idents = <#tys as ::pudding::Domain>::finite_values()?; )*
                            let mut __pudding_vtotal: usize = 1;
                            #(
                                __pudding_vtotal = __pudding_vtotal.checked_mul(#vec_idents.len())?;
                                if __pudding_vtotal > ::pudding::MAX_FINITE_ENUM {
                                    return None;
                                }
                            )*
                            __pudding_total = __pudding_total.checked_add(__pudding_vtotal)?;
                            if __pudding_total > ::pudding::MAX_FINITE_ENUM {
                                return None;
                            }
                            #loop_body
                        } });
                        sample_arms.push(quote! {
                            #idx => #name::#v_ident(
                                #( <#tys as ::pudding::Domain>::sample(__pudding_rng, __pudding_index) ),*
                            ),
                        });
                        let mut field_shrinks = Vec::new();
                        for i in 0..vars.len() {
                            let target = &vars[i];
                            let args = vars.iter().enumerate().map(|(j, var)| {
                                if j == i {
                                    quote! { __pudding_cand }
                                } else {
                                    quote! { #var.clone() }
                                }
                            });
                            field_shrinks.push(quote! {
                                for __pudding_cand in ::pudding::Domain::shrink(#target) {
                                    __pudding_out.push(#name::#v_ident( #(#args),* ));
                                }
                            });
                        }
                        shrink_arms.push(quote! {
                            #name::#v_ident( #(#vars),* ) => {
                                #fallback_unit
                                #(#field_shrinks)*
                            }
                        });
                    }
                    Fields::Named(fields) => {
                        let f_idents: Vec<_> = fields
                            .named
                            .iter()
                            .map(|f| f.ident.as_ref().unwrap())
                            .collect();
                        let tys: Vec<_> = fields.named.iter().map(|f| &f.ty).collect();
                        let vars: Vec<_> = (0..tys.len())
                            .map(|i| format_ident!("__pudding_f_{i}"))
                            .collect();
                        let vec_idents: Vec<_> = (0..tys.len())
                            .map(|i| format_ident!("__pudding_vals_{i}"))
                            .collect();
                        let mut loop_body = quote! {
                            __pudding_out.push(#name::#v_ident { #(#f_idents: #vars.clone()),* });
                        };
                        for (var, vec_ident) in vars.iter().zip(vec_idents.iter()).rev() {
                            loop_body = quote! {
                                for #var in &#vec_ident {
                                    #loop_body
                                }
                            };
                        }
                        finite_arms.push(quote! { {
                            #( let #vec_idents = <#tys as ::pudding::Domain>::finite_values()?; )*
                            let mut __pudding_vtotal: usize = 1;
                            #(
                                __pudding_vtotal = __pudding_vtotal.checked_mul(#vec_idents.len())?;
                                if __pudding_vtotal > ::pudding::MAX_FINITE_ENUM {
                                    return None;
                                }
                            )*
                            __pudding_total = __pudding_total.checked_add(__pudding_vtotal)?;
                            if __pudding_total > ::pudding::MAX_FINITE_ENUM {
                                return None;
                            }
                            #loop_body
                        } });
                        sample_arms.push(quote! {
                            #idx => #name::#v_ident {
                                #( #f_idents: <#tys as ::pudding::Domain>::sample(__pudding_rng, __pudding_index) ),*
                            },
                        });
                        let mut field_shrinks = Vec::new();
                        for i in 0..vars.len() {
                            let target = &vars[i];
                            let assigns = f_idents.iter().zip(vars.iter()).enumerate().map(
                                |(j, (fi, var))| {
                                    if j == i {
                                        quote! { #fi: __pudding_cand }
                                    } else {
                                        quote! { #fi: #var.clone() }
                                    }
                                },
                            );
                            field_shrinks.push(quote! {
                                for __pudding_cand in ::pudding::Domain::shrink(#target) {
                                    __pudding_out.push(#name::#v_ident { #(#assigns),* });
                                }
                            });
                        }
                        shrink_arms.push(quote! {
                            #name::#v_ident { #(#f_idents: #vars),* } => {
                                #fallback_unit
                                #(#field_shrinks)*
                            }
                        });
                    }
                }
            }

            quote! {
                fn finite_values() -> Option<Vec<Self>> {
                    let mut __pudding_out = Vec::new();
                    let mut __pudding_total: usize = 0;
                    #(#finite_arms)*
                    Some(__pudding_out)
                }

                fn sample(__pudding_rng: &mut ::pudding::Rng, __pudding_index: usize) -> Self {
                    let __pudding_pick = if __pudding_index < #num_variants {
                        __pudding_index
                    } else {
                        __pudding_rng.next_index(#num_variants)
                    };
                    match __pudding_pick {
                        #(#sample_arms)*
                        _ => unreachable!(),
                    }
                }

                fn shrink(&self) -> Vec<Self> {
                    let mut __pudding_out = Vec::new();
                    match self {
                        #(#shrink_arms)*
                    }
                    __pudding_out
                }
            }
        }
        Data::Struct(data_struct) => match &data_struct.fields {
            Fields::Unit => quote! {
                fn finite_values() -> Option<Vec<Self>> { Some(vec![#name]) }
                fn sample(_rng: &mut ::pudding::Rng, _index: usize) -> Self { #name }
            },
            Fields::Named(fields) => {
                let f_idents: Vec<_> = fields
                    .named
                    .iter()
                    .map(|f| f.ident.as_ref().unwrap())
                    .collect();
                let tys: Vec<_> = fields.named.iter().map(|f| &f.ty).collect();
                let vars: Vec<_> = (0..tys.len())
                    .map(|i| format_ident!("__pudding_f_{i}"))
                    .collect();
                let vec_idents: Vec<_> = (0..tys.len())
                    .map(|i| format_ident!("__pudding_vals_{i}"))
                    .collect();
                let mut loop_body = quote! {
                    __pudding_out.push(#name { #(#f_idents: #vars.clone()),* });
                };
                for (var, vec_ident) in vars.iter().zip(vec_idents.iter()).rev() {
                    loop_body = quote! {
                        for #var in &#vec_ident {
                            #loop_body
                        }
                    };
                }
                let shrink_arms: Vec<_> = f_idents
                    .iter()
                    .map(|fi| {
                        quote! {
                            for __pudding_cand in ::pudding::Domain::shrink(&self.#fi) {
                                let mut __pudding_next = self.clone();
                                __pudding_next.#fi = __pudding_cand;
                                __pudding_out.push(__pudding_next);
                            }
                        }
                    })
                    .collect();
                quote! {
                    fn finite_values() -> Option<Vec<Self>> {
                        #( let #vec_idents = <#tys as ::pudding::Domain>::finite_values()?; )*
                        let mut __pudding_total: usize = 1;
                        #(
                            __pudding_total = __pudding_total.checked_mul(#vec_idents.len())?;
                            if __pudding_total > ::pudding::MAX_FINITE_ENUM {
                                return None;
                            }
                        )*
                        let mut __pudding_out = Vec::with_capacity(__pudding_total);
                        #loop_body
                        Some(__pudding_out)
                    }

                    fn sample(__pudding_rng: &mut ::pudding::Rng, __pudding_index: usize) -> Self {
                        #name {
                            #( #f_idents: <#tys as ::pudding::Domain>::sample(__pudding_rng, __pudding_index) ),*
                        }
                    }

                    fn shrink(&self) -> Vec<Self> {
                        let mut __pudding_out = Vec::new();
                        #(#shrink_arms)*
                        __pudding_out
                    }
                }
            }
            Fields::Unnamed(fields) => {
                let tys: Vec<_> = fields.unnamed.iter().map(|f| &f.ty).collect();
                let vars: Vec<_> = (0..tys.len())
                    .map(|i| format_ident!("__pudding_f_{i}"))
                    .collect();
                let vec_idents: Vec<_> = (0..tys.len())
                    .map(|i| format_ident!("__pudding_vals_{i}"))
                    .collect();
                let mut loop_body = quote! {
                    __pudding_out.push(#name( #(#vars.clone()),* ));
                };
                for (var, vec_ident) in vars.iter().zip(vec_idents.iter()).rev() {
                    loop_body = quote! {
                        for #var in &#vec_ident {
                            #loop_body
                        }
                    };
                }
                let shrink_arms: Vec<_> = (0..tys.len())
                    .map(|i| {
                        let idx = syn::Index::from(i);
                        quote! {
                            for __pudding_cand in ::pudding::Domain::shrink(&self.#idx) {
                                let mut __pudding_next = self.clone();
                                __pudding_next.#idx = __pudding_cand;
                                __pudding_out.push(__pudding_next);
                            }
                        }
                    })
                    .collect();
                quote! {
                    fn finite_values() -> Option<Vec<Self>> {
                        #( let #vec_idents = <#tys as ::pudding::Domain>::finite_values()?; )*
                        let mut __pudding_total: usize = 1;
                        #(
                            __pudding_total = __pudding_total.checked_mul(#vec_idents.len())?;
                            if __pudding_total > ::pudding::MAX_FINITE_ENUM {
                                return None;
                            }
                        )*
                        let mut __pudding_out = Vec::with_capacity(__pudding_total);
                        #loop_body
                        Some(__pudding_out)
                    }

                    fn sample(__pudding_rng: &mut ::pudding::Rng, __pudding_index: usize) -> Self {
                        #name( #( <#tys as ::pudding::Domain>::sample(__pudding_rng, __pudding_index) ),* )
                    }

                    fn shrink(&self) -> Vec<Self> {
                        let mut __pudding_out = Vec::new();
                        #(#shrink_arms)*
                        __pudding_out
                    }
                }
            }
        },
        Data::Union(u) => {
            return syn::Error::new_spanned(u.union_token, "cannot derive Domain for unions")
                .to_compile_error()
                .into();
        }
    };

    let expanded = quote! {
        impl #impl_generics ::pudding::Domain for #name #ty_generics #where_clause {
            #body
        }
    };
    expanded.into()
}
