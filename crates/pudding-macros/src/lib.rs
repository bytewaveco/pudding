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
    let mut param_idents: Vec<Ident> = Vec::new();
    let mut param_tys: Vec<Box<syn::Type>> = Vec::new();

    for (idx, input) in func.sig.inputs.iter().enumerate() {
        match input {
            FnArg::Typed(pat_ty) => {
                let ident = match pat_ty.pat.as_ref() {
                    Pat::Ident(pi) => pi.ident.clone(),
                    _ => format_ident!("__arg{idx}"),
                };
                param_names.push(ident.to_string());
                param_idents.push(ident);
                param_tys.push(pat_ty.ty.clone());
            }
            FnArg::Receiver(r) => {
                return syn::Error::new_spanned(r, "#[pudding::law] functions cannot take `self`")
                    .to_compile_error()
                    .into();
            }
        }
    }

    let runner_body = if param_idents.is_empty() {
        quote! {
            ::pudding::runtime::run_unit_law(
                #law_name,
                file!(),
                line!(),
                #strict,
                #proof_tokens,
                || { #block },
            );
        }
    } else if param_idents.len() == 1 {
        let p0 = &param_idents[0];
        let t0 = &param_tys[0];
        let n0 = &param_names[0];
        quote! {
            ::pudding::runtime::run_law::<#t0, _>(
                #law_name,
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
        let tuple_pat = quote! { ( #(#param_idents,)* ) };
        quote! {
            ::pudding::runtime::run_law::<#tuple_ty, _>(
                #law_name,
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
    let generics = &input.generics;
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
            let mut finite_arms = Vec::new();
            let mut sample_arms = Vec::new();

            for (idx, v) in variants.iter().enumerate() {
                let v_ident = &v.ident;
                match &v.fields {
                    Fields::Unit => {
                        finite_arms.push(quote! {
                            out.push(#name::#v_ident);
                        });
                        sample_arms.push(quote! {
                            #idx => #name::#v_ident,
                        });
                    }
                    Fields::Unnamed(fields) => {
                        let tys: Vec<_> = fields.unnamed.iter().map(|f| &f.ty).collect();
                        let vars: Vec<_> = (0..tys.len()).map(|i| format_ident!("__f{i}")).collect();
                        let mut loop_body = quote! {
                            out.push(#name::#v_ident( #(#vars.clone()),* ));
                        };
                        for (var, ty) in vars.iter().zip(tys.iter()).rev() {
                            let vec_ident = format_ident!("__vals_{var}");
                            loop_body = quote! {
                                let #vec_ident = <#ty as ::pudding::Domain>::finite_values()?;
                                for #var in &#vec_ident {
                                    #loop_body
                                }
                            };
                        }
                        finite_arms.push(quote! { { #loop_body } });
                        sample_arms.push(quote! {
                            #idx => #name::#v_ident(
                                #( <#tys as ::pudding::Domain>::sample(rng, index) ),*
                            ),
                        });
                    }
                    Fields::Named(fields) => {
                        let f_idents: Vec<_> = fields
                            .named
                            .iter()
                            .map(|f| f.ident.as_ref().unwrap())
                            .collect();
                        let tys: Vec<_> = fields.named.iter().map(|f| &f.ty).collect();
                        let mut loop_body = quote! {
                            out.push(#name::#v_ident { #(#f_idents: #f_idents.clone()),* });
                        };
                        for (fi, ty) in f_idents.iter().zip(tys.iter()).rev() {
                            let vec_ident = format_ident!("__vals_{fi}");
                            loop_body = quote! {
                                let #vec_ident = <#ty as ::pudding::Domain>::finite_values()?;
                                for #fi in &#vec_ident {
                                    #loop_body
                                }
                            };
                        }
                        finite_arms.push(quote! { { #loop_body } });
                        sample_arms.push(quote! {
                            #idx => #name::#v_ident {
                                #( #f_idents: <#tys as ::pudding::Domain>::sample(rng, index) ),*
                            },
                        });
                    }
                }
            }

            quote! {
                fn finite_values() -> Option<Vec<Self>> {
                    let mut out = Vec::new();
                    #(#finite_arms)*
                    if out.len() > ::pudding::MAX_FINITE_ENUM {
                        return None;
                    }
                    Some(out)
                }

                fn sample(rng: &mut ::pudding::Rng, index: usize) -> Self {
                    let pick = if index < #num_variants {
                        index
                    } else {
                        rng.next_index(#num_variants)
                    };
                    match pick {
                        #(#sample_arms)*
                        _ => unreachable!(),
                    }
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
                let mut loop_body = quote! {
                    if out.len() >= ::pudding::MAX_FINITE_ENUM {
                        return None;
                    }
                    out.push(#name { #(#f_idents: #f_idents.clone()),* });
                };
                for (fi, ty) in f_idents.iter().zip(tys.iter()).rev() {
                    let vec_ident = format_ident!("__vals_{fi}");
                    loop_body = quote! {
                        let #vec_ident = <#ty as ::pudding::Domain>::finite_values()?;
                        for #fi in &#vec_ident {
                            #loop_body
                        }
                    };
                }
                let shrink_arms: Vec<_> = f_idents
                    .iter()
                    .map(|fi| {
                        quote! {
                            for cand in ::pudding::Domain::shrink(&self.#fi) {
                                let mut next = self.clone();
                                next.#fi = cand;
                                out.push(next);
                            }
                        }
                    })
                    .collect();
                quote! {
                    fn finite_values() -> Option<Vec<Self>> {
                        let mut out = Vec::new();
                        #loop_body
                        Some(out)
                    }

                    fn sample(rng: &mut ::pudding::Rng, index: usize) -> Self {
                        #name {
                            #( #f_idents: <#tys as ::pudding::Domain>::sample(rng, index) ),*
                        }
                    }

                    fn shrink(&self) -> Vec<Self> {
                        let mut out = Vec::new();
                        #(#shrink_arms)*
                        out
                    }
                }
            }
            Fields::Unnamed(fields) => {
                let tys: Vec<_> = fields.unnamed.iter().map(|f| &f.ty).collect();
                let vars: Vec<_> = (0..tys.len()).map(|i| format_ident!("__f{i}")).collect();
                let mut loop_body = quote! {
                    if out.len() >= ::pudding::MAX_FINITE_ENUM {
                        return None;
                    }
                    out.push(#name( #(#vars.clone()),* ));
                };
                for (var, ty) in vars.iter().zip(tys.iter()).rev() {
                    let vec_ident = format_ident!("__vals_{var}");
                    loop_body = quote! {
                        let #vec_ident = <#ty as ::pudding::Domain>::finite_values()?;
                        for #var in &#vec_ident {
                            #loop_body
                        }
                    };
                }
                quote! {
                    fn finite_values() -> Option<Vec<Self>> {
                        let mut out = Vec::new();
                        #loop_body
                        Some(out)
                    }

                    fn sample(rng: &mut ::pudding::Rng, index: usize) -> Self {
                        #name( #( <#tys as ::pudding::Domain>::sample(rng, index) ),* )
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
