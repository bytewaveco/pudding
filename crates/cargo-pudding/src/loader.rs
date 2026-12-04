use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use syn::{
    Attribute, Expr, GenericArgument, Item, ItemConst, ItemEnum, ItemFn, ItemImpl, ItemStruct,
    ItemType, Meta, PathArguments, Token, Type, UseTree,
};

#[derive(Debug, Clone)]
pub struct LawMeta {
    pub fn_name: String,
    pub display_name: String,
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub line: usize,
    pub proof: Option<String>,
    pub strict: bool,
    pub item: ItemFn,
}

#[derive(Debug, Clone)]
pub struct FnEntry {
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub owner_type: Option<String>,
    pub item: ItemFn,
}

#[derive(Debug, Clone)]
pub struct StructEntry {
    pub fields: Vec<(String, Type)>,
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub derived_partial_eq: bool,
    pub derived_clone: bool,
}

#[derive(Debug, Clone)]
pub enum EnumVariantFields {
    Unit,
    Tuple(Vec<Type>),
    Struct(Vec<(String, Type)>),
}

#[derive(Debug, Clone)]
pub struct EnumVariantDef {
    pub name: String,
    pub fields: EnumVariantFields,
}

#[derive(Debug, Clone)]
pub struct EnumEntry {
    pub variants: Vec<EnumVariantDef>,
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub derived_partial_eq: bool,
    pub derived_clone: bool,
}

#[derive(Debug, Clone)]
pub struct ConstEntry {
    pub ty: Type,
    pub expr: Expr,
    pub file: PathBuf,
    pub module_path: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct FromImplEntry {
    pub src_ty: Type,
    pub dst_ty: Type,
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub item: ItemFn,
}

#[derive(Debug, Default)]
pub struct CrateIndex {
    pub root: PathBuf,
    pub crate_name: String,
    /// Per-file crate prefix (`""` for the primary crate, `"dep_crate"` for workspace deps).
    pub file_crate: HashMap<PathBuf, String>,
    /// Functions indexed by fully qualified path (e.g. `pages::page_count` or `dep::pages::page_count`).
    pub fns_by_path: HashMap<String, FnEntry>,
    pub ambiguous_fns: HashSet<String>,
    /// Functions indexed by bare name (for unambiguous lookup).
    pub fns_by_name: HashMap<String, Vec<String>>,
    /// Inherent methods indexed by canonical `TypePath::method`.
    pub methods: HashMap<String, FnEntry>,
    pub ambiguous_methods: HashSet<String>,
    /// Types with manual `impl PartialEq` or `impl Clone` (bare or qualified names).
    pub manual_partial_eq: HashSet<String>,
    pub manual_clone: HashSet<String>,
    /// `impl From<Src> for Dst` definitions discovered across indexed crates.
    pub from_impls: Vec<FromImplEntry>,
    /// Type aliases indexed by module-qualified path and bare name.
    pub type_aliases: HashMap<String, Type>,
    pub type_aliases_by_name: HashMap<String, Vec<Type>>,
    /// Struct definitions indexed by canonical qualified path (e.g. `orders::Order`).
    pub structs: HashMap<String, StructEntry>,
    pub structs_by_name: HashMap<String, Vec<String>>,
    /// Enum definitions indexed by canonical qualified path (e.g. `orders::OrderStatus`).
    pub enums: HashMap<String, EnumEntry>,
    pub enums_by_name: HashMap<String, Vec<String>>,
    /// Consts by qualified path and unambiguous bare name.
    pub consts: HashMap<String, ConstEntry>,
    pub ambiguous_consts: HashSet<String>,
    pub consts_by_name: HashMap<String, Vec<String>>,
    /// Per-module `use` alias map: module_key -> (local_name -> target_path).
    pub imports: HashMap<String, HashMap<String, String>>,
    /// All discovered `#[law]` / `#[pudding::law]` functions.
    pub laws: Vec<LawMeta>,
    /// Parse errors encountered.
    pub parse_errors: Vec<String>,
}

impl CrateIndex {
    pub fn load(root: &Path) -> Result<Self, String> {
        let root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
        let crate_name = detect_crate_name(&root);
        let mut idx = CrateIndex {
            root: root.clone(),
            crate_name,
            ..Default::default()
        };

        let mut primary_files = Vec::new();
        if root.is_file() && root.extension().is_some_and(|e| e == "rs") {
            primary_files.push(root.clone());
        } else {
            collect_rs_files(&root, &mut primary_files);
        }
        primary_files.sort();

        for file in primary_files {
            idx.index_file(&root, &file, "", true);
        }

        // Also index local workspace dependency crates (src/ only, no laws) via `cargo metadata`
        // so laws in one workspace member can prove production functions in another.
        if root.is_dir() {
            for (dep_crate, dep_root) in discover_workspace_deps(&root, &idx.crate_name) {
                let src_dir = dep_root.join("src");
                if !src_dir.is_dir() {
                    continue;
                }
                let mut dep_files = Vec::new();
                collect_rs_files(&src_dir, &mut dep_files);
                dep_files.sort();
                for file in dep_files {
                    idx.index_file(&dep_root, &file, &dep_crate, false);
                }
            }
        }

        Ok(idx)
    }

    fn index_file(&mut self, crate_root: &Path, file: &Path, crate_prefix: &str, collect_laws: bool) {
        let src = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                self.parse_errors
                    .push(format!("could not read {}: {e}", file.display()));
                return;
            }
        };
        let parsed = match syn::parse_file(&src) {
            Ok(f) => f,
            Err(e) => {
                self.parse_errors
                    .push(format!("parse error in {}: {e}", file.display()));
                return;
            }
        };
        let mut mod_path = Vec::new();
        if !crate_prefix.is_empty() {
            mod_path.push(crate_prefix.to_string());
        }
        mod_path.extend(infer_module_path(crate_root, file));
        self.file_crate
            .insert(file.to_path_buf(), crate_prefix.to_string());
        self.index_items(file, &mod_path, &parsed.items, collect_laws);
    }

    fn index_items(
        &mut self,
        file: &Path,
        mod_path: &[String],
        items: &[Item],
        collect_laws: bool,
    ) {
        let mod_key = module_key(file, mod_path);

        for item in items {
            match item {
                Item::Use(u) => {
                    let mut pairs = Vec::new();
                    flatten_use_tree(&u.tree, Vec::new(), &mut pairs);
                    let map = self.imports.entry(mod_key.clone()).or_default();
                    for (alias, raw_path) in pairs {
                        let resolved = resolve_relative_use_path(mod_path, &raw_path);
                        map.insert(alias, resolved);
                    }
                }
                Item::Type(ItemType { ident, ty, .. }) => {
                    let q = qualify(mod_path, &ident.to_string());
                    self.type_aliases.insert(q, (**ty).clone());
                    self.type_aliases_by_name
                        .entry(ident.to_string())
                        .or_default()
                        .push((**ty).clone());
                }
                Item::Const(ItemConst {
                    ident, ty, expr, ..
                }) => {
                    let name = ident.to_string();
                    let entry = ConstEntry {
                        ty: (**ty).clone(),
                        expr: (**expr).clone(),
                        file: file.to_path_buf(),
                        module_path: mod_path.to_vec(),
                    };
                    let q = qualify(mod_path, &name);
                    if self.ambiguous_consts.contains(&q) || self.consts.contains_key(&q) {
                        self.consts.remove(&q);
                        self.ambiguous_consts.insert(q);
                    } else {
                        self.consts.insert(q.clone(), entry);
                        self.consts_by_name.entry(name).or_default().push(q);
                    }
                }
                Item::Struct(ItemStruct {
                    attrs,
                    ident,
                    generics,
                    fields,
                    ..
                }) => {
                    if !generics.params.is_empty() {
                        continue;
                    }
                    let mut named = Vec::new();
                    let mut supported = true;
                    match fields {
                        syn::Fields::Named(nf) => {
                            for f in &nf.named {
                                if let Some(fi) = &f.ident {
                                    named.push((fi.to_string(), f.ty.clone()));
                                }
                            }
                        }
                        syn::Fields::Unit => {}
                        syn::Fields::Unnamed(_) => {
                            supported = false;
                        }
                    }
                    if supported {
                        let name = ident.to_string();
                        let q = qualify(mod_path, &name);
                        self.structs.insert(
                            q.clone(),
                            StructEntry {
                                fields: named,
                                file: file.to_path_buf(),
                                module_path: mod_path.to_vec(),
                                derived_partial_eq: has_derive(attrs, "PartialEq"),
                                derived_clone: has_derive(attrs, "Clone"),
                            },
                        );
                        let list = self.structs_by_name.entry(name).or_default();
                        if !list.contains(&q) {
                            list.push(q);
                        }
                    }
                }
                Item::Enum(ItemEnum {
                    attrs,
                    ident,
                    generics,
                    variants,
                    ..
                }) => {
                    if !generics.params.is_empty() {
                        continue;
                    }
                    let mut defs = Vec::with_capacity(variants.len());
                    for v in variants {
                        let fields = match &v.fields {
                            syn::Fields::Unit => EnumVariantFields::Unit,
                            syn::Fields::Unnamed(uf) => EnumVariantFields::Tuple(
                                uf.unnamed.iter().map(|f| f.ty.clone()).collect(),
                            ),
                            syn::Fields::Named(nf) => EnumVariantFields::Struct(
                                nf.named
                                    .iter()
                                    .filter_map(|f| {
                                        f.ident.as_ref().map(|i| (i.to_string(), f.ty.clone()))
                                    })
                                    .collect(),
                            ),
                        };
                        defs.push(EnumVariantDef {
                            name: v.ident.to_string(),
                            fields,
                        });
                    }
                    let name = ident.to_string();
                    let q = qualify(mod_path, &name);
                    self.enums.insert(
                        q.clone(),
                        EnumEntry {
                            variants: defs,
                            file: file.to_path_buf(),
                            module_path: mod_path.to_vec(),
                            derived_partial_eq: has_derive(attrs, "PartialEq"),
                            derived_clone: has_derive(attrs, "Clone"),
                        },
                    );
                    let list = self.enums_by_name.entry(name).or_default();
                    if !list.contains(&q) {
                        list.push(q);
                    }
                }
                Item::Fn(func) => {
                    match parse_law_attr(&func.attrs) {
                        Ok(Some(law_attr)) => {
                            if collect_laws {
                                let fn_name = func.sig.ident.to_string();
                                let display_name = law_attr.name.unwrap_or_else(|| fn_name.clone());
                                let line = func.sig.ident.span().start().line;
                                self.laws.push(LawMeta {
                                    fn_name,
                                    display_name,
                                    file: file.to_path_buf(),
                                    module_path: mod_path.to_vec(),
                                    line,
                                    proof: law_attr.proof,
                                    strict: law_attr.strict,
                                    item: func.clone(),
                                });
                            }
                        }
                        Err(err) => {
                            self.parse_errors.push(format!("{}: {err}", file.display()));
                        }
                        Ok(None) => {
                            let name = func.sig.ident.to_string();
                            let q = qualify(mod_path, &name);
                            if self.ambiguous_fns.contains(&q) || self.fns_by_path.contains_key(&q)
                            {
                                self.fns_by_path.remove(&q);
                                self.ambiguous_fns.insert(q);
                            } else {
                                self.fns_by_path.insert(
                                    q.clone(),
                                    FnEntry {
                                        file: file.to_path_buf(),
                                        module_path: mod_path.to_vec(),
                                        owner_type: None,
                                        item: func.clone(),
                                    },
                                );
                                self.fns_by_name.entry(name).or_default().push(q);
                            }
                        }
                    }
                }
                Item::Impl(ItemImpl {
                    generics,
                    trait_,
                    self_ty,
                    items: impl_items,
                    ..
                }) => {
                    if trait_.is_none() {
                        if !generics.params.is_empty() || type_has_generic_args(self_ty) {
                            continue;
                        }
                        if let Some(ty_segs) = type_path_segs(self_ty) {
                            let (norm, rooted) = self.normalize_path_flagged(file, mod_path, &ty_segs);
                            let q_ty = if rooted {
                                norm.join("::")
                            } else {
                                qualify(mod_path, &norm.join("::"))
                            };
                            for ii in impl_items {
                                if let syn::ImplItem::Fn(m) = ii {
                                    let m_name = m.sig.ident.to_string();
                                    let item_fn = ItemFn {
                                        attrs: m.attrs.clone(),
                                        vis: m.vis.clone(),
                                        sig: m.sig.clone(),
                                        block: Box::new(m.block.clone()),
                                    };
                                    let entry = FnEntry {
                                        file: file.to_path_buf(),
                                        module_path: mod_path.to_vec(),
                                        owner_type: Some(q_ty.clone()),
                                        item: item_fn,
                                    };
                                    let mkey = format!("{q_ty}::{m_name}");
                                    if self.ambiguous_methods.contains(&mkey)
                                        || self.methods.contains_key(&mkey)
                                    {
                                        self.methods.remove(&mkey);
                                        self.ambiguous_methods.insert(mkey);
                                    } else {
                                        self.methods.insert(mkey, entry);
                                    }
                                }
                            }
                        }
                    } else if let Some((_, trait_path, _)) = trait_
                        && let Some(last) = trait_path.segments.last()
                    {
                        let tname = last.ident.to_string();
                        if tname == "PartialEq"
                            && let Some(ty_segs) = type_path_segs(self_ty)
                        {
                            let (norm, rooted) = self.normalize_path_flagged(file, mod_path, &ty_segs);
                            let q_ty = if rooted {
                                norm.join("::")
                            } else {
                                qualify(mod_path, &norm.join("::"))
                            };
                            self.manual_partial_eq.insert(q_ty);
                            if let Some(bare) = ty_segs.last() {
                                self.manual_partial_eq.insert(bare.clone());
                            }
                        } else if tname == "Clone"
                            && let Some(ty_segs) = type_path_segs(self_ty)
                        {
                            let (norm, rooted) = self.normalize_path_flagged(file, mod_path, &ty_segs);
                            let q_ty = if rooted {
                                norm.join("::")
                            } else {
                                qualify(mod_path, &norm.join("::"))
                            };
                            self.manual_clone.insert(q_ty);
                            if let Some(bare) = ty_segs.last() {
                                self.manual_clone.insert(bare.clone());
                            }
                        } else if tname == "From"
                            && generics.params.is_empty()
                            && let PathArguments::AngleBracketed(ab) = &last.arguments
                            && ab.args.len() == 1
                            && let GenericArgument::Type(src_ty) = &ab.args[0]
                        {
                            for ii in impl_items {
                                if let syn::ImplItem::Fn(m) = ii
                                    && m.sig.ident == "from"
                                {
                                    let item_fn = ItemFn {
                                        attrs: m.attrs.clone(),
                                        vis: m.vis.clone(),
                                        sig: m.sig.clone(),
                                        block: Box::new(m.block.clone()),
                                    };
                                    self.from_impls.push(FromImplEntry {
                                        src_ty: src_ty.clone(),
                                        dst_ty: (**self_ty).clone(),
                                        file: file.to_path_buf(),
                                        module_path: mod_path.to_vec(),
                                        item: item_fn,
                                    });
                                }
                            }
                        }
                    }
                }
                Item::Mod(m) => {
                    if let Some((_, sub_items)) = &m.content {
                        let mut sub_path = mod_path.to_vec();
                        sub_path.push(m.ident.to_string());
                        self.index_items(file, &sub_path, sub_items, collect_laws);
                    }
                }
                _ => {}
            }
        }
    }

    pub fn has_derived_partial_eq(&self, canonical_ty: &str) -> bool {
        let bare = canonical_ty.rsplit("::").next().unwrap_or(canonical_ty);
        if self.manual_partial_eq.contains(canonical_ty) || self.manual_partial_eq.contains(bare) {
            return false;
        }
        if let Some(st) = self.structs.get(canonical_ty) {
            return st.derived_partial_eq;
        }
        if let Some(en) = self.enums.get(canonical_ty) {
            return en.derived_partial_eq;
        }
        false
    }

    pub fn has_derived_clone(&self, canonical_ty: &str) -> bool {
        let bare = canonical_ty.rsplit("::").next().unwrap_or(canonical_ty);
        if self.manual_clone.contains(canonical_ty) || self.manual_clone.contains(bare) {
            return false;
        }
        if let Some(st) = self.structs.get(canonical_ty) {
            return st.derived_clone;
        }
        if let Some(en) = self.enums.get(canonical_ty) {
            return en.derived_clone;
        }
        false
    }

    pub fn resolve_method(&self, canonical_ty: &str, method: &str) -> Option<&FnEntry> {
        let qkey = format!("{canonical_ty}::{method}");
        if self.ambiguous_methods.contains(&qkey) {
            return None;
        }
        self.methods.get(&qkey)
    }

    pub fn resolve_struct(
        &self,
        file: &Path,
        mod_path: &[String],
        path_segs: &[String],
    ) -> Result<Option<String>, String> {
        if path_segs.is_empty() {
            return Ok(None);
        }
        let (cleaned, rooted) = self.normalize_path_flagged(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if !rooted {
            let local = qualify(mod_path, &key);
            if self.structs.contains_key(&local) {
                return Ok(Some(local));
            }
        }
        if self.structs.contains_key(&key) {
            return Ok(Some(key));
        }
        if path_segs.len() == 1 {
            let name = &path_segs[0];
            if let Some(candidates) = self.structs_by_name.get(name) {
                if candidates.len() == 1 {
                    return Ok(Some(candidates[0].clone()));
                }
                if candidates.len() > 1 {
                    return Err(format!(
                        "ambiguous struct `{name}` across multiple modules (import or qualify it)"
                    ));
                }
            }
        }
        Ok(None)
    }

    pub fn resolve_enum(
        &self,
        file: &Path,
        mod_path: &[String],
        path_segs: &[String],
    ) -> Result<Option<String>, String> {
        if path_segs.is_empty() {
            return Ok(None);
        }
        let (cleaned, rooted) = self.normalize_path_flagged(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if !rooted {
            let local = qualify(mod_path, &key);
            if self.enums.contains_key(&local) {
                return Ok(Some(local));
            }
        }
        if self.enums.contains_key(&key) {
            return Ok(Some(key));
        }
        if path_segs.len() == 1 {
            let name = &path_segs[0];
            if let Some(candidates) = self.enums_by_name.get(name) {
                if candidates.len() == 1 {
                    return Ok(Some(candidates[0].clone()));
                }
                if candidates.len() > 1 {
                    return Err(format!(
                        "ambiguous enum `{name}` across multiple modules (import or qualify it)"
                    ));
                }
            }
        }
        Ok(None)
    }

    pub fn resolve_fn(&self, file: &Path, mod_path: &[String], path_segs: &[String]) -> Option<&FnEntry> {
        if path_segs.is_empty() {
            return None;
        }
        let (cleaned, rooted) = self.normalize_path_flagged(file, mod_path, path_segs);
        let key = cleaned.join("::");
        // Check same module first for relative paths so crate root never shadows local fns.
        if !rooted {
            let local = qualify(mod_path, &key);
            if self.ambiguous_fns.contains(&local) {
                return None;
            }
            if let Some(e) = self.fns_by_path.get(&local) {
                return Some(e);
            }
        }
        if self.ambiguous_fns.contains(&key) {
            return None;
        }
        if let Some(e) = self.fns_by_path.get(&key) {
            return Some(e);
        }
        // Check inherent associated function `Type::fn`, preserving rootedness of the type prefix.
        if cleaned.len() >= 2 {
            let ty_segs = &cleaned[..cleaned.len() - 1];
            let fn_name = &cleaned[cleaned.len() - 1];
            let resolved_ty = if rooted {
                let ty_key = ty_segs.join("::");
                if self.structs.contains_key(&ty_key) || self.enums.contains_key(&ty_key) {
                    Some(ty_key)
                } else {
                    None
                }
            } else if let Ok(Some(st_key)) = self.resolve_struct(file, mod_path, ty_segs) {
                Some(st_key)
            } else if let Ok(Some(en_key)) = self.resolve_enum(file, mod_path, ty_segs) {
                Some(en_key)
            } else {
                None
            };
            if let Some(ty_key) = resolved_ty
                && let Some(e) = self.resolve_method(&ty_key, fn_name)
            {
                return Some(e);
            }
        }
        // Check unambiguous bare name if single segment
        if path_segs.len() == 1 {
            let name = &path_segs[0];
            if let Some(candidates) = self.fns_by_name.get(name)
                && candidates.len() == 1
            {
                return self.fns_by_path.get(&candidates[0]);
            }
        }
        None
    }

    pub fn resolve_type_alias(&self, file: &Path, mod_path: &[String], path_segs: &[String]) -> Option<&Type> {
        if path_segs.is_empty() {
            return None;
        }
        let (cleaned, rooted) = self.normalize_path_flagged(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if !rooted {
            let local = qualify(mod_path, &key);
            if let Some(t) = self.type_aliases.get(&local) {
                return Some(t);
            }
        }
        if let Some(t) = self.type_aliases.get(&key) {
            return Some(t);
        }
        if path_segs.len() == 1
            && let Some(list) = self.type_aliases_by_name.get(&path_segs[0])
            && list.len() == 1
        {
            return list.first();
        }
        None
    }

    pub fn resolve_const(&self, file: &Path, mod_path: &[String], path_segs: &[String]) -> Option<&ConstEntry> {
        let (cleaned, rooted) = self.normalize_path_flagged(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if !rooted {
            let local = qualify(mod_path, &key);
            if self.ambiguous_consts.contains(&local) {
                return None;
            }
            if let Some(c) = self.consts.get(&local) {
                return Some(c);
            }
        }
        if self.ambiguous_consts.contains(&key) {
            return None;
        }
        if let Some(c) = self.consts.get(&key) {
            return Some(c);
        }
        if path_segs.len() == 1
            && let Some(candidates) = self.consts_by_name.get(&path_segs[0])
            && candidates.len() == 1
        {
            return self.consts.get(&candidates[0]);
        }
        None
    }

    /// Scope-only constant lookup for `Pat::Ident`: only resolves constants in the current
    /// module or explicitly imported into it (never arbitrary unimported constants in other modules).
    pub fn resolve_const_in_scope(
        &self,
        file: &Path,
        mod_path: &[String],
        name: &str,
    ) -> Option<&ConstEntry> {
        let segs = [name.to_string()];
        let (cleaned, rooted) = self.normalize_path_flagged(file, mod_path, &segs);
        let key = cleaned.join("::");
        if !rooted {
            let local = qualify(mod_path, &key);
            if self.ambiguous_consts.contains(&local) {
                return None;
            }
            return self.consts.get(&local);
        }
        if self.ambiguous_consts.contains(&key) {
            return None;
        }
        self.consts.get(&key)
    }

    fn normalize_path_flagged(
        &self,
        file: &Path,
        mod_path: &[String],
        segs: &[String],
    ) -> (Vec<String>, bool) {
        let first = segs[0].as_str();
        let file_prefix = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        if first == "crate" {
            let mut out = target_root(file_prefix, mod_path);
            out.extend_from_slice(&segs[1..]);
            return (out, true);
        }
        if !self.crate_name.is_empty() && first == self.crate_name {
            return (segs[1..].to_vec(), true);
        }
        if first == "self" {
            let mut out = mod_path.to_vec();
            out.extend_from_slice(&segs[1..]);
            return (out, true);
        }
        if first == "super" {
            let mut out = mod_path.to_vec();
            let mut rest = segs;
            while rest.first().map(String::as_str) == Some("super") {
                out.pop();
                rest = &rest[1..];
            }
            out.extend_from_slice(rest);
            return (out, true);
        }
        // Only check imports in the current module (in Rust, inline child mods do NOT inherit parent `use`s).
        let key = module_key(file, mod_path);
        if let Some(imps) = self.imports.get(&key)
            && let Some(target) = imps.get(first)
        {
            let mut out: Vec<String> = if let Some(rest) = target.strip_prefix("crate::") {
                let mut v = target_root(file_prefix, mod_path);
                v.extend(rest.split("::").filter(|s| !s.is_empty()).map(String::from));
                v
            } else {
                let stripped = strip_crate_prefix(target, &self.crate_name);
                stripped
                    .split("::")
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .collect()
            };
            out.extend_from_slice(&segs[1..]);
            return (out, true);
        }
        (segs.to_vec(), false)
    }
}

fn target_root(file_prefix: &str, mod_path: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    if !file_prefix.is_empty() {
        out.push(file_prefix.to_string());
    }
    let start = usize::from(!file_prefix.is_empty());
    match mod_path.get(start).map(String::as_str) {
        Some("__test" | "__example" | "__bench") if mod_path.len() >= start + 2 => {
            out.push(mod_path[start].clone());
            out.push(mod_path[start + 1].clone());
        }
        Some("__bin") => {
            out.push(mod_path[start].clone());
        }
        _ => {}
    }
    out
}

fn discover_workspace_deps(root: &Path, primary_crate: &str) -> Vec<(String, PathBuf)> {
    let manifest = root.join("Cargo.toml");
    if !manifest.is_file() {
        return Vec::new();
    }
    let Ok(out) = Command::new("cargo")
        .args(["metadata", "--no-deps", "--format-version", "1", "--manifest-path"])
        .arg(&manifest)
        .output()
    else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    let Ok(meta) = serde_json::from_slice::<serde_json::Value>(&out.stdout) else {
        return Vec::new();
    };
    let Some(packages) = meta.get("packages").and_then(|v| v.as_array()) else {
        return Vec::new();
    };

    let mut result = Vec::new();
    for pkg in packages {
        let Some(name) = pkg.get("name").and_then(|v| v.as_str()) else {
            continue;
        };
        let Some(mp) = pkg.get("manifest_path").and_then(|v| v.as_str()) else {
            continue;
        };
        let pkg_dir = PathBuf::from(mp)
            .parent()
            .map(|p| p.canonicalize().unwrap_or_else(|_| p.to_path_buf()));
        let Some(pkg_dir) = pkg_dir else {
            continue;
        };
        // Skip the primary crate itself (or packages located inside `root`, already scanned).
        if pkg_dir == root || pkg_dir.starts_with(root) {
            continue;
        }
        let crate_ident = name.replace('-', "_");
        if crate_ident == primary_crate {
            continue;
        }
        // Only index crates that have a library target.
        let has_lib = pkg
            .get("targets")
            .and_then(|v| v.as_array())
            .is_some_and(|targets| {
                targets.iter().any(|t| {
                    t.get("kind")
                        .and_then(|k| k.as_array())
                        .is_some_and(|kinds| {
                            kinds.iter().any(|k| {
                                matches!(k.as_str(), Some("lib" | "rlib" | "dylib" | "cdylib"))
                            })
                        })
                })
            });
        if has_lib {
            result.push((crate_ident, pkg_dir));
        }
    }
    result
}

fn strip_crate_prefix<'a>(path: &'a str, crate_name: &str) -> &'a str {
    if let Some(rest) = path.strip_prefix("crate::") {
        return rest;
    }
    if !crate_name.is_empty()
        && let Some(rest) = path.strip_prefix(&format!("{crate_name}::"))
    {
        return rest;
    }
    path
}

pub fn module_key(file: &Path, mod_path: &[String]) -> String {
    format!("{}#{}", file.display(), mod_path.join("::"))
}

fn qualify(mod_path: &[String], name: &str) -> String {
    if mod_path.is_empty() {
        name.to_string()
    } else {
        format!("{}::{name}", mod_path.join("::"))
    }
}

fn detect_crate_name(root: &Path) -> String {
    let cargo = if root.is_file() {
        root.parent().map(|p| p.join("Cargo.toml"))
    } else {
        Some(root.join("Cargo.toml"))
    };
    if let Some(p) = cargo
        && let Ok(text) = fs::read_to_string(p)
    {
        let mut in_pkg = false;
        for line in text.lines() {
            let t = line.trim();
            if t.starts_with('[') {
                in_pkg = t == "[package]";
                continue;
            }
            if in_pkg
                && let Some(rest) = t.strip_prefix("name")
                && let Some((_, val)) = rest.split_once('=')
            {
                let name = val.trim().trim_matches('"').replace('-', "_");
                if !name.is_empty() {
                    return name;
                }
            }
        }
    }
    String::new()
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if path.is_dir() {
            if matches!(
                name_str.as_ref(),
                "target" | "node_modules" | ".git" | ".toolchain" | ".lab"
            ) {
                continue;
            }
            collect_rs_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

fn infer_module_path(root: &Path, file: &Path) -> Vec<String> {
    let rel = file.strip_prefix(root).unwrap_or(file);
    let comps: Vec<String> = rel
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    if comps.is_empty() {
        return Vec::new();
    }
    let (prefix, slice): (Option<&str>, &[String]) = match comps[0].as_str() {
        "src" => (None, &comps[1..]),
        "tests" => (Some("__test"), &comps[1..]),
        "examples" => (Some("__example"), &comps[1..]),
        "benches" => (Some("__bench"), &comps[1..]),
        _ => (None, &comps[..]),
    };
    let mut out = Vec::new();
    if let Some(p) = prefix {
        out.push(p.to_string());
    }
    for (i, seg) in slice.iter().enumerate() {
        let is_last = i + 1 == slice.len();
        if is_last {
            let stem = seg.strip_suffix(".rs").unwrap_or(seg);
            if stem == "main" {
                out.push("__bin".to_string());
            } else if !matches!(stem, "lib" | "mod") {
                out.push(stem.to_string());
            }
        } else {
            out.push(seg.clone());
        }
    }
    out
}

fn resolve_relative_use_path(mod_path: &[String], raw: &str) -> String {
    let segs: Vec<&str> = raw.split("::").filter(|s| !s.is_empty()).collect();
    if segs.is_empty() {
        return raw.to_string();
    }
    if segs[0] == "self" {
        let mut out = mod_path.to_vec();
        out.extend(segs[1..].iter().map(|s| (*s).to_string()));
        return out.join("::");
    }
    if segs[0] == "super" {
        let mut out = mod_path.to_vec();
        let mut rest = segs.as_slice();
        while rest.first() == Some(&"super") {
            out.pop();
            rest = &rest[1..];
        }
        out.extend(rest.iter().map(|s| (*s).to_string()));
        return out.join("::");
    }
    raw.to_string()
}

fn has_derive(attrs: &[Attribute], trait_name: &str) -> bool {
    for attr in attrs {
        if !attr.path().is_ident("derive") {
            continue;
        }
        let mut found = false;
        let _ = attr.parse_nested_meta(|meta| {
            if meta.path.segments.last().is_some_and(|s| s.ident == trait_name) {
                found = true;
            }
            Ok(())
        });
        if found {
            return true;
        }
    }
    false
}

fn type_path_segs(ty: &Type) -> Option<Vec<String>> {
    if let Type::Path(tp) = ty {
        Some(tp.path.segments.iter().map(|s| s.ident.to_string()).collect())
    } else {
        None
    }
}

fn type_has_generic_args(ty: &Type) -> bool {
    if let Type::Path(tp) = ty {
        tp.path
            .segments
            .iter()
            .any(|s| !matches!(s.arguments, PathArguments::None))
    } else {
        false
    }
}

fn flatten_use_tree(tree: &UseTree, mut prefix: Vec<String>, out: &mut Vec<(String, String)>) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            flatten_use_tree(&p.tree, prefix, out);
        }
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            if name == "self" {
                if let Some(alias) = prefix.last().cloned() {
                    out.push((alias, prefix.join("::")));
                }
            } else {
                prefix.push(name.clone());
                out.push((name, prefix.join("::")));
            }
        }
        UseTree::Rename(r) => {
            let ident = r.ident.to_string();
            if ident != "self" {
                prefix.push(ident);
            }
            out.push((r.rename.to_string(), prefix.join("::")));
        }
        UseTree::Group(g) => {
            for item in &g.items {
                flatten_use_tree(item, prefix.clone(), out);
            }
        }
        UseTree::Glob(_) => {}
    }
}

struct ParsedLawAttr {
    name: Option<String>,
    proof: Option<String>,
    strict: bool,
}

impl syn::parse::Parse for ParsedLawAttr {
    fn parse(input: syn::parse::ParseStream) -> syn::Result<Self> {
        let mut parsed = ParsedLawAttr {
            name: None,
            proof: None,
            strict: false,
        };
        while !input.is_empty() {
            let ident: syn::Ident = input.parse()?;
            match ident.to_string().as_str() {
                "strict" => parsed.strict = true,
                "name" => {
                    let _eq: Token![=] = input.parse()?;
                    let lit: syn::LitStr = input.parse()?;
                    parsed.name = Some(lit.value());
                }
                "proof" => {
                    let _eq: Token![=] = input.parse()?;
                    let lit: syn::LitStr = input.parse()?;
                    parsed.proof = Some(lit.value());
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
        Ok(parsed)
    }
}

fn parse_law_attr(attrs: &[Attribute]) -> Result<Option<ParsedLawAttr>, String> {
    for attr in attrs {
        let segs: Vec<String> = attr
            .path()
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        let is_law = match segs.as_slice() {
            [a] => a == "law",
            [a, b] => a == "pudding" && b == "law",
            _ => false,
        };
        if !is_law {
            continue;
        }
        let parsed = match &attr.meta {
            Meta::Path(_) => ParsedLawAttr {
                name: None,
                proof: None,
                strict: false,
            },
            Meta::List(list) => list
                .parse_args::<ParsedLawAttr>()
                .map_err(|e| format!("invalid #[pudding::law] attribute: {e}"))?,
            Meta::NameValue(_) => {
                return Err("invalid #[pudding::law] attribute syntax".to_string());
            }
        };
        return Ok(Some(parsed));
    }
    Ok(None)
}

pub fn format_fields_debug(fields: &BTreeMap<String, String>) -> String {
    fields
        .iter()
        .map(|(k, v)| format!("{k} = {v}"))
        .collect::<Vec<_>>()
        .join(", ")
}
