use sha2::{Digest, Sha256};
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ItemVis {
    Public,
    Crate(String),
    Restricted { crate_id: String, scope: Vec<String> },
    Private { crate_id: String, scope: Vec<String> },
}

impl ItemVis {
    pub fn is_visible_from(&self, from_crate: &str, from_mod: &[String]) -> bool {
        match self {
            ItemVis::Public => true,
            ItemVis::Crate(c) => c == from_crate,
            ItemVis::Restricted { crate_id, scope } | ItemVis::Private { crate_id, scope } => {
                crate_id == from_crate && from_mod.starts_with(scope)
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ns {
    Type,
    Value,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PathRoot {
    /// Unqualified/relative path resolved in the caller's module scope.
    Relative,
    /// Explicitly rooted path with leading `::` (external crate or primary crate name).
    LeadingColon,
    /// Already-canonical crate/dependency path (e.g. expanded from `Self`); never re-qualified.
    Canonical,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportTarget {
    pub path: Vec<String>,
    pub type_only: bool,
}

#[derive(Debug, Clone)]
pub struct ReexportEntry {
    pub target: Vec<String>,
    pub vis: ItemVis,
    pub from_crate: String,
    pub from_mod: Vec<String>,
    pub type_only: bool,
}

#[derive(Debug, Clone)]
pub struct GlobReexportEntry {
    pub target: Vec<String>,
    pub vis: ItemVis,
    pub from_crate: String,
    pub from_mod: Vec<String>,
}

#[derive(Debug, Clone)]
struct PendingUse {
    file_prefix: String,
    mod_path: Vec<String>,
    mod_key: String,
    vis: ItemVis,
    leading_colon: bool,
    pairs: Vec<(String, String, bool)>,
    globs: Vec<String>,
}

#[derive(Debug, Clone)]
struct PendingInherentImpl {
    file: PathBuf,
    mod_path: Vec<String>,
    ty_segs: Vec<String>,
    leading_colon: bool,
    methods: Vec<(String, ItemFn)>,
}

#[derive(Debug, Clone)]
struct PendingManualTrait {
    file: PathBuf,
    mod_path: Vec<String>,
    ty_segs: Vec<String>,
    leading_colon: bool,
    is_partial_eq: bool,
}

type RawImportMap = HashMap<(String, Vec<String>), HashMap<String, Vec<RawImport>>>;
type FailedResolveSet = HashSet<(Vec<String>, Ns, Option<(String, Vec<String>)>, bool)>;

#[derive(Debug, Clone)]
struct RawImport {
    raw: String,
    leading_colon: bool,
    file_prefix: String,
    vis: ItemVis,
}

#[derive(Debug, Clone)]
pub struct TypeAliasEntry {
    pub ty: Type,
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub vis: ItemVis,
}

#[derive(Debug, Clone)]
pub struct FnEntry {
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub owner_type: Option<String>,
    pub vis: ItemVis,
    pub item: ItemFn,
}

#[derive(Debug, Clone)]
pub struct StructEntry {
    pub fields: Vec<(String, Type)>,
    pub is_unit: bool,
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub vis: ItemVis,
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
    pub vis: ItemVis,
    pub derived_partial_eq: bool,
    pub derived_clone: bool,
}

#[derive(Debug, Clone)]
pub struct ConstEntry {
    pub ty: Type,
    pub expr: Expr,
    pub file: PathBuf,
    pub module_path: Vec<String>,
    pub vis: ItemVis,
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
    /// SHA-256 hex digest of each file snapshotted at parse time.
    pub file_hashes: HashMap<PathBuf, String>,
    /// Functions indexed by fully qualified path (e.g. `pages::page_count` or `dep::pages::page_count`).
    pub fns_by_path: HashMap<String, FnEntry>,
    pub ambiguous_fns: HashSet<String>,
    /// Functions indexed by bare name (for unambiguous lookup).
    pub fns_by_name: HashMap<String, Vec<String>>,
    /// Inherent methods indexed by canonical `TypePath::method`.
    pub methods: HashMap<String, FnEntry>,
    pub ambiguous_methods: HashSet<String>,
    /// Types with manual `impl PartialEq` or `impl Clone` (scoped canonical names).
    pub manual_partial_eq: HashSet<String>,
    pub manual_clone: HashSet<String>,
    /// Unresolved bare fallback markers for manual `PartialEq`/`Clone` impls (never re-export expanded).
    manual_partial_eq_bare: HashSet<String>,
    manual_clone_bare: HashSet<String>,
    /// `impl From<Src> for Dst` definitions discovered across indexed crates.
    pub from_impls: Vec<FromImplEntry>,
    /// Type aliases indexed by module-qualified path and bare name (storing canonical keys).
    pub type_aliases: HashMap<String, TypeAliasEntry>,
    pub type_aliases_by_name: HashMap<String, Vec<String>>,
    /// Indexed modules and their visibilities.
    pub modules: HashMap<String, ItemVis>,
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
    /// Per-module resolved `use` alias map: module_key -> (local_name -> canonical target paths).
    pub imports: HashMap<String, HashMap<String, Vec<ImportTarget>>>,
    /// Known crate identifiers (primary crate + workspace dep crates).
    pub known_crates: HashSet<String>,
    /// Public re-exports: canonical exported path -> candidate target entries (may span namespaces).
    pub reexports: HashMap<String, Vec<ReexportEntry>>,
    /// Public glob re-exports: canonical module path ("" for crate root) -> target module entries.
    pub glob_reexports: HashMap<String, Vec<GlobReexportEntry>>,
    /// Deferred items resolved after all files and scopes are indexed.
    pending_uses: Vec<PendingUse>,
    pending_inherent_impls: Vec<PendingInherentImpl>,
    pending_manual_traits: Vec<PendingManualTrait>,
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
            crate_name: crate_name.clone(),
            ..Default::default()
        };
        if !crate_name.is_empty() {
            idx.known_crates.insert(crate_name.clone());
        }

        let workspace_deps = if root.is_dir() {
            discover_workspace_deps(&root, &idx.crate_name)
        } else {
            Vec::new()
        };
        for (dep_crate, _) in &workspace_deps {
            idx.known_crates.insert(dep_crate.clone());
        }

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
        for (dep_crate, dep_root) in workspace_deps {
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

        idx.finalize();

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
        let mut hasher = Sha256::new();
        hasher.update(src.as_bytes());
        self.file_hashes
            .insert(file.to_path_buf(), format!("{:x}", hasher.finalize()));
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
        for i in 1..=mod_path.len() {
            let prefix = mod_path[..i].join("::");
            self.modules.entry(prefix).or_insert(ItemVis::Public);
        }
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
        let file_prefix = self
            .file_crate
            .get(file)
            .map(String::as_str)
            .unwrap_or("")
            .to_string();

        for item in items {
            match item {
                Item::Use(u) => {
                    let mut pairs = Vec::new();
                    let mut globs = Vec::new();
                    flatten_use_tree_with_globs(&u.tree, Vec::new(), &mut pairs, &mut globs);
                    self.pending_uses.push(PendingUse {
                        file_prefix: file_prefix.clone(),
                        mod_path: mod_path.to_vec(),
                        mod_key: mod_key.clone(),
                        vis: parse_vis(&u.vis, &file_prefix, mod_path),
                        leading_colon: u.leading_colon.is_some(),
                        pairs,
                        globs,
                    });
                }
                Item::Type(ItemType { vis, ident, ty, .. }) => {
                    let name = ident.to_string();
                    let q = qualify(mod_path, &name);
                    self.type_aliases.insert(
                        q.clone(),
                        TypeAliasEntry {
                            ty: (**ty).clone(),
                            file: file.to_path_buf(),
                            module_path: mod_path.to_vec(),
                            vis: parse_vis(vis, &file_prefix, mod_path),
                        },
                    );
                    let list = self.type_aliases_by_name.entry(name).or_default();
                    if !list.contains(&q) {
                        list.push(q);
                    }
                }
                Item::Const(ItemConst {
                    vis,
                    ident,
                    ty,
                    expr,
                    ..
                }) => {
                    let name = ident.to_string();
                    let entry = ConstEntry {
                        ty: (**ty).clone(),
                        expr: (**expr).clone(),
                        file: file.to_path_buf(),
                        module_path: mod_path.to_vec(),
                        vis: parse_vis(vis, &file_prefix, mod_path),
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
                    vis,
                    ident,
                    generics,
                    fields,
                    ..
                }) => {
                    if !generics.params.is_empty() {
                        continue;
                    }
                    let mut named = Vec::new();
                    let mut is_unit = false;
                    let mut supported = true;
                    match fields {
                        syn::Fields::Named(nf) => {
                            for f in &nf.named {
                                if let Some(fi) = &f.ident {
                                    named.push((fi.to_string(), f.ty.clone()));
                                }
                            }
                        }
                        syn::Fields::Unit => {
                            is_unit = true;
                        }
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
                                is_unit,
                                file: file.to_path_buf(),
                                module_path: mod_path.to_vec(),
                                vis: parse_vis(vis, &file_prefix, mod_path),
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
                    vis,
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
                            vis: parse_vis(vis, &file_prefix, mod_path),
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
                                        vis: parse_vis(&func.vis, &file_prefix, mod_path),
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
                        if let Some((ty_segs, leading_colon)) = type_path_segs_flagged(self_ty) {
                            let mut methods = Vec::new();
                            for ii in impl_items {
                                if let syn::ImplItem::Fn(m) = ii {
                                    let m_name = m.sig.ident.to_string();
                                    let item_fn = ItemFn {
                                        attrs: m.attrs.clone(),
                                        vis: m.vis.clone(),
                                        sig: m.sig.clone(),
                                        block: Box::new(m.block.clone()),
                                    };
                                    methods.push((m_name, item_fn));
                                }
                            }
                            if !methods.is_empty() {
                                self.pending_inherent_impls.push(PendingInherentImpl {
                                    file: file.to_path_buf(),
                                    mod_path: mod_path.to_vec(),
                                    ty_segs,
                                    leading_colon,
                                    methods,
                                });
                            }
                        }
                    } else if let Some((_, trait_path, _)) = trait_
                        && let Some(last) = trait_path.segments.last()
                    {
                        let tname = last.ident.to_string();
                        if (tname == "PartialEq" || tname == "Clone")
                            && let Some((ty_segs, leading_colon)) = type_path_segs_flagged(self_ty)
                        {
                            self.pending_manual_traits.push(PendingManualTrait {
                                file: file.to_path_buf(),
                                mod_path: mod_path.to_vec(),
                                ty_segs,
                                leading_colon,
                                is_partial_eq: tname == "PartialEq",
                            });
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
                    let sub_name = m.ident.to_string();
                    let sub_q = qualify(mod_path, &sub_name);
                    self.modules
                        .insert(sub_q, parse_vis(&m.vis, &file_prefix, mod_path));
                    if let Some((_, sub_items)) = &m.content {
                        let mut sub_path = mod_path.to_vec();
                        sub_path.push(sub_name);
                        self.index_items(file, &sub_path, sub_items, collect_laws);
                    }
                }
                _ => {}
            }
        }
    }

    pub fn has_derived_partial_eq(&self, canonical_ty: &str) -> bool {
        let bare = canonical_ty.rsplit("::").next().unwrap_or(canonical_ty);
        if self.manual_partial_eq.contains(canonical_ty)
            || self.manual_partial_eq_bare.contains(bare)
        {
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
        if self.manual_clone.contains(canonical_ty) || self.manual_clone_bare.contains(bare) {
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
        self.resolve_struct_rooted(file, mod_path, PathRoot::Relative, path_segs)
    }

    pub fn resolve_struct_rooted(
        &self,
        file: &Path,
        mod_path: &[String],
        root: PathRoot,
        path_segs: &[String],
    ) -> Result<Option<String>, String> {
        if path_segs.is_empty() {
            return Ok(None);
        }
        let caller_crate = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((caller_crate, mod_path));
        let (cleaned, rooted) =
            self.normalize_path_flagged(file, mod_path, root, path_segs, Ns::Type);
        let key = cleaned.join("::");
        if !rooted {
            let local_segs: Vec<String> = mod_path
                .iter()
                .cloned()
                .chain(cleaned.iter().cloned())
                .collect();
            let local = self
                .expand_reexports_ns_from(local_segs, Ns::Type, caller)
                .join("::");
            if self.structs.contains_key(&local) {
                return Ok(Some(local));
            }
        }
        if self.structs.contains_key(&key) {
            return Ok(Some(key));
        }
        if !rooted {
            let expanded = self
                .expand_reexports_ns_from(cleaned, Ns::Type, caller)
                .join("::");
            if self.structs.contains_key(&expanded) {
                return Ok(Some(expanded));
            }
        }
        if root == PathRoot::Relative && path_segs.len() == 1 {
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
        self.resolve_enum_rooted(file, mod_path, PathRoot::Relative, path_segs)
    }

    pub fn resolve_enum_rooted(
        &self,
        file: &Path,
        mod_path: &[String],
        root: PathRoot,
        path_segs: &[String],
    ) -> Result<Option<String>, String> {
        if path_segs.is_empty() {
            return Ok(None);
        }
        let caller_crate = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((caller_crate, mod_path));
        let (cleaned, rooted) =
            self.normalize_path_flagged(file, mod_path, root, path_segs, Ns::Type);
        let key = cleaned.join("::");
        if !rooted {
            let local_segs: Vec<String> = mod_path
                .iter()
                .cloned()
                .chain(cleaned.iter().cloned())
                .collect();
            let local = self
                .expand_reexports_ns_from(local_segs, Ns::Type, caller)
                .join("::");
            if self.enums.contains_key(&local) {
                return Ok(Some(local));
            }
        }
        if self.enums.contains_key(&key) {
            return Ok(Some(key));
        }
        if !rooted {
            let expanded = self
                .expand_reexports_ns_from(cleaned, Ns::Type, caller)
                .join("::");
            if self.enums.contains_key(&expanded) {
                return Ok(Some(expanded));
            }
        }
        if root == PathRoot::Relative && path_segs.len() == 1 {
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

    /// Resolves an in-scope enum variant path (including renamed `use crate::E::A as Pick;` or
    /// `pub use E::*;`) to `(canonical_enum_key, variant_name)`. Never matches unimported variants.
    pub fn resolve_enum_variant_in_scope_rooted(
        &self,
        file: &Path,
        mod_path: &[String],
        root: PathRoot,
        path_segs: &[String],
    ) -> Option<(String, String)> {
        if path_segs.is_empty() {
            return None;
        }
        let caller_crate = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((caller_crate, mod_path));
        let (cleaned, rooted) =
            self.normalize_path_flagged(file, mod_path, root, path_segs, Ns::Value);
        let check = |cand: &[String]| -> Option<(String, String)> {
            if cand.len() < 2 {
                return None;
            }
            let en_key = cand[..cand.len() - 1].join("::");
            let var_name = &cand[cand.len() - 1];
            let en = self.enums.get(&en_key)?;
            if en.variants.iter().any(|v| v.name == *var_name) {
                Some((en_key, var_name.clone()))
            } else {
                None
            }
        };
        if !rooted {
            let local_segs: Vec<String> = mod_path
                .iter()
                .cloned()
                .chain(cleaned.iter().cloned())
                .collect();
            let local_expanded = self.expand_reexports_ns_from(local_segs, Ns::Value, caller);
            if let Some(found) = check(&local_expanded) {
                return Some(found);
            }
        }
        if let Some(found) = check(&cleaned) {
            return Some(found);
        }
        if !rooted && path_segs.len() >= 2 {
            let expanded = self.expand_reexports_ns_from(cleaned, Ns::Value, caller);
            if let Some(found) = check(&expanded) {
                return Some(found);
            }
        }
        None
    }

    pub fn resolve_fn_rooted(
        &self,
        file: &Path,
        mod_path: &[String],
        root: PathRoot,
        path_segs: &[String],
    ) -> Option<&FnEntry> {
        if path_segs.is_empty() {
            return None;
        }
        let caller_crate = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((caller_crate, mod_path));
        let (cleaned, rooted) =
            self.normalize_path_flagged(file, mod_path, root, path_segs, Ns::Value);
        let key = cleaned.join("::");
        // Check same module first for relative paths so crate root never shadows local fns.
        if !rooted {
            let local_segs: Vec<String> = mod_path
                .iter()
                .cloned()
                .chain(cleaned.iter().cloned())
                .collect();
            let local_expanded = self.expand_reexports_ns_from(local_segs, Ns::Value, caller);
            let local = local_expanded.join("::");
            if self.ambiguous_fns.contains(&local) {
                return None;
            }
            if let Some(e) = self.fns_by_path.get(&local) {
                return Some(e);
            }
            if local_expanded.len() >= 2 {
                let ty_key = local_expanded[..local_expanded.len() - 1].join("::");
                let fn_name = &local_expanded[local_expanded.len() - 1];
                if (self.structs.contains_key(&ty_key) || self.enums.contains_key(&ty_key))
                    && let Some(e) = self.resolve_method(&ty_key, fn_name)
                {
                    return Some(e);
                }
            }
        }
        if self.ambiguous_fns.contains(&key) {
            return None;
        }
        if let Some(e) = self.fns_by_path.get(&key) {
            return Some(e);
        }
        let cleaned = if !rooted {
            let exp = self.expand_reexports_ns_from(cleaned, Ns::Value, caller);
            let exp_key = exp.join("::");
            if self.ambiguous_fns.contains(&exp_key) {
                return None;
            }
            if let Some(e) = self.fns_by_path.get(&exp_key) {
                return Some(e);
            }
            exp
        } else {
            cleaned
        };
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
        if root == PathRoot::Relative && path_segs.len() == 1 {
            let name = &path_segs[0];
            if let Some(candidates) = self.fns_by_name.get(name)
                && candidates.len() == 1
            {
                return self.fns_by_path.get(&candidates[0]);
            }
        }
        None
    }

    pub fn resolve_type_alias_entry_rooted(
        &self,
        file: &Path,
        mod_path: &[String],
        root: PathRoot,
        path_segs: &[String],
    ) -> Option<(String, &TypeAliasEntry)> {
        if path_segs.is_empty() {
            return None;
        }
        let caller_crate = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((caller_crate, mod_path));
        let (cleaned, rooted) =
            self.normalize_path_flagged(file, mod_path, root, path_segs, Ns::Type);
        let key = cleaned.join("::");
        if !rooted {
            let local_segs: Vec<String> = mod_path
                .iter()
                .cloned()
                .chain(cleaned.iter().cloned())
                .collect();
            let local = self
                .expand_reexports_ns_from(local_segs, Ns::Type, caller)
                .join("::");
            if let Some(t) = self.type_aliases.get(&local) {
                return Some((local, t));
            }
        }
        if let Some(t) = self.type_aliases.get(&key) {
            return Some((key, t));
        }
        if !rooted {
            let expanded = self
                .expand_reexports_ns_from(cleaned, Ns::Type, caller)
                .join("::");
            if let Some(t) = self.type_aliases.get(&expanded) {
                return Some((expanded, t));
            }
        }
        if root == PathRoot::Relative
            && path_segs.len() == 1
            && let Some(list) = self.type_aliases_by_name.get(&path_segs[0])
            && list.len() == 1
            && let Some(entry) = self.type_aliases.get(&list[0])
        {
            return Some((list[0].clone(), entry));
        }
        None
    }

    pub fn resolve_const_rooted(
        &self,
        file: &Path,
        mod_path: &[String],
        root: PathRoot,
        path_segs: &[String],
    ) -> Option<&ConstEntry> {
        if path_segs.is_empty() {
            return None;
        }
        let caller_crate = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((caller_crate, mod_path));
        let (cleaned, rooted) =
            self.normalize_path_flagged(file, mod_path, root, path_segs, Ns::Value);
        let key = cleaned.join("::");
        if !rooted {
            let local_segs: Vec<String> = mod_path
                .iter()
                .cloned()
                .chain(cleaned.iter().cloned())
                .collect();
            let local = self
                .expand_reexports_ns_from(local_segs, Ns::Value, caller)
                .join("::");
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
        if !rooted {
            let expanded = self
                .expand_reexports_ns_from(cleaned, Ns::Value, caller)
                .join("::");
            if self.ambiguous_consts.contains(&expanded) {
                return None;
            }
            if let Some(c) = self.consts.get(&expanded) {
                return Some(c);
            }
        }
        if root == PathRoot::Relative
            && path_segs.len() == 1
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
        let caller_crate = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((caller_crate, mod_path));
        let segs = [name.to_string()];
        let (cleaned, rooted) =
            self.normalize_path_flagged(file, mod_path, PathRoot::Relative, &segs, Ns::Value);
        let key = cleaned.join("::");
        if !rooted {
            let local_segs: Vec<String> = mod_path
                .iter()
                .cloned()
                .chain(cleaned.iter().cloned())
                .collect();
            let local = self
                .expand_reexports_ns_from(local_segs, Ns::Value, caller)
                .join("::");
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

    fn has_local_binding(&self, mod_path: &[String], ident: &str) -> bool {
        let q = qualify(mod_path, ident);
        self.modules.contains_key(&q)
            || self.structs.contains_key(&q)
            || self.enums.contains_key(&q)
            || self.fns_by_path.contains_key(&q)
            || self.consts.contains_key(&q)
            || self.type_aliases.contains_key(&q)
    }

    fn resolve_raw_use_target(
        &self,
        raw_by_mod: &RawImportMap,
        scope: (&str, &[String]),
        raw: &str,
        leading_colon: bool,
        visited: &mut HashSet<(String, Vec<String>, String)>,
        depth: usize,
    ) -> Vec<Vec<String>> {
        let (file_prefix, mod_path) = scope;
        let segs: Vec<String> = raw
            .split("::")
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        if segs.is_empty() {
            return Vec::new();
        }
        if leading_colon {
            if !self.crate_name.is_empty() && segs[0] == self.crate_name {
                return vec![segs[1..].to_vec()];
            }
            return vec![segs];
        }

        let expand_alias_in_scope =
            |scope_crate: &str,
             scope_mod: &[String],
             alias: &str,
             rest: &[String],
             visited: &mut HashSet<(String, Vec<String>, String)>|
             -> Option<Vec<Vec<String>>> {
                if depth >= 16 {
                    return None;
                }
                let imps = raw_by_mod.get(&(scope_crate.to_string(), scope_mod.to_vec()))?;
                let entries = imps.get(alias)?;
                let key = (scope_crate.to_string(), scope_mod.to_vec(), alias.to_string());
                if !visited.insert(key.clone()) {
                    return None;
                }
                let mut out = Vec::new();
                for imp in entries {
                    if !imp.vis.is_visible_from(file_prefix, mod_path) {
                        continue;
                    }
                    for mut base in self.resolve_raw_use_target(
                        raw_by_mod,
                        (&imp.file_prefix, scope_mod),
                        &imp.raw,
                        imp.leading_colon,
                        visited,
                        depth + 1,
                    ) {
                        base.extend_from_slice(rest);
                        if !out.contains(&base) {
                            out.push(base);
                        }
                    }
                }
                visited.remove(&key);
                if out.is_empty() { None } else { Some(out) }
            };

        match segs[0].as_str() {
            "crate" => {
                let root = target_root(file_prefix, mod_path);
                if segs.len() >= 2
                    && let Some(expanded) =
                        expand_alias_in_scope(file_prefix, &root, &segs[1], &segs[2..], visited)
                {
                    return expanded;
                }
                let mut out = root;
                out.extend_from_slice(&segs[1..]);
                vec![out]
            }
            "self" => {
                if segs.len() >= 2
                    && let Some(expanded) =
                        expand_alias_in_scope(file_prefix, mod_path, &segs[1], &segs[2..], visited)
                {
                    return expanded;
                }
                let mut out = mod_path.to_vec();
                out.extend_from_slice(&segs[1..]);
                vec![out]
            }
            "super" => {
                let mut parent = mod_path.to_vec();
                let mut rest = segs.as_slice();
                while rest.first().map(String::as_str) == Some("super") {
                    parent.pop();
                    rest = &rest[1..];
                }
                if !rest.is_empty()
                    && let Some(expanded) =
                        expand_alias_in_scope(file_prefix, &parent, &rest[0], &rest[1..], visited)
                {
                    return expanded;
                }
                parent.extend_from_slice(rest);
                vec![parent]
            }
            first => {
                // 1. Check imports in the declaring module (skip if self-referential single alias).
                if let Some(expanded) =
                    expand_alias_in_scope(file_prefix, mod_path, first, &segs[1..], visited)
                {
                    return expanded;
                }
                // 2. Local child module or local item in the declaring module takes precedence over external crates.
                if self.has_local_binding(mod_path, first) {
                    let mut out = mod_path.to_vec();
                    out.extend(segs);
                    return vec![out];
                }
                // 3. Primary crate name or known external workspace/std crates.
                if !self.crate_name.is_empty() && first == self.crate_name {
                    return vec![segs[1..].to_vec()];
                }
                if self.known_crates.contains(first) || matches!(first, "std" | "core" | "alloc") {
                    return vec![segs];
                }
                // 4. Fallback to relative path inside current module.
                let mut out = mod_path.to_vec();
                out.extend(segs);
                vec![out]
            }
        }
    }

    fn direct_item_vis(&self, segs: &[String], ns: Ns) -> Option<ItemVis> {
        if segs.is_empty() {
            return None;
        }
        let key = segs.join("::");
        match ns {
            Ns::Type => {
                if let Some(st) = self.structs.get(&key) {
                    return Some(st.vis.clone());
                }
                if let Some(en) = self.enums.get(&key) {
                    return Some(en.vis.clone());
                }
                if let Some(ta) = self.type_aliases.get(&key) {
                    return Some(ta.vis.clone());
                }
                if let Some(vis) = self.modules.get(&key) {
                    return Some(vis.clone());
                }
                None
            }
            Ns::Value => {
                if let Some(f) = self.fns_by_path.get(&key) {
                    return Some(f.vis.clone());
                }
                if let Some(c) = self.consts.get(&key) {
                    return Some(c.vis.clone());
                }
                if let Some(m) = self.methods.get(&key) {
                    return Some(m.vis.clone());
                }
                if let Some(st) = self.structs.get(&key)
                    && st.is_unit
                {
                    return Some(st.vis.clone());
                }
                if segs.len() >= 2 {
                    let parent = segs[..segs.len() - 1].join("::");
                    let member = &segs[segs.len() - 1];
                    if let Some(en) = self.enums.get(&parent)
                        && en.variants.iter().any(|v| v.name == *member)
                    {
                        return Some(en.vis.clone());
                    }
                }
                None
            }
        }
    }

    fn resolve_path_in_ns(
        &self,
        segs: &[String],
        ns: Ns,
        viewer: Option<(&str, &[String])>,
        check_direct_vis: bool,
        visited: &mut HashSet<(Vec<String>, Ns)>,
        failed: &mut FailedResolveSet,
    ) -> Option<Vec<String>> {
        if segs.is_empty() {
            return None;
        }
        let state = (segs.to_vec(), ns);
        let fail_key = (
            segs.to_vec(),
            ns,
            viewer.map(|(c, m)| (c.to_string(), m.to_vec())),
            check_direct_vis,
        );
        if failed.contains(&fail_key) || !visited.insert(state.clone()) {
            return None;
        }

        // 1. Direct local definition in the requested namespace.
        if let Some(vis) = self.direct_item_vis(segs, ns) {
            visited.remove(&state);
            if !check_direct_vis || viewer.is_none_or(|(vc, vm)| vis.is_visible_from(vc, vm)) {
                return Some(segs.to_vec());
            }
            // A local binding in the same namespace shadows globs even when inaccessible.
            failed.insert(fail_key);
            return None;
        }

        // 2. Named `pub use` re-exports (longest prefix first; supports multiple namespaces per spelling).
        for end in (1..=segs.len()).rev() {
            let prefix = segs[..end].join("::");
            if let Some(entries) = self.reexports.get(&prefix) {
                for entry in entries {
                    if end == segs.len() && ns == Ns::Value && entry.type_only {
                        // `use foo::{self as pick}` binds only in the type/module namespace.
                        continue;
                    }
                    if let Some((vc, vm)) = viewer
                        && !entry.vis.is_visible_from(vc, vm)
                    {
                        continue;
                    }
                    let mut cand = entry.target.clone();
                    cand.extend_from_slice(&segs[end..]);
                    if cand == segs {
                        continue;
                    }
                    let next_viewer = Some((entry.from_crate.as_str(), entry.from_mod.as_slice()));
                    if let Some(resolved) = self.resolve_path_in_ns(
                        &cand,
                        ns,
                        next_viewer,
                        true,
                        visited,
                        failed,
                    ) {
                        visited.remove(&state);
                        return Some(resolved);
                    }
                }
            }
        }

        // 3. Glob `use mod::*;` / `pub use mod::*;` lookup (visibility-gated to declaring scope).
        if !self.glob_reexports.is_empty() {
            for split in (0..segs.len()).rev() {
                if segs.len() - split >= 2 && self.direct_item_vis(&segs[..=split], Ns::Type).is_some() {
                    // `segs[..=split]` is already a direct module/type in `segs[..split]`;
                    // globs in `segs[..split]` cannot shadow it.
                    continue;
                }
                let mod_key = segs[..split].join("::");
                if let Some(globs) = self.glob_reexports.get(&mod_key) {
                    for glob in globs {
                        if let Some((vc, vm)) = viewer
                            && !glob.vis.is_visible_from(vc, vm)
                        {
                            continue;
                        }
                        let glob_viewer = Some((glob.from_crate.as_str(), glob.from_mod.as_slice()));
                        if segs.len() - split == 1 {
                            let mut cand = glob.target.clone();
                            cand.push(segs[split].clone());
                            if cand != segs
                                && let Some(resolved) = self.resolve_path_in_ns(
                                    &cand,
                                    ns,
                                    glob_viewer,
                                    true,
                                    visited,
                                    failed,
                                )
                            {
                                visited.remove(&state);
                                return Some(resolved);
                            }
                        } else {
                            // The glob imports the first segment after `split` (module or type in Ns::Type);
                            // once visibly imported, resolve the remaining segments against it.
                            let mut head = glob.target.clone();
                            head.push(segs[split].clone());
                            if let Some(mut resolved_head) = self.resolve_path_in_ns(
                                &head,
                                Ns::Type,
                                glob_viewer,
                                true,
                                visited,
                                failed,
                            ) {
                                resolved_head.extend_from_slice(&segs[split + 1..]);
                                if resolved_head != segs
                                    && let Some(resolved) = self.resolve_path_in_ns(
                                        &resolved_head,
                                        ns,
                                        viewer,
                                        check_direct_vis,
                                        visited,
                                        failed,
                                    )
                                {
                                    visited.remove(&state);
                                    return Some(resolved);
                                }
                            }
                        }
                    }
                }
            }
        }

        visited.remove(&state);
        failed.insert(fail_key);
        None
    }

    /// Follows chained `pub use` and in-scope glob re-exports in a specific namespace.
    fn expand_reexports_ns_from(
        &self,
        segs: Vec<String>,
        ns: Ns,
        caller: Option<(&str, &[String])>,
    ) -> Vec<String> {
        if segs.is_empty() || (self.reexports.is_empty() && self.glob_reexports.is_empty()) {
            return segs;
        }
        let mut visited = HashSet::new();
        let mut failed = HashSet::new();
        self.resolve_path_in_ns(&segs, ns, caller, false, &mut visited, &mut failed)
            .unwrap_or(segs)
    }

    fn resolve_impl_owner(
        &self,
        file: &Path,
        mod_path: &[String],
        ty_segs: &[String],
        leading_colon: bool,
    ) -> String {
        let caller_crate = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((caller_crate, mod_path));
        if leading_colon {
            let stripped = if !self.crate_name.is_empty()
                && ty_segs.first().map(String::as_str) == Some(self.crate_name.as_str())
            {
                ty_segs[1..].to_vec()
            } else {
                ty_segs.to_vec()
            };
            return self
                .expand_reexports_ns_from(stripped, Ns::Type, caller)
                .join("::");
        }
        let (norm, rooted) =
            self.normalize_path_flagged(file, mod_path, PathRoot::Relative, ty_segs, Ns::Type);
        if rooted {
            return norm.join("::");
        }
        let local_segs: Vec<String> = mod_path
            .iter()
            .cloned()
            .chain(norm.iter().cloned())
            .collect();
        let local = self
            .expand_reexports_ns_from(local_segs, Ns::Type, caller)
            .join("::");
        if self.structs.contains_key(&local) || self.enums.contains_key(&local) {
            return local;
        }
        let root_cand = self
            .expand_reexports_ns_from(norm, Ns::Type, caller)
            .join("::");
        if self.structs.contains_key(&root_cand) || self.enums.contains_key(&root_cand) {
            return root_cand;
        }
        local
    }

    fn finalize(&mut self) {
        // Pass 1: Resolve all `use` declarations (imports, named re-exports, glob imports/re-exports)
        // in their declaring scopes after all items and modules are indexed.
        let pending_uses = std::mem::take(&mut self.pending_uses);
        let mut raw_by_mod: RawImportMap = HashMap::new();
        for pu in &pending_uses {
            let scope_map = raw_by_mod
                .entry((pu.file_prefix.clone(), pu.mod_path.clone()))
                .or_default();
            for (alias, raw_path, _) in &pu.pairs {
                scope_map.entry(alias.clone()).or_default().push(RawImport {
                    raw: raw_path.clone(),
                    leading_colon: pu.leading_colon,
                    file_prefix: pu.file_prefix.clone(),
                    vis: pu.vis.clone(),
                });
            }
        }

        for pu in pending_uses {
            let is_reexport = !matches!(pu.vis, ItemVis::Private { .. });
            for (alias, raw_path, type_only) in &pu.pairs {
                let mut visited = HashSet::new();
                // Prevent direct self-cycle if an alias has the same name as the first segment.
                visited.insert((
                    pu.file_prefix.clone(),
                    pu.mod_path.clone(),
                    alias.clone(),
                ));
                let targets = self.resolve_raw_use_target(
                    &raw_by_mod,
                    (&pu.file_prefix, &pu.mod_path),
                    raw_path,
                    pu.leading_colon,
                    &mut visited,
                    0,
                );
                let imp_list = self
                    .imports
                    .entry(pu.mod_key.clone())
                    .or_default()
                    .entry(alias.clone())
                    .or_default();
                let exported = qualify(&pu.mod_path, alias);
                for target in targets {
                    if target.is_empty() {
                        continue;
                    }
                    let imp_target = ImportTarget {
                        path: target.clone(),
                        type_only: *type_only,
                    };
                    if !imp_list.contains(&imp_target) {
                        imp_list.push(imp_target);
                    }
                    if is_reexport {
                        let target_str = target.join("::");
                        if exported != target_str {
                            let list = self.reexports.entry(exported.clone()).or_default();
                            if !list.iter().any(|e| {
                                e.target == target && e.vis == pu.vis && e.type_only == *type_only
                            }) {
                                list.push(ReexportEntry {
                                    target,
                                    vis: pu.vis.clone(),
                                    from_crate: pu.file_prefix.clone(),
                                    from_mod: pu.mod_path.clone(),
                                    type_only: *type_only,
                                });
                            }
                        }
                    }
                }
            }
            // Index both public and private glob imports with their visibility so private globs
            // resolve within their declaring scope without leaking to other modules/crates.
            let mod_prefix = pu.mod_path.join("::");
            for raw_glob in &pu.globs {
                let mut visited = HashSet::new();
                let targets = self.resolve_raw_use_target(
                    &raw_by_mod,
                    (&pu.file_prefix, &pu.mod_path),
                    raw_glob,
                    pu.leading_colon,
                    &mut visited,
                    0,
                );
                for target in targets {
                    if target.is_empty() {
                        continue;
                    }
                    if target.join("::") != mod_prefix {
                        let entry = self.glob_reexports.entry(mod_prefix.clone()).or_default();
                        if !entry.iter().any(|g| g.target == target && g.vis == pu.vis) {
                            entry.push(GlobReexportEntry {
                                target,
                                vis: pu.vis.clone(),
                                from_crate: pu.file_prefix.clone(),
                                from_mod: pu.mod_path.clone(),
                            });
                        }
                    }
                }
            }
        }

        // Pass 2a: Resolve inherent `impl` owners after all items, imports, and globs are indexed.
        let pending_impls = std::mem::take(&mut self.pending_inherent_impls);
        for imp in pending_impls {
            let file_prefix = self
                .file_crate
                .get(&imp.file)
                .map(String::as_str)
                .unwrap_or("")
                .to_string();
            let q_ty = self.resolve_impl_owner(
                &imp.file,
                &imp.mod_path,
                &imp.ty_segs,
                imp.leading_colon,
            );
            for (m_name, item_fn) in imp.methods {
                let vis = parse_vis(&item_fn.vis, &file_prefix, &imp.mod_path);
                let entry = FnEntry {
                    file: imp.file.clone(),
                    module_path: imp.mod_path.clone(),
                    owner_type: Some(q_ty.clone()),
                    vis,
                    item: item_fn,
                };
                let mkey = format!("{q_ty}::{m_name}");
                if self.ambiguous_methods.contains(&mkey) || self.methods.contains_key(&mkey) {
                    self.methods.remove(&mkey);
                    self.ambiguous_methods.insert(mkey);
                } else {
                    self.methods.insert(mkey, entry);
                }
            }
        }

        // Pass 2b: Resolve manual `PartialEq` and `Clone` impl owners without expanding bare markers.
        let pending_traits = std::mem::take(&mut self.pending_manual_traits);
        for tr in pending_traits {
            let q_ty =
                self.resolve_impl_owner(&tr.file, &tr.mod_path, &tr.ty_segs, tr.leading_colon);
            let known_target = self.structs.contains_key(&q_ty) || self.enums.contains_key(&q_ty);
            if tr.is_partial_eq {
                self.manual_partial_eq.insert(q_ty);
                if !known_target && let Some(bare) = tr.ty_segs.last() {
                    self.manual_partial_eq_bare.insert(bare.clone());
                }
            } else {
                self.manual_clone.insert(q_ty);
                if !known_target && let Some(bare) = tr.ty_segs.last() {
                    self.manual_clone_bare.insert(bare.clone());
                }
            }
        }
    }

    fn normalize_path_flagged(
        &self,
        file: &Path,
        mod_path: &[String],
        root: PathRoot,
        segs: &[String],
        ns: Ns,
    ) -> (Vec<String>, bool) {
        let first = segs[0].as_str();
        let file_prefix = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        let caller = Some((file_prefix, mod_path));
        match root {
            PathRoot::Canonical => {
                return (self.expand_reexports_ns_from(segs.to_vec(), ns, caller), true);
            }
            PathRoot::LeadingColon => {
                let stripped = if !self.crate_name.is_empty() && first == self.crate_name {
                    segs[1..].to_vec()
                } else {
                    segs.to_vec()
                };
                return (self.expand_reexports_ns_from(stripped, ns, caller), true);
            }
            PathRoot::Relative => {}
        }
        if first == "crate" {
            let mut out = target_root(file_prefix, mod_path);
            out.extend_from_slice(&segs[1..]);
            return (self.expand_reexports_ns_from(out, ns, caller), true);
        }
        if !self.crate_name.is_empty() && first == self.crate_name {
            return (
                self.expand_reexports_ns_from(segs[1..].to_vec(), ns, caller),
                true,
            );
        }
        if first == "self" {
            let mut out = mod_path.to_vec();
            out.extend_from_slice(&segs[1..]);
            return (self.expand_reexports_ns_from(out, ns, caller), true);
        }
        if first == "super" {
            let mut out = mod_path.to_vec();
            let mut rest = segs;
            while rest.first().map(String::as_str) == Some("super") {
                out.pop();
                rest = &rest[1..];
            }
            out.extend_from_slice(rest);
            return (self.expand_reexports_ns_from(out, ns, caller), true);
        }
        // Only check imports in the current module (in Rust, inline child mods do NOT inherit parent `use`s).
        let key = module_key(file, mod_path);
        if let Some(imps) = self.imports.get(&key)
            && let Some(targets) = imps.get(first)
        {
            // A local binding in the requested namespace is not shadowed by an import in another namespace.
            if segs.len() == 1 {
                let mut local = mod_path.to_vec();
                local.push(first.to_string());
                if self.direct_item_vis(&local, ns).is_some() {
                    return (segs.to_vec(), false);
                }
            }
            let mut fallback: Option<Vec<String>> = None;
            for imp in targets {
                if segs.len() == 1 && ns == Ns::Value && imp.type_only {
                    continue;
                }
                let mut cand = imp.path.clone();
                cand.extend_from_slice(&segs[1..]);
                let mut visited = HashSet::new();
                let mut failed = HashSet::new();
                if let Some(resolved) = self.resolve_path_in_ns(
                    &cand,
                    ns,
                    caller,
                    false,
                    &mut visited,
                    &mut failed,
                ) {
                    return (resolved, true);
                }
                if fallback.is_none() {
                    fallback = Some(cand);
                }
            }
            if let Some(fb) = fallback {
                return (self.expand_reexports_ns_from(fb, ns, caller), true);
            }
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

pub(crate) fn resolve_relative_use_path(mod_path: &[String], raw: &str) -> String {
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

fn parse_vis(vis: &syn::Visibility, file_prefix: &str, mod_path: &[String]) -> ItemVis {
    match vis {
        syn::Visibility::Public(_) => ItemVis::Public,
        syn::Visibility::Inherited => ItemVis::Private {
            crate_id: file_prefix.to_string(),
            scope: mod_path.to_vec(),
        },
        syn::Visibility::Restricted(vr) => {
            let segs: Vec<String> = vr
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            match segs.first().map(String::as_str) {
                Some("crate") if segs.len() == 1 => ItemVis::Crate(file_prefix.to_string()),
                Some("crate") => {
                    let mut scope = target_root(file_prefix, mod_path);
                    scope.extend_from_slice(&segs[1..]);
                    ItemVis::Restricted {
                        crate_id: file_prefix.to_string(),
                        scope,
                    }
                }
                Some("self") => {
                    let mut scope = mod_path.to_vec();
                    scope.extend_from_slice(&segs[1..]);
                    ItemVis::Restricted {
                        crate_id: file_prefix.to_string(),
                        scope,
                    }
                }
                Some("super") => {
                    let min_len = target_root(file_prefix, mod_path).len();
                    let mut scope = mod_path.to_vec();
                    let mut rest = segs.as_slice();
                    while rest.first().map(String::as_str) == Some("super") {
                        if scope.len() > min_len {
                            scope.pop();
                        }
                        rest = &rest[1..];
                    }
                    scope.extend_from_slice(rest);
                    ItemVis::Restricted {
                        crate_id: file_prefix.to_string(),
                        scope,
                    }
                }
                _ => ItemVis::Restricted {
                    crate_id: file_prefix.to_string(),
                    scope: segs,
                },
            }
        }
    }
}

fn type_path_segs_flagged(ty: &Type) -> Option<(Vec<String>, bool)> {
    if let Type::Path(tp) = ty {
        Some((
            tp.path.segments.iter().map(|s| s.ident.to_string()).collect(),
            tp.path.leading_colon.is_some(),
        ))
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

pub(crate) fn flatten_use_tree_with_globs(
    tree: &UseTree,
    mut prefix: Vec<String>,
    out: &mut Vec<(String, String, bool)>,
    globs: &mut Vec<String>,
) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            flatten_use_tree_with_globs(&p.tree, prefix, out, globs);
        }
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            if name == "self" {
                if let Some(alias) = prefix.last().cloned() {
                    out.push((alias, prefix.join("::"), true));
                }
            } else {
                prefix.push(name.clone());
                out.push((name, prefix.join("::"), false));
            }
        }
        UseTree::Rename(r) => {
            let ident = r.ident.to_string();
            let type_only = ident == "self";
            if !type_only {
                prefix.push(ident);
            }
            out.push((r.rename.to_string(), prefix.join("::"), type_only));
        }
        UseTree::Group(g) => {
            for item in &g.items {
                flatten_use_tree_with_globs(item, prefix.clone(), out, globs);
            }
        }
        UseTree::Glob(_) => {
            if !prefix.is_empty() {
                globs.push(prefix.join("::"));
            }
        }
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
