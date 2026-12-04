use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use syn::{
    Attribute, Expr, ExprLit, GenericArgument, Item, ItemConst, ItemEnum, ItemFn, ItemImpl,
    ItemStruct, ItemType, Lit, Meta, PathArguments, Token, Type, UseTree,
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
    pub item: ItemFn,
}

#[derive(Debug, Clone)]
pub struct StructEntry {
    pub fields: Vec<(String, Type)>,
    pub file: PathBuf,
    pub module_path: Vec<String>,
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
    /// Functions indexed by bare name (for unambiguous lookup).
    pub fns_by_name: HashMap<String, Vec<String>>,
    /// Inherent methods indexed by qualified `TypePath::method` or bare `TypeName::method`.
    pub methods: HashMap<String, FnEntry>,
    pub ambiguous_methods: HashSet<String>,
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
                    for (alias, path) in pairs {
                        map.insert(alias, path);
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
                    self.consts.insert(q.clone(), entry);
                    self.consts_by_name.entry(name).or_default().push(q);
                }
                Item::Struct(ItemStruct { ident, fields, .. }) => {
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
                            },
                        );
                        let list = self.structs_by_name.entry(name).or_default();
                        if !list.contains(&q) {
                            list.push(q);
                        }
                    }
                }
                Item::Enum(ItemEnum {
                    ident, variants, ..
                }) => {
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
                        },
                    );
                    let list = self.enums_by_name.entry(name).or_default();
                    if !list.contains(&q) {
                        list.push(q);
                    }
                }
                Item::Fn(func) => {
                    if let Some(law_attr) = parse_law_attr(&func.attrs) {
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
                    } else {
                        let name = func.sig.ident.to_string();
                        let q = qualify(mod_path, &name);
                        self.fns_by_path.insert(
                            q.clone(),
                            FnEntry {
                                file: file.to_path_buf(),
                                module_path: mod_path.to_vec(),
                                item: func.clone(),
                            },
                        );
                        self.fns_by_name.entry(name).or_default().push(q);
                    }
                }
                Item::Impl(ItemImpl {
                    trait_,
                    self_ty,
                    items: impl_items,
                    ..
                }) => {
                    if trait_.is_none()
                        && let Some(ty_name) = last_type_ident(self_ty)
                    {
                        let q_ty = qualify(mod_path, &ty_name);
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
                                    item: item_fn,
                                };
                                // Always store under module-qualified `mod::Type::method`.
                                self.methods.insert(format!("{q_ty}::{m_name}"), entry.clone());
                                // Also store under bare `Type::method` when unambiguous.
                                let bare_key = format!("{ty_name}::{m_name}");
                                if bare_key != format!("{q_ty}::{m_name}") {
                                    if self.ambiguous_methods.contains(&bare_key)
                                        || self.methods.contains_key(&bare_key)
                                    {
                                        self.methods.remove(&bare_key);
                                        self.ambiguous_methods.insert(bare_key);
                                    } else {
                                        self.methods.insert(bare_key, entry);
                                    }
                                }
                            }
                        }
                    } else if let Some((_, trait_path, _)) = trait_
                        && let Some(last) = trait_path.segments.last()
                        && last.ident == "From"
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

    pub fn resolve_method(&self, canonical_ty: &str, method: &str) -> Option<&FnEntry> {
        let qkey = format!("{canonical_ty}::{method}");
        if let Some(e) = self.methods.get(&qkey) {
            return Some(e);
        }
        let bare = canonical_ty.rsplit("::").next().unwrap_or(canonical_ty);
        let bkey = format!("{bare}::{method}");
        if !self.ambiguous_methods.contains(&bkey) {
            return self.methods.get(&bkey);
        }
        None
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
        let cleaned = self.normalize_path(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if self.structs.contains_key(&key) {
            return Ok(Some(key));
        }
        let local = qualify(mod_path, &key);
        if self.structs.contains_key(&local) {
            return Ok(Some(local));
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
        let cleaned = self.normalize_path(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if self.enums.contains_key(&key) {
            return Ok(Some(key));
        }
        let local = qualify(mod_path, &key);
        if self.enums.contains_key(&local) {
            return Ok(Some(local));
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
        let cleaned = self.normalize_path(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if let Some(e) = self.fns_by_path.get(&key) {
            return Some(e);
        }
        // Check same module
        let local = qualify(mod_path, &key);
        if let Some(e) = self.fns_by_path.get(&local) {
            return Some(e);
        }
        // Check inherent associated function `Type::fn` (qualified or bare)
        if cleaned.len() >= 2 {
            let ty_segs = &cleaned[..cleaned.len() - 1];
            let fn_name = &cleaned[cleaned.len() - 1];
            if let Ok(Some(st_key)) = self.resolve_struct(file, mod_path, ty_segs)
                && let Some(e) = self.resolve_method(&st_key, fn_name)
            {
                return Some(e);
            }
            if let Ok(Some(en_key)) = self.resolve_enum(file, mod_path, ty_segs)
                && let Some(e) = self.resolve_method(&en_key, fn_name)
            {
                return Some(e);
            }
            let assoc = format!("{}::{}", cleaned[cleaned.len() - 2], fn_name);
            if !self.ambiguous_methods.contains(&assoc)
                && let Some(e) = self.methods.get(&assoc)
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
        let cleaned = self.normalize_path(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if let Some(t) = self.type_aliases.get(&key) {
            return Some(t);
        }
        let local = qualify(mod_path, &key);
        if let Some(t) = self.type_aliases.get(&local) {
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
        let cleaned = self.normalize_path(file, mod_path, path_segs);
        let key = cleaned.join("::");
        if let Some(c) = self.consts.get(&key) {
            return Some(c);
        }
        let local = qualify(mod_path, &key);
        if let Some(c) = self.consts.get(&local) {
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

    fn normalize_path(&self, file: &Path, mod_path: &[String], segs: &[String]) -> Vec<String> {
        let first = segs[0].as_str();
        let file_prefix = self.file_crate.get(file).map(String::as_str).unwrap_or("");
        if first == "crate" {
            let mut out = Vec::new();
            if !file_prefix.is_empty() {
                out.push(file_prefix.to_string());
            }
            out.extend_from_slice(&segs[1..]);
            return out;
        }
        if !self.crate_name.is_empty() && first == self.crate_name {
            return segs[1..].to_vec();
        }
        if first == "self" {
            let mut out = mod_path.to_vec();
            out.extend_from_slice(&segs[1..]);
            return out;
        }
        if first == "super" {
            let mut out = mod_path.to_vec();
            let mut rest = segs;
            while rest.first().map(String::as_str) == Some("super") {
                out.pop();
                rest = &rest[1..];
            }
            out.extend_from_slice(rest);
            return out;
        }
        // Check module imports (walk up inline module chain too)
        for len in (0..=mod_path.len()).rev() {
            let key = module_key(file, &mod_path[..len]);
            if let Some(imps) = self.imports.get(&key)
                && let Some(target) = imps.get(first)
            {
                let mut out: Vec<String> = if let Some(rest) = target.strip_prefix("crate::") {
                    let mut v = Vec::new();
                    if !file_prefix.is_empty() {
                        v.push(file_prefix.to_string());
                    }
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
                return out;
            }
        }
        segs.to_vec()
    }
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
    let slice = if comps[0] == "src" || comps[0] == "tests" {
        &comps[1..]
    } else {
        &comps[..]
    };
    let mut out = Vec::new();
    for (i, seg) in slice.iter().enumerate() {
        let is_last = i + 1 == slice.len();
        if is_last {
            let stem = seg.strip_suffix(".rs").unwrap_or(seg);
            if !matches!(stem, "lib" | "main" | "mod") {
                out.push(stem.to_string());
            }
        } else {
            out.push(seg.clone());
        }
    }
    out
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

fn last_type_ident(ty: &Type) -> Option<String> {
    if let Type::Path(tp) = ty {
        tp.path.segments.last().map(|s| s.ident.to_string())
    } else {
        None
    }
}

struct ParsedLawAttr {
    name: Option<String>,
    proof: Option<String>,
    strict: bool,
}

fn parse_law_attr(attrs: &[Attribute]) -> Option<ParsedLawAttr> {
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
        let mut parsed = ParsedLawAttr {
            name: None,
            proof: None,
            strict: false,
        };
        if let Meta::List(list) = &attr.meta {
            let _ = list.parse_nested_meta(|meta| {
                if meta.path.is_ident("strict") {
                    parsed.strict = true;
                    return Ok(());
                }
                if meta.path.is_ident("name") {
                    let _eq: Token![=] = meta.input.parse()?;
                    let expr: Expr = meta.input.parse()?;
                    if let Expr::Lit(ExprLit {
                        lit: Lit::Str(s), ..
                    }) = expr
                    {
                        parsed.name = Some(s.value());
                    }
                    return Ok(());
                }
                if meta.path.is_ident("proof") {
                    let _eq: Token![=] = meta.input.parse()?;
                    let expr: Expr = meta.input.parse()?;
                    if let Expr::Lit(ExprLit {
                        lit: Lit::Str(s), ..
                    }) = expr
                    {
                        parsed.proof = Some(s.value());
                    }
                    return Ok(());
                }
                Ok(())
            });
        }
        return Some(parsed);
    }
    None
}

pub fn format_fields_debug(fields: &BTreeMap<String, String>) -> String {
    fields
        .iter()
        .map(|(k, v)| format!("{k} = {v}"))
        .collect::<Vec<_>>()
        .join(", ")
}
