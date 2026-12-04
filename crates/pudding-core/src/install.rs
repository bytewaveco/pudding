use crate::lean::{self, FALLBACK_IMPORTS, LEAN_VERSION};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::env;
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

fn checksum_for(name: &str) -> Option<&'static str> {
    match name {
        "lean-4.36.0-darwin_aarch64" => {
            Some("49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd")
        }
        "lean-4.36.0-darwin" => {
            Some("476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce")
        }
        "lean-4.36.0-linux" => {
            Some("2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb")
        }
        "lean-4.36.0-linux_aarch64" => {
            Some("35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726")
        }
        _ => None,
    }
}

pub fn toolchain_name() -> Option<String> {
    let suffix = match (env::consts::OS, env::consts::ARCH) {
        ("macos", "aarch64") => "darwin_aarch64",
        ("macos", "x86_64") => "darwin",
        ("linux", "x86_64") => "linux",
        ("linux", "aarch64") => "linux_aarch64",
        _ => return None,
    };
    Some(format!("lean-{LEAN_VERSION}-{suffix}"))
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let mut f = File::open(path).map_err(|e| format!("could not open {}: {e}", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| format!("read error on {}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(format!("{:x}", hasher.finalize()))
}

fn header_imports(text: &str) -> Vec<String> {
    let mut cleaned = String::with_capacity(text.len());
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    let mut depth = 0usize;
    while i < chars.len() {
        if chars[i] == '/' && i + 1 < chars.len() && chars[i + 1] == '-' {
            depth += 1;
            i += 2;
            continue;
        }
        if depth > 0 && chars[i] == '-' && i + 1 < chars.len() && chars[i + 1] == '/' {
            depth -= 1;
            i += 2;
            continue;
        }
        if depth == 0 {
            cleaned.push(chars[i]);
        }
        i += 1;
    }

    let mut imports = Vec::new();
    for raw in cleaned.lines() {
        let no_comment = raw.split("--").next().unwrap_or("").trim();
        if no_comment.is_empty() || no_comment == "module" || no_comment == "prelude" {
            continue;
        }
        let mut rest = no_comment;
        loop {
            let mut stripped = false;
            for kw in ["public ", "private ", "meta "] {
                if let Some(r) = rest.strip_prefix(kw) {
                    rest = r.trim_start();
                    stripped = true;
                }
            }
            if !stripped {
                break;
            }
        }
        let Some(after_import) = rest.strip_prefix("import ") else {
            break;
        };
        let after_all = after_import
            .trim_start()
            .strip_prefix("all ")
            .unwrap_or(after_import)
            .trim();
        for name in after_all.split_whitespace() {
            imports.push(name.to_string());
        }
    }
    imports
}

fn import_closure(toolchain: &Path, roots: &[&str]) -> Result<HashSet<String>, String> {
    let mut seen = HashSet::new();
    let mut stack: Vec<String> = roots.iter().map(|s| (*s).to_string()).collect();
    while let Some(name) = stack.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let mut p = toolchain.join("src").join("lean");
        for seg in name.split('.') {
            p.push(seg);
        }
        p.set_extension("lean");
        if let Ok(src) = fs::read_to_string(&p) {
            for dep in header_imports(&src) {
                stack.push(dep);
            }
        }
    }
    Ok(seen)
}

fn prune_toolchain(target: &Path) -> Result<(), String> {
    let library = target.join("lib").join("lean");
    let closure = import_closure(target, FALLBACK_IMPORTS)?;
    let mut keep: HashSet<PathBuf> = HashSet::new();
    for name in &closure {
        let mut base = library.clone();
        for seg in name.split('.') {
            base.push(seg);
        }
        let base_str = base.to_string_lossy();
        for ext in [".olean", ".olean.server", ".olean.private"] {
            keep.insert(PathBuf::from(format!("{base_str}{ext}")));
        }
    }

    fn visit(dir: &Path, keep: &HashSet<PathBuf>, root_lib: &Path) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_dir() {
                visit(&p, keep, root_lib);
                if fs::read_dir(&p).map(|mut d| d.next().is_none()).unwrap_or(false) {
                    let _ = fs::remove_dir_all(&p);
                }
            } else {
                let is_shared = dir == root_lib
                    && entry.file_name().to_str().is_some_and(is_shared_lib_name);
                if !keep.contains(&p) && !is_shared {
                    let _ = fs::remove_file(&p);
                }
            }
        }
    }

    if let Ok(entries) = fs::read_dir(target) {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let s = name.to_string_lossy();
            if s != "bin" && s != "lib" && !s.starts_with("LICENSE") {
                let _ = fs::remove_dir_all(entry.path());
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    if let Ok(entries) = fs::read_dir(target.join("bin")) {
        for entry in entries.flatten() {
            if entry.file_name() != "lean" {
                let _ = fs::remove_dir_all(entry.path());
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    if let Ok(entries) = fs::read_dir(target.join("lib")) {
        for entry in entries.flatten() {
            let keep_lib = entry.file_name() == "lean"
                || entry.file_name().to_str().is_some_and(is_shared_lib_name);
            if !keep_lib {
                let _ = fs::remove_dir_all(entry.path());
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    visit(&library, &keep, &library);
    Ok(())
}

fn is_shared_lib_name(name: &str) -> bool {
    name.ends_with(".dylib") || name.ends_with(".so") || name.contains(".so.")
}

/// Downloads, SHA-256 verifies, unpacks, and optionally prunes Lean 4.36.0 into
/// Pudding's shared cache directory (or `.toolchain/` when `local = true`).
pub fn install_lean(cwd: &Path, full: bool, local: bool) -> Result<PathBuf, String> {
    let name = toolchain_name().ok_or_else(|| {
        format!(
            "there is no prebuilt Lean for {}-{}; install Lean {LEAN_VERSION} yourself and set PUDDING_LEAN",
            env::consts::OS,
            env::consts::ARCH
        )
    })?;
    let expected_sha = checksum_for(&name).ok_or_else(|| format!("missing SHA-256 for {name}"))?;

    let root = if local {
        cwd.join(".toolchain")
    } else {
        lean::cache_directory()
    };
    let target = root.join(&name);
    let binary = target.join("bin").join("lean");
    let whole = target.join("lib").join("lean").join("Lean.olean").is_file();

    if binary.is_file() && (whole || !full) {
        eprintln!("Lean {LEAN_VERSION} is already installed at {}", target.display());
        return Ok(binary);
    }

    let url = format!("https://github.com/leanprover/lean4/releases/download/v{LEAN_VERSION}/{name}.tar.zst");
    let staging = root.join(format!(".installing-{}", std::process::id()));
    let _ = fs::remove_dir_all(&staging);
    fs::create_dir_all(&staging)
        .map_err(|e| format!("could not create staging dir {}: {e}", staging.display()))?;

    let result = (|| -> Result<PathBuf, String> {
        let archive = staging.join(format!("{name}.tar.zst"));
        eprintln!("Downloading {url}");
        let dl = Command::new("curl")
            .arg("-fSL")
            .arg("--progress-bar")
            .arg("-o")
            .arg(&archive)
            .arg(&url)
            .status()
            .map_err(|e| format!("failed to run curl: {e}"))?;
        if !dl.success() {
            return Err(format!("could not download {url}"));
        }

        let found_sha = sha256_file(&archive)?;
        if found_sha != expected_sha {
            return Err(format!(
                "the download does not match Lean {LEAN_VERSION}: expected SHA-256 {expected_sha}, found {found_sha}"
            ));
        }

        eprintln!("Unpacking");
        let tar_ok = Command::new("tar")
            .arg("--zstd")
            .arg("-xf")
            .arg(&archive)
            .arg("-C")
            .arg(&staging)
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        if !tar_ok {
            // Fallback for platforms where `tar` does not support `--zstd` directly
            let zstd_out = Command::new("zstd")
                .args(["-dc"])
                .arg(&archive)
                .stdout(std::process::Stdio::piped())
                .spawn()
                .map_err(|e| format!("could not unpack archive (`tar --zstd` and `zstd` both failed): {e}"))?;
            let tar_fb = Command::new("tar")
                .arg("-xf")
                .arg("-")
                .arg("-C")
                .arg(&staging)
                .stdin(zstd_out.stdout.unwrap())
                .status()
                .map_err(|e| format!("failed to run tar fallback: {e}"))?;
            if !tar_fb.success() {
                return Err("could not unpack archive (ensure `tar` with zstd support or `zstd` is installed)".into());
            }
        }

        let unpacked = staging.join(&name);
        if !full {
            eprintln!("Pruning to Pudding runtime modules");
            prune_toolchain(&unpacked)?;
        }

        let staged_bin = unpacked.join("bin").join("lean");
        let ver = lean::lean_version(&staged_bin)?;
        let _ = fs::remove_dir_all(&target);
        fs::rename(&unpacked, &target)
            .map_err(|e| format!("failed to move Lean into {}: {e}", target.display()))?;
        eprintln!("Installed Lean {ver} at {}", target.display());
        Ok(binary)
    })();

    let _ = fs::remove_dir_all(&staging);
    result
}
