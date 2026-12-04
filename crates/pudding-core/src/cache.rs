use crate::lean;
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::PathBuf;

const CACHE_LIMIT: usize = 50_000;

pub struct ProofCache {
    keys: HashSet<String>,
    lines: usize,
    path: PathBuf,
}

impl ProofCache {
    pub fn load() -> Self {
        let path = lean::cache_directory().join("proved");
        match fs::read_to_string(&path) {
            Ok(text) => {
                let mut keys = HashSet::new();
                let mut lines = 0;
                for line in text.lines() {
                    lines += 1;
                    if line.len() == 32 && line.bytes().all(|b| b.is_ascii_hexdigit()) {
                        keys.insert(line.to_string());
                    }
                }
                Self { keys, lines, path }
            }
            Err(_) => Self {
                keys: HashSet::new(),
                lines: 0,
                path,
            },
        }
    }

    pub fn key(lean_version: &str, defs: Option<&str>, statement: &str) -> String {
        let mut h = Sha256::new();
        h.update(lean::prelude_digest().as_bytes());
        h.update(b"\0");
        h.update(lean_version.as_bytes());
        h.update(b"\0");
        if let Some(d) = defs {
            h.update(d.as_bytes());
        }
        h.update(b"\0");
        h.update(statement.as_bytes());
        let hex = format!("{:x}", h.finalize());
        hex[..32].to_string()
    }

    pub fn contains(&self, key: &str) -> bool {
        self.keys.contains(key)
    }

    pub fn save_added(&mut self, added: &[String]) {
        if added.is_empty() {
            return;
        }
        if let Some(parent) = self.path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        for k in added {
            self.keys.insert(k.clone());
        }
        if self.lines + added.len() > 2 * CACHE_LIMIT {
            let mut all: Vec<&str> = self.keys.iter().map(String::as_str).collect();
            all.sort_unstable();
            if all.len() > CACHE_LIMIT {
                all = all[all.len() - CACHE_LIMIT..].to_vec();
            }
            static CACHE_TMP_SEQ: std::sync::atomic::AtomicU64 =
                std::sync::atomic::AtomicU64::new(0);
            let tmp = self.path.with_extension(format!(
                "{}.{}.tmp",
                std::process::id(),
                CACHE_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            ));
            if fs::write(&tmp, format!("{}\n", all.join("\n"))).is_ok() {
                let _ = fs::rename(&tmp, &self.path);
            }
            self.lines = all.len();
        } else if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(&self.path) {
            for k in added {
                let _ = writeln!(f, "{k}");
            }
            self.lines += added.len();
        }
    }
}
