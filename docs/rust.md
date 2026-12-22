# Pudding for Rust

Write laws as ordinary Rust tests against existing functions. Run them with
`cargo test` and prove them with `cargo pudding` and Lean 4.

## Quick start

In a crate using stable Rust 1.88 or newer, install the CLI and add the test dependency.

```sh
cargo install cargo-pudding --version 0.1.0-beta.11 --locked
cargo add --dev pudding@0.1.0-beta.11
cargo pudding install-lean
```

Add a law under `tests/` and run `cargo pudding --strict`. The
[agent skill](../crates/cargo-pudding/skills/pudding/SKILL.md#rust) includes
a worked proof. The `skill` subcommand and `--receipt` are available in
builds from this checkout.

## Workspace crates

| Crate                                      | Purpose                                                                                                                                                                                                                                                                        |
| ------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `crates/pudding-core`                      | Shared language-agnostic engine: DAG IR, simplifier, evaluator, Lean 4 backend (with process timeouts, cross-process slot throttling, chunk-split retries, and `install-lean`), header snapshot + prelude-versioned global theorem cache, and counterexample search/shrinking. |
| `crates/pudding-napi`                      | Thin Node-API (`cdylib`) binding over `pudding-core` so `@bytewaveco/pudding` (TypeScript) can run the Rust engine in-process under `PUDDING_BACKEND=rust`.                                                                                                                    |
| `crates/pudding` + `crates/pudding-macros` | Zero-dependency dev-dependency crate providing `#[pudding::law]`, `#[derive(pudding::Domain)]`, bounded integer wrappers (`Int`, `UInt`, `USize`), runtime fallback/cross-checking, and the `Model` explicit-state model checker.                                              |
| `crates/cargo-pudding`                     | `cargo pudding` CLI (including `install-lean`, pre-proof `cargo check` gate, batched `cargo test` cross-checking, and `--reporter github`), `syn`-based Rust-to-IR symbolic translator, and `--bridge` / `--rpc` JSON bridge.                                                  |
| `examples-rs`                              | Unannotated Rust examples (`pages`, `money`, `orders`, `stock`, `lists`) with laws and state-machine models.                                                                                                                                                                   |

## Writing laws

Production code stays untouched:

```rust
// src/pages.rs
pub fn page_count(items: u64, per_page: u64) -> u64 {
    items.div_ceil(per_page)
}
```

Laws live in `tests/` (or `#[cfg(test)] mod laws`) and expand into normal `#[test]` functions:

```rust
// tests/pages_law.rs
use my_crate::pages::page_count;
use pudding::{UInt, law};

type Items = UInt<1, 1_000_000>;
type PerPage = UInt<1, 100>;

#[law(name = "every item is on a page")]
fn every_item_is_on_a_page(items: Items, per_page: PerPage) {
    assert!(page_count(*items, *per_page) * *per_page >= *items);
}

#[law(name = "the last page is never empty")]
fn last_page_is_never_empty(items: Items, per_page: PerPage) {
    assert!((page_count(*items, *per_page) - 1) * *per_page < *items);
}
```

Supply a Lean tactic script when built-in automation is not enough (for example, inductive proofs over recursive functions or nonlinear arithmetic):

```rust
#[law(
    name = "a product of positives is positive",
    proof = "intro h; simp_all; exact Int.mul_pos (by omega) (by omega)"
)]
fn product_of_positives(a: i64, b: i64) {
    if a > 0 && b > 0 {
        match a.checked_mul(b) {
            Some(p) => assert!(p > 0),
            None => {}
        }
    }
}
```

## Reference laws and contracts

The following features are available in builds from this checkout.
Use the qualified macro paths inside a `#[pudding::law]` or a helper it calls.
The [clamp example](../examples-rs/tests/contracts.rs) uses all three.

```rust
#[pudding::law]
fn ordered_clamp(x: i64, lo: i64, hi: i64) {
    pudding::contract!(lo <= hi, clamp(x, lo, hi), |r| lo <= r && r <= hi);
    if lo <= hi {
        pudding::reference!(clamp(x, lo, hi), x.max(lo).min(hi));
    }
}
```

`reference!` compares two expressions with `assert_eq!`. Choose an independent
oracle. `contract!` checks the postcondition when the precondition holds.
An unreachable assertion can fail the vacuity check.

Use `pudding::using!(limit >= 0, clamp(x, 0, limit), |r| 0 <= r && r <= limit)`
to require the precondition at a call site, check the result and return it.
Put that expression in a reusable test helper. Rust inlines the implementation
and verifies both obligations at each call. TypeScript can instead use a
previously proved abstract guarantee. All three Rust macros also execute
in ordinary Cargo tests.

## Mutation audits

```sh
cargo pudding audit --limit 24
cargo pudding audit examples-rs -t clamp --json
cargo pudding audit --regressions
```

Run this on a trusted crate. Supply the member directory when starting
from a virtual workspace. The auditor copies the Cargo workspace into a
temporary directory and uses a private build target. It skips build and
dependency caches. Symlinks in the copied tree and relative dependencies
outside the workspace can prevent staging. Build scripts and tests still
run with your permissions.

The selected laws must all prove with native cross-checks enabled. Filter
by law name with `-t` if some laws require runtime fallback. The auditor
tries changes to reached free functions in the member's `src/`, including
constant and parameter returns, boundary edits and reversed operands.
It visits functions in turn, with a default limit of 24 mutations, a
180-second baseline timeout and 30 seconds per verification after that.

Concrete failures kill a mutation. A survivor must prove the same laws
again. Compiler failures, timeouts and incomplete checks are inconclusive.
Survivors are advisory. For simple integer and boolean functions without
nested calls, Pudding tries to prove equivalence over the full parameter
types or show a differing input. Before reporting a difference it verifies
and executes both results at that input. Other comparisons remain unknown.
`--json` exposes `mutants[].analysis` and `--regressions` prints tests that
preserve the original behavior where the two versions differ. Review the
domain and paste a chosen test into the implementation's module.

## Counterexample regressions

Run `cargo pudding --regressions` or add `--reporter json` and read
`laws[].regression`. For a concrete failure with reconstructible scalar
arguments, including bounded integers, Pudding prints a `#[test]` with
the law body and a fixed input. Paste it beside the law and run
`cargo test regression_`. Confirm it fails before fixing the bug. Reports
without a replayable witness omit the test.

## Running

```sh
cargo pudding install-lean                         # install trimmed Lean 4.36.0 (or --full / --local)
cargo pudding skill                                # print the bundled agent SKILL.md
cargo test                                         # executes all laws natively (checked/sampled)
cargo run -p cargo-pudding -- --reporter verbose -p examples-rs examples-rs
cargo run -p cargo-pudding -- --strict examples-rs # fail if any law was only executed, not proved
cargo run -p cargo-pudding -- --emit laws.lean examples-rs
cargo run -p cargo-pudding -- --receipt receipt.json examples-rs
cargo run -p cargo-pudding -- --reporter github examples-rs
```

Before proving, `cargo-pudding` runs `cargo check --tests` so type errors are caught by `rustc` before symbolic translation (pass `--no-check` to skip). Cross-checking and fallback execution run in a single batched `cargo test --no-fail-fast` pass instead of spawning `cargo test` per law. On GitHub Actions (`GITHUB_ACTIONS=true`), `--reporter github` is selected automatically and emits `::error` annotations.

`cargo-pudding` discovers Lean 4 automatically from `PUDDING_LEAN`, the shared cache (`PUDDING_CACHE_DIR`, `~/Library/Caches/pudding`, `~/.cache/pudding`), `@bytewaveco/pudding-lean-*` in `node_modules/`, `.toolchain/` (walking ancestors of the target project, working directory, and the `cargo-pudding` binary, including git worktree roots), `elan`, or `PATH`, and shares the exact same global `proved` theorem cache and Lean header snapshots with the TypeScript CLI.

## Supported Rust subset

Pudding reads only the code a law reaches. Any construct outside the exact subset is refused with its source location and falls back to native `cargo test` execution (`checked` or `sampled`), never a false proof.

- **Types:** `bool`, `i8..i128`, `u8..u128`, `isize`, `usize`, bounded `Int<MIN, MAX>`, `UInt<MIN, MAX>`, `USize<MIN, MAX>`, `String`/`&str`, `Option<T>`, `Result<T, E>`, unit and data-carrying `enum`s (tuple and struct variants), plain named `struct`s (resolved by module/crate path, `pub use` re-exports, `Self` in `impl` blocks, or unambiguous bare name), tuples, scalar `Vec<T>` / `&[T]`, and bounded constructed non-scalar `Vec<T>` / `&[T]` (up to 64 elements).
- **Arithmetic, bitwise & overflow safety:** `+`, `-`, `*`, `/`, `%`, unary `-`, `!` (boolean and integer bitwise NOT), `.abs()`, and bitwise `&`, `|`, `^`, `<<`, `>>` (and compound `&=`, `|=`, `^=`, `<<=`, `>>=`) emit exact Rust overflow, shift-count `< bit_width`, division-by-zero, and signed `MIN / -1` obligations (proving debug and release builds agree without panicking, with exact fixed-width two's-complement masking and logical vs. arithmetic right shifts). Also models lossless primitive widening `T::from(x)` / `.into()`, `.checked_add/sub/mul/div/rem/neg/abs/shl/shr`, `.saturating_add/sub/mul/div/neg/abs`, `.wrapping_add/sub/mul/div/rem/neg/abs/shl/shr`, `.abs_diff`, `.min`, `.max`, `.clamp` (with `lo <= hi` panic check), and unsigned `.div_ceil`.
- **Control flow, workspaces & generics:** `let` / `let mut`, `let ... else`, local scoped `use` items inside blocks, reassignment and compound assignments (locals, `*mut_ref`, and struct fields), `if`/`else` and `match` (including value-producing branches where one or more arms diverge via `return`/`panic!`), `if let` (`Option`, `Result`, enums), `match` (literals, ranges, tuples, fixed slice patterns, unit/tuple/struct enums, structs, `Option`, `Result`, wildcards), early `return`, `?` on `Option` and `Result` (including workspace `impl From<E1> for E2` error conversion, `Dst::from(x)`, and `.into()`), `Option`/`Result` combinators (`.map`, `.map_err`, `.and_then`, `.filter`, `.ok_or`, `.ok_or_else`, `.unwrap_or`, `.unwrap_or_else`, `.ok`, `.err`), fixed constant-range `for` loops (up to 64 iterations), multi-crate workspace dependencies via `cargo metadata`, `pub use` re-export chains, helper functions (including simple monomorphized generic helpers), inherent `&self`/`self`/`&mut self` methods with `Self` substitution, non-aliased `&mut` local/field parameters across calls, and pure self-recursive scalar functions checked by Lean's termination checker.
- **Strings & collections:** UTF-8 byte `.len()`, `.is_empty()`, `.starts_with`, `.ends_with`, `.contains`, `+`, `.push_str`, `String::from`/`new`; `vec![]`, array literals `[...]`, fixed-array indexing `arr[i]` (with bounds obligation) and `.get(i)`, `Vec` `.len()`, `.is_empty()`, `.contains()`, `.first()`, `.push()`, `.reverse()`, `.as_slice()`, `.to_vec()`, and `.iter()` chains (`.copied`, `.cloned`, `.rev`, `.any`, `.all`, `.find`, `.map`, `.filter`, `.fold`, `.collect`, `.count`).
- **Assertions & panics:** `assert!`, `assert_eq!`, `assert_ne!`, and `panic!` / `unreachable!` / `todo!` / `unimplemented!` (must be proved unreachable).
- **Refused (falls back to execution):** `unsafe`, floating-point (`f32`/`f64`), narrowing/sign-changing `as` casts or lossy `T::from`, symbolic unbounded non-scalar `Vec<T>` law parameters, `?` error conversions without a workspace `impl From`, aliased `&mut` borrows or `&mut` of arbitrary expressions, dynamic `while`/`loop`, recursive data-carrying enums, const-generic or recursive generic functions, trait dispatch beyond `From`, external (non-workspace) crate calls, and unknown macros (such as `format!`).

## State-machine model checking (`pudding::Model`)

For multi-step workflows, `pudding::Model` provides an explicit-state BFS + Tarjan SCC checker mirroring `@bytewaveco/pudding/model` (`new`, `new_many`, `action`, `branch_action`, `constraint`, `view`, `invariant`, `transition`, `reachable`, `can_reach`, `terminal`, `eventually`, `leads_to`, `weak_fair`, `weak_fair_all`, `strong_fair`, `strong_fair_all`, `max_states`, `max_depth`, `strict`, with concrete lasso cycle traces on liveness failures). See [examples-rs/tests/orders_model.rs](../examples-rs/tests/orders_model.rs).

## Sharing `pudding-core` with TypeScript

Build the native Node-API addon and run the TypeScript package on the Rust core:

```sh
cargo build --release -p pudding-napi
PUDDING_BACKEND=rust npm test
PUDDING_BACKEND=rust PUDDING_COMPILER=tsrs npm run proof
PUDDING_BACKEND=rust npm run fuzz -- --seed 3 --programs 300
```

When `PUDDING_BACKEND=rust` is set, [src/rust-bridge.ts](../src/rust-bridge.ts) loads `pudding-napi` in-process via `process.dlopen` (`PUDDING_NAPI_ADDON`, installed `@bytewaveco/pudding-core-<platform>-<arch>`, or local `target/{release,debug}/`), falling back to `cargo-pudding --rpc` if no native addon is found. To package the addon for npm distribution, run `npm run pack:napi -- <out-dir>` (automated across all 4 platforms by the `core` target in `.github/workflows/release.yml`, alongside the `crates` target for crates.io).

## Differential fuzzing

```sh
cargo test -p cargo-pudding --test fuzz -- --nocapture
```

Generates random Rust functions over `i8` and `u8`, compiles and runs them with `rustc -C overflow-checks=on` for ground truth, and verifies that true laws are proved and mutated/panicking laws are never reported as proved.
