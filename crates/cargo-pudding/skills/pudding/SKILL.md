---
name: pudding
description: Write and verify Pudding laws, state-machine models, Lean 4 proof scripts, and CI verification receipts for TypeScript and Rust codebases.
---

# Pudding Verification Skill

Pudding proves laws about existing, unannotated TypeScript (`*.law.ts`) and Rust (`#[pudding::law]`) functions using Lean 4 (`--trust=0` + axiom audit), and verifies multi-step protocols with explicit-state model checking (`@bytewaveco/pudding/model` / `pudding::Model`).

## Core soundness rules

1. **Never weaken a law or add vacuous guards to make a run pass.** If a law fails with a counterexample, fix the bug in the implementation or discuss the intended contract.
2. **Never bypass checks to hide failures.** Do not drop `--strict`, add `--no-cross-check`, add `--no-check`, or use `law.skip` / `#[ignore]` to silence a failing or unproved law.
3. **Never write `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `run_tac`, `by_elab`, `@[...]`, or `set_option debug.*` in `{ proof }` scripts.** Pudding rejects these preflight and audits `#print axioms` against `propext`, `Classical.choice`, and `Quot.sound` only.
4. **Treat `checked` / `sampled` as execution, not proof.** A law is formally proved only when its status is `proved` (and in CI receipts, `verdict === "proved"` with zero `taints`).

## TypeScript workflow (`@bytewaveco/pudding`)

Write `*.law.ts` files next to production code without modifying or annotating production functions:

```ts
import { domain, expect, law, type Integer } from '@bytewaveco/pudding'
import { pageCount } from './pages'

type Items = Integer<1, 1_000_000>
type PerPage = Integer<1, 100>

law('every item is on a page', domain<[Items, PerPage]>(), ([items, perPage]) => {
  expect(pageCount(items, perPage) * perPage >= items).toBe(true)
})
```

- Prefer `Integer<Min, Max>` or `bigint` instead of plain `number` (which includes `NaN`, infinities, and fractions).
- Use `pudding` CLI or Vitest (`pudding()` plugin from `@bytewaveco/pudding/vitest`):
  - `npx pudding --strict --reporter verbose`
  - `npx pudding --strict --receipt receipt.json`
  - `npx pudding --emit laws.lean` to inspect generated Lean theorems.
- For multi-step state machines and liveness (`eventually`, `leadsTo`, fairness), use `model` / `checkModel` from `@bytewaveco/pudding/model`.

## Rust workflow (`cargo-pudding` + `pudding`)

Write laws in `tests/` or `#[cfg(test)] mod laws` using `#[pudding::law]` and `#[derive(pudding::Domain)]`:

```rust
use my_crate::pages::page_count;
use pudding::{UInt, law};

type Items = UInt<1, 1_000_000>;
type PerPage = UInt<1, 100>;

#[law(name = "every item is on a page")]
fn every_item_is_on_a_page(items: Items, per_page: PerPage) {
    assert!(page_count(*items, *per_page) * *per_page >= *items);
}
```

- Run `cargo pudding --strict --reporter verbose` (or `cargo pudding --strict --receipt receipt.json`).
- Use `cargo pudding --emit laws.lean` to inspect generated Lean obligations.
- Use `pudding::Model` for explicit-state protocol/workflow checking.

## Authoring Lean `{ proof }` scripts

Most laws are proved automatically (`decide +kernel` for small finite domains, `grind` + nonlinear fallbacks for large/unbounded domains). When a law reports *unproved* (common for nonlinear arithmetic or induction over recursive functions):

1. Emit the generated Lean file: `npx pudding --emit laws.lean` (or `cargo pudding --emit laws.lean`).
2. Inspect the theorem signature and binder names (`x0`, `x1`, …) in `laws.lean`.
3. Supply a minimal, self-contained tactic script via `{ proof: '...' }` (TS) or `#[law(proof = "...")]` (Rust).
4. Allowed `set_option` targets inside scripts are limited to safe resource/tactic options (`maxRecDepth`, `maxHeartbeats`, `grind.*`, `omega.*`, `simp.*`, `pp.*`).
5. Re-run with `--strict` and confirm the law lands in `proved` with zero errors.

## CI verification receipts (`--receipt`)

Pass `--receipt <path>` to emit a canonical `schema_version: 1` JSON receipt containing:

- `verdict`: `"proved"` only when every law succeeded with zero `taints`; `"tainted"` when checks were weakened (`--no-cross-check`, `--no-check`, filtered run, `checked`/`sampled`/`skipped` laws, or warnings); `"failed"` otherwise.
- `inputs`: SHA-256 digests (snapshotted as files are read) of law files, reached/indexed source files, and primary config/manifest files (`pudding.config.*` / `tsconfig.json` or `Cargo.toml`).
- `authored_proofs`: inventory and SHA-256 digests of explicit `{ proof }` scripts used by successfully proved laws (omits failed or unproved laws).
- `lean_trust_level`: `0` (Lean runs with `--trust=0`).
