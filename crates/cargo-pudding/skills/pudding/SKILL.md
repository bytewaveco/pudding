---
name: pudding
description: 'Write and review Pudding laws for TypeScript and Rust, diagnose counterexamples and unproved goals, and supply Lean 4 tactic proofs. Use for *.law.ts files, #[pudding::law] tests, or Pudding verification runs.'
---

# Writing Pudding laws and proofs

Start with the behavior the caller relies on. Import the existing function and
write a property that would catch a plausible bug. For example, a page count
must fit every item **and** leave the last page occupied. The first property
alone accepts an extra empty page.

Choose the domain from the API contract. Keep invalid inputs in scope when
error handling is part of the behavior. Check that each guarded assertion can
actually run. If a law fails, preserve the failing input while deciding whether
the implementation or the requirement is wrong.

## TypeScript

Put laws in `*.law.ts`. Import `domain`, `expect` and `law` from
`@bytewaveco/pudding`. Use `Integer<Min, Max>` for bounded whole numbers,
`bigint` for unbounded integers and a tuple for multiple inputs. Import the
function under test from its module. In an ESM project, use a runtime-resolvable
import such as `./pages.ts`.

Run `npx pudding --strict --reporter verbose`. A path fragment selects law
files and `-t` matches law names by regular expression. For Vitest, use the
`pudding()` plugin from `@bytewaveco/pudding/vitest`.

## Rust

Put `#[pudding::law]` functions in `tests/` or a `#[cfg(test)]` module.
Use `assert!`, `assert_eq!` or `assert_ne!`. Choose primitive inputs for the
full machine range, or dereference `pudding::UInt<MIN, MAX>` and
`pudding::Int<MIN, MAX>` for bounded values. Check overflow, division by
zero and signed minimum values. Use checked arithmetic only when it matches
the intended behavior.

Run `cargo pudding --strict --reporter verbose`. Use `-p` for a workspace
package and `-t` for a name substring. `cargo test` runs laws natively.
Use the Pudding CLI to establish proof status.

## When automation stops

- **Counterexample or panic** — reproduce the input and check the failing expression.
- **Vacuous** — inspect guards and early returns for an unreachable assertion.
- **Checked or sampled** — inspect the unsupported construct. Execution alone gives no Lean proof.
- **Runtime disagreement** — keep the reproducer and investigate the translation or module resolution before trusting the result.
- **Unproved** — inspect the generated goal. Failure to find a proof alone does not establish a bug.

Use `npx pudding --emit laws.lean` or `cargo pudding --emit laws.lean`.
Find the theorem for the failing assertion, including its binders, path
conditions and arithmetic checks. Try a short tactic script against that
exact goal. Save it on the law so regeneration preserves it.

### TypeScript proof

```ts
import { domain, expect, law } from '@bytewaveco/pudding'

law(
  'a product of positives is positive',
  domain<[bigint, bigint]>(),
  ([a, b]) => {
    if (a > 0n && b > 0n) expect(a * b > 0n).toBe(true)
  },
  { proof: 'intro h; simp_all; exact Int.mul_pos h.1 h.2' },
)
```

### Rust proof

This law covers products that fit in `i64`. The checked multiplication adds
conditions to the generated goal, so `omega` extracts each positivity fact.

```rust
#[pudding::law(proof = "intro h; simp_all; exact Int.mul_pos (by omega) (by omega)")]
fn positive_product(a: i64, b: i64) {
    if a > 0 && b > 0 {
        match a.checked_mul(b) {
            Some(p) => assert!(p > 0),
            None => {}
        }
    }
}
```

Keep scripts self-contained. Lean must close every goal using the permitted
axioms. Avoid placeholders such as `sorry`, metaprogramming and options that
bypass checking. Rerun the whole suite in strict mode with runtime checks
enabled. Report warnings and any laws that did not reach `proved`.

## Reviewing coverage

Check the installed version's exports and `--help` before using these features.

- In TypeScript, compare against an independent oracle with `reference`. For a reusable bigint guarantee, declare a `contract` first in the same file. Its `ensures` takes the result first. Pass `{ using: [fn] }` to each caller. When filtering by name, select both the contract and its callers.
- In Rust, use `pudding::reference!(actual, oracle)`, `pudding::contract!(pre, call, |r| post)` or `pudding::using!(pre, call, |r| post)` inside a law. The last checks both obligations inline and returns the result.
- Run `npx pudding --regressions` or `cargo pudding --regressions` to preserve a concrete failure. Save the Node test beside the law or paste the Rust test in the same module. Verify that it fails before the fix and passes afterward.
- Run `cargo pudding audit` or `npx pudding audit --changed HEAD` on trusted code. For a differing survivor, check whether the input is in scope before adopting the test from `audit --regressions`.
- Review `npx pudding diff HEAD` for changed domains, guards and assertions.
- For multi-step behavior use `checkModel` from `@bytewaveco/pudding/model` or `pudding::Model`. When using `checkImplementation`, create a fresh instance per history. Report replay coverage separately from model exploration.
- For CI, pass `--receipt receipt.json` on the full run where supported. Check the verdict and taints. Filtering, skipping laws or disabling checks can taint a receipt.
