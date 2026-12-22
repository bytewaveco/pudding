<h1 align="center"><img alt="Pudding" src="assets/header.png" width="360"></h1>

**Prove laws about [TypeScript](#typescript) and [Rust](#rust) functions.**
Write assertions against your existing code. Pudding uses
[Lean 4](https://lean-lang.org) to prove them for every input in the domain
you specify. No production annotations required.

At ten items per page, rounding down and adding one works for 25 items but
gives 20 items an empty third page. Here’s how to check that every item
fits and the last page is occupied, from one item to a million.

## TypeScript

Use Node 24 and an ES module project (`"type": "module"` in `package.json`).

```sh
npm install -D @bytewaveco/pudding@beta typescript@7
```

Save as `pages.law.ts`.

```ts
import { domain, expect, law, type Integer } from '@bytewaveco/pudding'

function pages(items: number) {
  return Math.ceil(items / 10)
}

law('the page count is exact', domain<Integer<1, 1_000_000>>(), (items) => {
  const count = pages(items)
  expect(count * 10 >= items).toBe(true)
  expect((count - 1) * 10 < items).toBe(true)
})
```

Run `npx pudding --strict` or [run laws in Vitest](docs/typescript.md#runs-in-vitest).

[TypeScript guide](docs/typescript.md) · [Supported syntax](docs/supported-subset.md) · [Examples](examples/)

## Rust

Use stable Rust 1.88 or newer. Run these commands in your crate.

```sh
cargo install cargo-pudding --version 0.1.0-beta.11 --locked
cargo add --dev pudding@0.1.0-beta.11
cargo pudding install-lean
```

Save as `tests/pages.rs`.

```rust
use pudding::{UInt, law};

fn pages(items: u64) -> u64 {
    items.div_ceil(10)
}

#[law]
fn page_count_is_exact(items: UInt<1, 1_000_000>) {
    let count = pages(*items);
    assert!(count * 10 >= *items);
    assert!((count - 1) * 10 < *items);
}
```

Run `cargo pudding --strict` for proofs. `cargo test` executes the laws natively.

[Rust guide](docs/rust.md) · [Supported syntax](docs/rust.md#supported-rust-subset) · [Examples](examples-rs/tests/)

## What you get

- **Counterexamples.** Change either implementation to round down and add one. Both CLIs find `items = 10`, which leaves the second page empty.
- **Inspectable proofs.** Add `--emit laws.lean` to see the generated theorems. Both CLIs use `--strict` to fail laws that were only executed (`checked` or `sampled`).
- **State machines.** Explore retries, deadlocks and liveness in [TypeScript](examples/orders.model.test.ts) or [Rust](examples-rs/tests/orders_model.rs). These checks run on a model and report their exploration bounds.

The source checkout adds reference laws, contracts, mutation audits and
regression tests for [TypeScript](docs/typescript.md#reviewing-a-change) and
[Rust](docs/rust.md#reference-laws-and-contracts). TypeScript also supports
[specification diffs](docs/diff.md) and [implementation replay](docs/replay.md).

## Agent skill

Save the [Pudding skill](crates/cargo-pudding/skills/pudding/SKILL.md) as
`.agents/skills/pudding/SKILL.md` in your project. It covers writing laws,
diagnosing failures and supplying Lean proofs in
[TypeScript](crates/cargo-pudding/skills/pudding/SKILL.md#typescript-proof) and
[Rust](crates/cargo-pudding/skills/pudding/SKILL.md#rust-proof).
CLIs built from this checkout print the same file with `npx pudding skill`
or `cargo pudding skill`.

[What a proof means](docs/what-a-proof-means.md) · [Contributing](CONTRIBUTING.md) · [MIT](LICENSE)
