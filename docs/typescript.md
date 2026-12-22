# Pudding for TypeScript

[Quick start](#quick-start) · [Vitest](#runs-in-vitest) · [Writing laws](#writing-laws) · [Proofs](#supplying-a-proof) · [CLI](#command-line-and-configuration) · [Model checking](#state-machine-model-checking)

## The bug a test missed

This function counts the pages of a list.

```ts
// pages.ts
export function pageCount(items: number, perPage: number): number {
  return Math.floor(items / perPage) + 1
}
```

Its unit test passes, because 25 is not a multiple of 10.

```ts
// pages.test.ts
test('25 items at 10 a page take 3 pages', () => {
  expect(pageCount(25, 10)).toBe(3)
})
```

A law says what must hold for any number of items at any page size.

```ts
// pages.law.ts
import { domain, expect, law, type Integer } from '@bytewaveco/pudding'

import { pageCount } from './pages'

type Items = Integer<1, 1_000_000>
type PerPage = Integer<1, 100>

law('every item is on a page', domain<[Items, PerPage]>(), ([items, perPage]) => {
  expect(pageCount(items, perPage) * perPage >= items).toBe(true)
})

law('the last page is never empty', domain<[Items, PerPage]>(), ([items, perPage]) => {
  expect((pageCount(items, perPage) - 1) * perPage < items).toBe(true)
})
```

Vitest runs the test and both laws together.

<p align="center">
  <img alt="A Vitest run: the unit test passes on its one input, the law &quot;every item is on a page&quot; is proved for 100,000,000 inputs, and the law &quot;the last page is never empty&quot; fails with the counterexample items = 1, perPage = 1" src="../assets/vitest.svg" width="760">
</p>

The first law is proved. The second is false, and the run names an input that
breaks it: one item at one per page gives two pages. Change the body to
`Math.ceil(items / perPage)` and both laws are proved for all 100,000,000
combinations.

`pages.ts` is not annotated, rewritten or moved. Law files type-check, format
and refactor with the rest of the project.

## Quick start

```sh
npm install --save-dev @bytewaveco/pudding@beta typescript
```

Add the Vitest plugin so law files are collected automatically and proved in a single run:

```ts
import { pudding } from '@bytewaveco/pudding/vitest'
// vitest.config.ts
import { defineConfig } from 'vitest/config'

export default defineConfig({
  plugins: [pudding()],
})
```

You can also skip the plugin and add `"**/*.law.ts"` to `test.include`; each
file then runs Pudding on its own when its first law starts.

Write a `*.law.ts` file next to the code and run `npx vitest`. Without Vitest
there is nothing to configure:

```sh
npx pudding                 # check every *.law.ts
npx pudding watch           # check again on every change
```

Pudding needs Node 24 and a TypeScript 7 compiler in your project. For
the imports above, use an ES module project (`"type": "module"` in
`package.json`). Check the output for runtime cross-check warnings. Lean 4.36
comes with `npm install` on macOS and Linux, arm64 and x64. Law files do not
have to be listed in a tsconfig, and a project without a tsconfig works.

<details>
<summary><b>Projects on an older TypeScript</b></summary>

Pudding reads your code with the compiler your project already has, so the
laws are checked against the same TypeScript as everything else. It is a peer
dependency, and either of these serves:

- `typescript` 7.0 or newer;
- [`tsrs`](https://github.com/oxc-project/tsrs), the Rust port of TypeScript 7.

When both are installed, `typescript` is used if it is version 7, and `tsrs`
otherwise. Set `PUDDING_COMPILER` to `typescript` or `tsrs` to choose. Each run
names the compiler it used in its last lines.

A project can keep an older `typescript` for its other tools and give Pudding
`tsrs`. Package managers then report that `typescript` is older than Pudding
asks for, and need to be told that this is intended. With npm, in
`package.json`:

```json
{ "overrides": { "@bytewaveco/pudding": { "typescript": "$typescript" } } }
```

With pnpm, in `pnpm-workspace.yaml`:

```yaml
peerDependencyRules:
  allowedVersions:
    '@bytewaveco/pudding>typescript': '6'
```

</details>

<details>
<summary><b>Where Lean comes from</b></summary>

Lean arrives as an optional dependency: a package of about 110 MB holding the
part of Lean that Pudding uses. Where it did not arrive, because optional
dependencies are switched off (for example `npm install --omit=optional` when
sharing one cached Lean across multiple worktrees or CI jobs) or the package
manager skipped it, `pudding` offers to download Lean the first time, and
`npx pudding install-lean` does the same without asking. That fetches the
official Lean release, checks it against a recorded SHA-256, trims and strips
it, and keeps the same part of it in a cache shared by all your projects. To
use a Lean you already have, set `PUDDING_LEAN` to the binary; a Lean
installed with elan is found on its own.

</details>

## Runs in Vitest

A law file is a Vitest test file. Each law is a test next to your unit tests,
and watch mode, `-t`, the UI and editor integrations work as they do for any
test. `describe`, `law.skip`, `law.only` and `law.todo` become their Vitest
counterparts.

Check the status of each passing test. Pudding marks a proof as `proved`.
If it can only execute the law, the test carries a `checked` or `sampled`
note. Set `strict` in `pudding.config.ts` to fail those tests.

A failing test shows the counterexample and points at the `expect` that broke:

```
 FAIL  src/pages.law.ts > the last page is never empty
LawFailed: the expectation does not hold
  expect((pageCount(items, perPage) - 1) * perPage < items).toBe(true)
  with items = 1, perPage = 1
  actual:   false
  expected: true
 ❯ src/pages.law.ts:12:3
```

With the `pudding()` plugin from `@bytewaveco/pudding/vitest`, Pudding runs
once in Vitest's global setup for all law files, hands each worker its file's
results, and re-runs only affected law files in watch mode. Without the plugin,
each file runs Pudding on its own when its first law starts, which costs a few
hundred milliseconds more per file. Laws that fall back to _checked_ or
_sampled_ are annotated and emit a warning so they show up in Vitest's default
reporter too. Vitest is an optional peer dependency, version 3 or newer.

## Checked by Lean 4

Pudding does not decide for itself whether a law holds. It turns each `expect`
into a theorem and gives it to Lean, a proof assistant whose kernel checks
every proof. This law

```ts
law('abs is never negative', domain<bigint>(), (x) => {
  expect(abs(x) >= 0n).toBe(true)
})
```

becomes this theorem about every integer:

```lean
theorem c0 (x0 : Int) : (decide ((0 : Int) ≤ (if (decide (x0 < (0 : Int))) then (-x0) else x0))) = true := by grind
```

You do not write Lean or read it. The theorems are generated, and
`pudding --emit laws.lean` writes them out when you want to look, annotated
with each law's name, location and input names.

Laws over small finite inputs, such as booleans, unions and small bounded
integers, are decided by evaluating every case in the kernel, and never need
help. Large consecutive linear `Integer<Min, Max>` ranges and unbounded inputs
(`bigint`, `string`) go to Lean's `grind`, which handles linear arithmetic,
case splits, and division and remainder by constants, with repeated
subexpressions shared via `let`-bindings. A theorem counts only when Lean
reports no error for it and confirms that it rests on nothing but Lean's
standard axioms, so an unfinished proof (`sorry`) is rejected.

### Comparing implementations and composing proofs

This section describes the source checkout. The published beta.11 predates `reference` and `contract`.

Use `reference(name, domain, actual, oracle)` to compare an implementation
with a simple executable specification on the same input. Both functions
run in cross-checks. For multiple arguments, take a tuple and destructure it.

```ts
import { contract, domain, expect, law, reference } from '@bytewaveco/pudding'

import { abs, clamp } from './money.ts'

reference('absolute value agrees with the larger of both signs', domain<bigint>(), abs, (x) =>
  x > -x ? x : -x,
)

contract('ordered clamp bounds', domain<[bigint, bigint, bigint]>(), clamp, {
  requires: (_, lo, hi) => lo <= hi,
  ensures: (result, _, lo, hi) => lo <= result && result <= hi,
})

law(
  'two clamped shares stay within the budget',
  domain<[bigint, bigint]>(),
  ([a, b]) => {
    expect(clamp(a, 0n, 40n) + clamp(b, 0n, 60n) <= 100n).toBe(true)
  },
  { using: [clamp] },
)
```

The [runnable example](../examples/contracts.law.ts) proves the bounds from
the function body. For the budget law, Pudding proves each call meets
`requires` and reasons about any result allowed by `ensures`. The caller
can only be proved if the contract is also proved in the same run. Without
`using`, Pudding inlines the implementation as usual. See the
[contract limits](supported-subset.md#contracts) before adopting this pattern.

A proof establishes exactly the property you wrote. A clamp that always
returns the lower bound would satisfy this contract. Add a reference law
to specify the exact behavior when that matters.

### Supplying a proof

When `grind` is not enough, pass a Lean tactic script:

```ts
law(
  'a product of positives is positive',
  domain<[bigint, bigint]>(),
  ([a, b]) => {
    if (a > 0n && b > 0n) expect(a * b > 0n).toBe(true)
  },
  { proof: 'intro h; simp_all; exact Int.mul_pos h.1 h.2' },
)
```

You or an agent can work on a proof with ordinary Lean tooling, starting from
the emitted theorems. Lean rejects scripts that leave goals open. A script is a sequence of tactics and nothing else. It
is checked in a file of its own under `lean --trust=0`, and lexed preflight to make sure delimiters balance and
no Lean commands, declarations, attributes, metaprogramming escapes (`run_tac`, `by_elab`), `native_decide`, `unsafe`/`partial` modifiers, or unallowlisted `set_option` directives can escape or weaken the tactic block. The Lean that
comes with `npm install` holds only the part of Lean's library Pudding itself uses; a proof that names other lemmas needs
`pudding install-lean --full` or your own Lean.

## Writing laws

```ts
law(name, domain<T>(), input => { ... }, options?)
law(name, () => { ... }, options?)          // fixed values, no domain
law.skip(...)   law.only(...)   law.todo(name)
describe(name, () => { ... })               // also describe.skip, describe.only
```

`domain<T>()` describes the inputs by type.

| Type                                                           | Inputs covered                                                                       |
| -------------------------------------------------------------- | ------------------------------------------------------------------------------------ |
| `boolean`, a union of string, bigint or number literals        | every member                                                                         |
| `bigint`, `string`                                             | every value                                                                          |
| `Integer`                                                      | every whole number a `number` holds exactly                                          |
| `Integer<Min, Max>`                                            | every whole number from `Min` to `Max`                                               |
| an object type                                                 | every plain object with exactly its properties, in every combination of their values |
| a tuple                                                        | every combination of its elements                                                    |
| a union of types (objects, mixed scalars, `null`, `undefined`) | every alternative                                                                    |
| an optional property                                           | the property with every value, and the object without it                             |

A plain `number` cannot be an input, because it also covers fractions, NaN and
infinities. Functions that take a `number` accept an `Integer`. An object type
with an index signature, such as `Record<string, boolean>`, cannot be an input
either, because its values cannot be listed.

A law's callback is an ordinary synchronous function, and a law file contains
only declarations and calls to `law()`, `reference()`, `contract()` and
`describe()` at its top level. This lets Pudding read every registered law.

Inside a law you can declare values, loop, guard with `if`, leave early with
`return`, call helpers that assert, and assert with `expect(a)` matchers:
`toEqual`, `toBe`, `toBeGreaterThan`, `toBeGreaterThanOrEqual`, `toBeLessThan`,
`toBeLessThanOrEqual`, `toBeUndefined`, `toBeDefined`, `toBeNull`,
`toBeTruthy`, `toBeFalsy`, `toHaveLength`, `toContain`, `toThrow`, and their
`.not` forms.

## What it can prove

Pudding reads only the code a law reaches, and a module may contain anything
else. It proves laws about the plain data and arithmetic that business rules
are made of. The [examples](../examples) cover money, orders, stock, ballots, job
queues and leave requests.

- **Proved:** booleans, bigints, strings and whole numbers; objects, arrays
  and tuples; `null` and `undefined`, with `??`, `?.`, defaults, `typeof` and
  `in`; `if`, `switch` and loops of known length; local changes in place;
  functions in any module, with rest/spread arguments and callbacks that keep
  a running total; `const` tables and constant `enum`s; `Object.keys`/`values`/`entries`/`hasOwn`/
  `fromEntries`/`freeze`/`assign`; `Map` and `Set` (including `.delete`, `.clear`, `.forEach`, `.keys`,
  `.values`, `.entries`, and ES2025 `Set` algebra); `try`/`catch`; `Math` rounding and `Number`/`Boolean`/`Array.isArray`
  helpers; array methods (`.map`, `.filter`, `.flatMap`, `.flat`, `.find`,
  `.findIndex`, `.findLast`, `.findLastIndex`, `.reduce`, `.reduceRight`,
  `.forEach`, `.some`, `.every`, `.includes`, `.indexOf`, `.lastIndexOf`,
  `.concat`, `.join`, `.at`, `.slice`, `.with`, `.toSpliced`, `.reverse`, `.toReversed`, `.push`,
  `.pop`, `.shift`, `.unshift`, `.sort`, `.toSorted`); and string methods on
  known strings and static affixes.
- **Refused:** fractions, loops whose length depends on an input, recursion,
  classes, async code, regular expressions and library calls.

A refused law is not lost. Pudding executes it against the real code, on every
input of a finite domain or a sample of an unbounded one, and reports it as
_checked_ or _sampled_, never as proved. It is promoted to _proved_ when the
subset grows. [The supported subset](supported-subset.md) lists every
construct, with the limits worth knowing.

## What a run reports

```
$ npx pudding --reporter verbose
 ✗ money.law.ts (3 laws)
   ✓ clamp stays within its bounds
   ✗ clamp is idempotent
      the expectation does not hold
      money.law.ts:12:3  expect(clamp(clamp(x, lo, hi), lo, hi)).toEqual(clamp(x, lo, hi))
      with x = 0n, lo = 0n, hi = -1n
      actual:   0n
      expected: -1n
   ~ dollars survive a round trip  executed on sampled inputs, not proved
      note: not proved: calling `.split` on a string whose value is not known here is not supported (money.ts:7:17)

  Laws    1 proved, 1 sampled only, 1 failed
  Proofs  3 theorems, 0 finite cases, Lean 4.36.0, TypeScript 7.0.2
  Time    353 ms (ts 48 ms, prove 266 ms, cross-check 33 ms)
```

| State                 | Meaning                                                                                                                     |
| --------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| **proved**            | Lean accepted a proof for every input.                                                                                      |
| **checked**           | The code is outside the supported subset, so the law was executed against the real code for every input of a finite domain. |
| **sampled**           | As above, but the domain is unbounded, so the law was executed on a sample.                                                 |
| **failed**            | The law is false, proves nothing, or could not be verified at all.                                                          |
| **skipped**, **todo** | Marked that way, or filtered out.                                                                                           |

A failed law says why:

- **A counterexample.** The inputs are named as the law names them, shrunk toward minimal values, with both sides of the failed equality.
- **A throw that can be reached**, including division by zero, a lookup with a key the table does not have, reading a property of `null` or `undefined`, and a function that ends without returning. A law holds only if the code it calls cannot throw for the inputs it covers (unless asserted with `expect(() => ...).toThrow()`, and aside from JavaScript runtime resource exhaustion such as call-stack or memory limits — see [What a proof means](#what-a-proof-means)).
- **A law file that throws when it is loaded.** Nothing in it holds at run time, whatever was proved.
- **A number that stops being exact.** A result beyond 2^53 − 1, a remainder by zero, or a `Math.round` of a quotient whose dividend reaches 2^52 either way.
- **A lookup that could find something every object inherits.** `table[key]` with a key that may be `"toString"` reads a function, which is not modeled.
- **An expectation that is never reached.** A guard that is never true would otherwise pass silently. When Pudding can neither find an input that reaches an expectation nor prove that none exists, the law keeps its verdict and carries a note saying so.
- **No proof and no counterexample.** The law may be true but beyond the automation. [Supply a proof](#supplying-a-proof).
- **A disagreement between the model and the running code.** See [What a proof means](#what-a-proof-means).

`--strict` turns _checked_ and _sampled_ into failures, for CI on modules where
only a proof will do.

## Command line and configuration

```
pudding [filters...]        check law files whose path contains a filter
pudding watch [filters...]  check again whenever a file changes
pudding install-lean        download the Lean runtime
pudding skill               print the bundled agent SKILL.md
```

| Option                 | Effect                                                                                         |
| ---------------------- | ---------------------------------------------------------------------------------------------- |
| `-t, --name <pattern>` | only laws whose full name matches the regular expression                                       |
| `-w, --watch`          | same as the `watch` command                                                                    |
| `--strict`             | fail when a law was only executed, not proved                                                  |
| `--reporter <name>`    | `default`, `verbose`, `json` or `github`                                                       |
| `--no-cache`           | ignore results from earlier runs                                                               |
| `--no-cross-check`     | do not execute laws against the real code                                                      |
| `--emit <file>`        | also write the generated Lean source                                                           |
| `--receipt <file>`     | write a JSON verification receipt with SHA-256 input digests, authored proofs, and taint flags |
| `--cwd <dir>`          | project directory                                                                              |

The `github` reporter is chosen automatically inside GitHub Actions and
annotates the lines that failed. The same run is available from code as
`run()` in `@bytewaveco/pudding/runner`.

A `pudding.config.ts` is optional, and applies under Vitest too.

```ts
import { defineConfig } from '@bytewaveco/pudding'

export default defineConfig({
  include: ['src/**/*.law.ts'], // default: **/*.law.ts
  exclude: ['src/legacy/**'],
  tsconfig: '.nuxt/tsconfig.app.json', // whose paths and options to read the laws with
  strict: false, // fail laws that were only executed
  crossCheck: true, // execute laws against the real code
  reporter: 'default',
})
```

`tsconfig` matters when your imports use path aliases that the root
`tsconfig.json` does not define, as in a Nuxt project.

## How it works

<p align="center">
  <img alt="Your law file and your code go into Pudding. The TypeScript 7 compiler reads them, each law is translated into obligations, and Lean 4 proves them, while each law is also executed against the real code. When Lean accepts, the law holds for every input. When Lean rejects, Pudding reports a counterexample." src="../assets/how-it-works.svg" width="760">
</p>

1. **Read.** The TypeScript 7 compiler API type-checks the law files and resolves every name and type. Type errors stop the run. In `watch` mode Pudding tracks each law file's transitive imports and reference directives to re-check affected law files on edits (press Enter at any time for a full rescan).
2. **Translate.** Each law is evaluated symbolically. Pudding inlines functions unless a law requests a verified contract. It resolves objects, arrays and loops, then generates obligations over booleans, integers and strings for each `expect`, call precondition, reachable `throw`, division or number that could stop being exact.
3. **Prove.** Obligations over small finite inputs become one Lean theorem each, decided by evaluating every case in the kernel. Large consecutive linear integer ranges and unbounded inputs are handed to `grind` (with shared subexpressions bound via `let` and cached Lean header snapshots speeding up startup), with a slower fallback before a rejection is reported.
4. **Explain.** For a rejected obligation Pudding searches for a counterexample by evaluating the compiled model in JavaScript and shrinks unbounded counterexamples toward minimal values.
5. **Cross-check.** In a worker thread, each law is executed against the real code and compared with the compiled model.

Proved theorems are remembered by their full text and the Lean version, so
Lean is only asked about what changed. They are remembered once for the
whole machine, in Pudding's cache directory (`PUDDING_CACHE_DIR` moves it),
so a new worktree or another project does not prove them again. Each version
of Pudding keeps its own. The TypeScript
side is read afresh on every run: reusing a whole result would mean guessing
that nothing affecting module resolution had changed.

All runs on the machine share one limit of a Lean process per core, so
Vitest proving several law files at once does not start a Lean per core for
each of them. Where the temporary directory cannot hold the limit, Lean runs
without it.

## Reviewing a change

These review tools are available in the source checkout. See the
[reference and contract examples](../examples/contracts.law.ts) for ways to
strengthen a law after finding a gap.

Run `pudding --regressions` to print a Node test for a concrete failing
input. With `--json`, look for `finding.regression`. Save one snippet as
a sibling `*.test.ts` of the **law file** and run `node --test path/to/file.test.ts`
from the project root. The test calls `replayLaw` from
`@bytewaveco/pudding/runner` in a fresh worker with the original structured
input, using the project's TypeScript import resolution. It runs without
Lean. A missing or duplicate full law name fails the test. Keep the original
assertion around. Weakening it also weakens the replay.

Pudding only emits a test when it can reconstruct the law input. A failed
proof alone supplies no input. Pudding omits symbolic loop witnesses,
exactness checks and contract preconditions that lack a corresponding
runtime assertion.

- [`pudding audit`](audit.md) tries deliberately changed implementations against your laws. Use [`pudding audit --changed HEAD`](audit.md#incremental-audits) to focus on local edits. Inspect survivors for missing requirements or equivalent behavior.
- [`pudding diff origin/main`](diff.md) highlights structural changes to specifications. Review domain and predicate edits alongside proof changes.
- `--verbose` shows the generated Lean goal for a failed proof obligation. The JSON reporter exposes `obligation` and `goal` on those findings. Use `--emit` for the full proof file.

## What a proof means

A _proved_ law is a theorem about a model of your code. These are the main
things that stand between that theorem and the code that runs.

- The translator is trusted, so every law is also executed against the real
  code and compared with the model. A disagreement fails the law.
- Inputs are plain data with exactly the properties their type declares.
- A `number` is modeled as the whole number it holds, and every result must be
  proved to stay within 2^53 − 1.
- Built-ins such as `Math` and array methods are modeled as the language
  defines them. If any file of the project assigns to one, no law is proved.

[What a proof means](what-a-proof-means.md) lists everything that stands
between a theorem and the code that runs.

## State-machine model checking

Use [`checkImplementation`](replay.md) to replay actions against an async implementation and compare observations with the model. Coverage of those runs is separate from exploration of the abstract graph.

Laws prove input–output properties of single function calls with Lean 4. For multi-step workflows, retries, out-of-order webhooks, or actor interleavings, `@bytewaveco/pudding/model` provides an explicit-state model checker (BFS + Tarjan SCC) that executes your pure TypeScript transitions directly—via `model()` inside Vitest, or `checkModel()` / `assertModel()` in `node:test` and scripts.

```ts
import { model } from '@bytewaveco/pudding/model'

model('order lifecycle', {
  init: () => ({ status: 'draft' as 'draft' | 'placed' | 'shipped' | 'cancelled', paid: false }),
  actions: {
    pay: (s) => (s.status === 'draft' && !s.paid ? { ...s, paid: true } : undefined),
    place: (s) => (s.status === 'draft' ? { ...s, status: 'placed' } : undefined),
    ship: (s) => (s.status === 'placed' && s.paid ? { ...s, status: 'shipped' } : undefined),
    cancel: (s) =>
      s.status === 'draft' || s.status === 'placed' ? { ...s, status: 'cancelled' } : undefined,
  },
  invariants: {
    'shipped orders are always paid': (s) => s.status !== 'shipped' || s.paid,
  },
  transitions: {
    'terminal orders never change': (prev) =>
      prev.status !== 'shipped' && prev.status !== 'cancelled',
  },
  terminal: (s) => s.status === 'shipped' || s.status === 'cancelled',
  eventually: {
    'every order finishes': (s) => s.status === 'shipped' || s.status === 'cancelled',
  },
})
```

`model()` registers a Vitest `describe` block with one test per property (`invariants`, `transitions`, `reachable`, `canReach`, `terminal`/`deadlockFree`, `eventually`, and `leadsTo`), reporting shortest diff traces on safety violations and lasso traces on liveness cycles (with optional `fair` weak fairness and `strongFair` strong fairness). `eventually` checks `<>Q` starting from initial states; use `leadsTo` with `from: () => true` for recurrence (`[]<>Q`). Use `branch([...])` and `step(label, state)` for nondeterministic branching, `view` for symmetry projection (must preserve equivalence for all checked properties and transitions), `constraint` to bound which states enter exploration (pruned states and transitions into them are not checked), and `maxStates` / `maxDepth` for exploration limits. Plain data (`boolean`, `number`, `bigint`, `string`, `null`, `undefined`, plain objects, arrays, `Date`, `Map`, `Set`) is hashed automatically: plain objects are hashed as unordered records while arrays, `Set`, and `Map` preserve element order. Class instances, built-in subclasses, symbols, and functions require a custom `key` or `view` (note that with a custom `key`, in-place mutation detection covers only the fields reflected in the key).

Unlike `law()`, `@bytewaveco/pudding/model` is runtime explicit-state exploration rather than a Lean proof. It reports whether exploration was `exhaustive`, `bounded`, or `incomplete`, skips properties requiring exhaustive exploration when a run is bounded or incomplete (so they never show as passing in Vitest), and fails them under `{ strict: true }`. See [examples/orders.model.test.ts](../examples/orders.model.test.ts) and [examples/jobs.model.test.ts](../examples/jobs.model.test.ts) for runnable examples alongside their `*.law.ts` counterparts.
