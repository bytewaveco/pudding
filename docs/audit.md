# Specification mutation audit

`pudding audit` tests whether your proved laws actually pin down the behavior of
your TypeScript implementations. It introduces small mutations into reached
local source files and re-runs Pudding in strict mode with runtime cross-check
enabled. If all of the same laws still prove on a mutant, the mutant
_survived_ — signaling either an under-specified law or a semantically
equivalent mutation.

Audit results are **advisory**. Surviving mutants do not invalidate any proof
and do not fail the command. Setup, compilation or strict baseline errors
stop the audit.

## Usage

```sh
pudding audit [filters...]               # audit up to 24 prioritized mutations
pudding audit money --limit 16           # filter law files and bound mutations
pudding audit money --json               # machine-readable JSON report
pudding audit --cwd path/to/project
```

`pudding audit` accepts the same positional path filters as `pudding`, plus:

- `--limit <n>`: maximum number of mutations to evaluate (default: `24`).
- `--json` / `--reporter json`: emit a structured JSON report with `advisory: true`.
- `--cwd <dir>`: project directory to audit.

## Scope and isolation

Use trusted projects. Pudding loads your project configuration, compiler and
dependencies and executes law code. Temporary staging protects source files
from mutation edits. It does not sandbox arbitrary code or its side effects.

Pudding discovers the local functions reached from the selected law files.
It stages the relevant source files, adjusted TypeScript configuration and
module metadata under the system temporary directory. External packages are
linked. Law files, declaration files and external packages are never mutated.
Audit does not emit Lean files or verification receipts.

The staged baseline must pass strict mode with runtime cross-checks and
prove at least one law. The auditor tries constant returns and compatible
arguments first, then changes individual guards, branches, operators and
literals. It interleaves functions so a small budget covers more of the
implementation. Mutant projects relax only the unused-local and
unused-parameter checks, so ignoring a parameter can expose a missing law.

For example, a clamp that always returns its lower bound can satisfy both
bounds and idempotence. An independent reference for the exact value rules
that out. Changing a comparison from `<` to `<=` at an equal boundary may
leave behavior identical. Inspect survivors before adding a requirement.

## Checking a survivor

Run `pudding audit money --limit 40` in this repository. One survivor
changes the first clamp comparison from `x < lo` to `x <= lo`. Check it
independently in a law file next to [money.ts](../examples/money.ts).

```ts
import { domain, reference } from '@bytewaveco/pudding'

import { clamp } from './money.ts'

function variant(x: bigint, lo: bigint, hi: bigint) {
  if (x <= lo) return lo
  return x > hi ? hi : x
}

reference(
  'same output for ordered bounds',
  domain<[bigint, bigint, bigint]>(),
  ([x, lo, hi]) => (lo <= hi ? clamp(x, lo, hi) : 0n),
  ([x, lo, hi]) => (lo <= hi ? variant(x, lo, hi) : 0n),
)
```

Both sides agree for ordered bounds. Without the guard, `clamp(0n, 0n, -1n)`
returns `-1n` and the variant returns `0n`. Decide whether reversed bounds
belong in the intended domain before adding a law about them.

## Outcome classification

Audit strictly separates concrete refutations, inconclusive outcomes, and
advisory survivors:

| Status         | Reason            | Meaning                                                                                                                                                 |
| -------------- | ----------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `killed`       | `counterexample`  | A baseline-proved law failed with concrete counterexample inputs (from Lean + search or runtime cross-check).                                           |
| `killed`       | `throws`          | A baseline-proved law failed with an unexpected runtime throw or division-by-zero input.                                                                |
| `killed`       | `inexact`         | A baseline-proved law failed due to JS number overflow, `NaN`, or rounding inexactness.                                                                 |
| `killed`       | `vacuous`         | Pudding proved the mutation made a law's expectation unreachable (vacuous).                                                                             |
| `survived`     | `proved`          | **Advisory.** Strict `run()` succeeded with no errors, runtime cross-check completed cleanly, and the **exact same** baseline-proved laws proved again. |
| `inconclusive` | `unproved`        | Lean could not prove the mutated law and no counterexample was found (not counted as killed or survived).                                               |
| `inconclusive` | `unsupported`     | The mutation introduced code outside Pudding's supported subset or failed termination checking without producing a counterexample.                      |
| `inconclusive` | `timeout`         | The mutant exceeded its per-mutant time budget and its worker process group was terminated.                                                             |
| `inconclusive` | `typecheck`       | The mutated source did not typecheck.                                                                                                                   |
| `inconclusive` | `crosscheck`      | Runtime cross-check did not complete cleanly.                                                                                                           |
| `inconclusive` | `mismatch`        | The translated model disagreed with runtime execution.                                                                                                  |
| `inconclusive` | `law-set-changed` | The set of proved laws differed from baseline without a concrete refutation.                                                                            |
| `inconclusive` | `infra`           | Worker crash or unexpected project error.                                                                                                               |

A mutant is **never** marked `killed` merely because Lean failed to prove it
(`unproved`) or timed out, and is **never** marked `survived` unless baseline
passed and the exact same laws proved again with runtime cross-check intact.

## Execution limits

By default up to four workers group mutations by source file, reuse the
compiler session and rerun only affected law files. JSON includes timings
for discovery, staging, baseline verification and mutation checks.

A mutant has 15 seconds. On POSIX a timeout kills the worker process group,
including its Lean children. Pudding restores the staged file and uses a
fresh worker for the next mutation. The mutation phase has a separate
180-second budget. `truncatedByTimeout` and `truncatedByLimit` indicate
when candidates were left untested.
