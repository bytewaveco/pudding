# Model-to-Implementation Replay (`@bytewaveco/pudding/model`)

`checkModel()` and `model()` check properties of an abstract TypeScript state-machine model. `checkImplementation()` and `assertImplementation()` test whether a real (possibly stateful, async, or I/O-backed) implementation conforms to that same `ModelSpec<State>` by replaying legal model histories against fresh implementation instances.

Like `checkModel()`, implementation replay is runtime testing rather than a Lean proof. It verifies that your implementation agrees with the model on every concretely replayed history and reports model completeness separately from concrete replay coverage.

## Quick start

```ts
import { assertImplementation, type ModelSpec } from '@bytewaveco/pudding/model'

interface Order {
  status: 'draft' | 'placed' | 'shipped' | 'cancelled'
  paid: boolean
}

const orderModel: ModelSpec<Order> = {
  init: () => ({ status: 'draft', paid: false }),
  actions: {
    pay: (s) => (s.status === 'draft' && !s.paid ? { ...s, paid: true } : undefined),
    place: (s) => (s.status === 'draft' ? { ...s, status: 'placed' } : undefined),
    ship: (s) => (s.status === 'placed' && s.paid ? { ...s, status: 'shipped' } : undefined),
    cancel: (s) =>
      s.status === 'draft' || s.status === 'placed' ? { ...s, status: 'cancelled' } : undefined,
  },
}

const report = await assertImplementation(
  orderModel,
  {
    create: async (initial) => OrderService.open(initial),
    execute: async (svc, { action }) => {
      if (action === 'pay') await svc.pay()
      else if (action === 'place') await svc.place()
      else if (action === 'ship') await svc.ship()
      else if (action === 'cancel') await svc.cancel()
    },
    observe: (svc) => svc.snapshot(),
    dispose: (svc) => svc.close(),
  },
  { strict: true },
)
```

Use `checkModel(spec)` / `model(...)` to verify the model's own invariants, transition rules, reachability, deadlock freedom, and liveness; use `checkImplementation(spec, adapter, options)` / `assertImplementation(...)` to verify that a real implementation matches the model's transitions.

## Adapter contract

Treat model states and context values as read-only. Create an independent
implementation for each history and return snapshots from `observe` so
later mutations cannot rewrite earlier diagnostics. Keep `project` pure.
Custom `equals` must return a boolean synchronously.

Every replayed history (including every shrink attempt) runs sequentially against a **fresh** implementation instance:

1. `create(initialState, context)` creates a new implementation instance for the history's initial model state. `context` provides `{ initIndex, initLabel?, label?, state }`.
2. `observe(impl, context)` reads the initial observable state (step `0`) and compares it with the initial model state.
3. For each step `1..k`, `execute(impl, step)` drives the implementation using `{ stepIndex, action, stepLabel?, label, branchIndex, prev, next }`, followed immediately by `observe(impl, context)` and a state comparison.
4. `dispose(impl)` (optional) always runs in a `finally` block whenever `create` succeeded, even after mismatches or thrown errors. If `dispose` throws after an earlier failure, the primary failure is preserved and its `disposeError` field records the teardown error; if `dispose` throws after an otherwise passing history, it is reported as a `dispose-error`.

All four lifecycle hooks (`create`, `execute`, `observe`, `dispose`) may be synchronous or return a `Promise`.

### Projection and custom equality

When a model carries ghost state (for example, in-flight message queues or auxiliary counters) that the real implementation does not expose, supply `project`:

```ts
await checkImplementation(paymentModel, {
  create: (initial) => PaymentService.from(initial.stage, initial.balanceCents),
  execute: async (svc, { action, stepLabel }) => {
    if (action === 'deliver') await svc.handleWebhook(stepLabel!)
  },
  project: (s) => ({ stage: s.stage, balanceCents: s.balanceCents }),
  observe: (svc) => svc.getSummary(),
})
```

State equality rules:

- If `equals(expected, observed)` is provided, it decides equality.
- Otherwise, if `project` is provided, `project(expected)` and `observed` are compared with Pudding's canonical plain-data key (exact structural equality on primitives, `-0` vs `0`, `NaN`, `bigint`, `Date`, arrays including holes, ordered `Set`/`Map`, and unordered plain objects).
- Otherwise, the model's own identity function is used: `spec.key` if set, `canonicalKey(spec.view(state))` if `spec.view` is set, or `canonicalKey(state)` by default.

Non-plain objects, built-in subclasses, symbol keys, functions, or circular values returned by `observe()` without `key`, `view`, or `equals` fail closed with `observe-error` instead of silently passing or crashing.

## Model semantics

`checkImplementation()` shares the exact graph explorer used by `checkModel()`:

- `init()`, `actions`, `branch()`, `step(label, state)`, `constraint`, `view`, `key`, `detectMutation`, `maxStates`, `maxDepth`, and `fair`/`strongFair` config checks behave identically.
- If the model itself hits an exploration error (`config-error`, `init-error`, `empty-init`, `key-error`, `constraint-error`, `action-error`, or `state-mutated`), replay is skipped and the report fails with `model.status === 'incomplete'`, `replay.status === 'incomplete'`, `replay.stopReason === 'model-incomplete'`, and the errors in `report.modelErrors`.
- After state collapse, an extra walk or shrink attempt can reach a concrete state that exploration skipped. An action or constraint exception, malformed outcome or detected input mutation there stops replay with the same incomplete status. Coverage retains the work already performed. When a projection or custom comparator can observe fields outside the model key, concrete walks check the whole plain-data input for mutation. Non-plain states fall back to the model key.
- When `spec.view` or `spec.key` collapses distinct raw states into one abstract node, `report.model.collapsed` is `true`, concrete replay still steps the model concretely so every executed transition is legal, and `report.notes` states that coverage is measured over the collapsed model graph.

## History generation and deterministic bounds

Replay runs in two deterministic phases under bounded limits:

1. **Maximal shortest legal histories (Phase 1):** Using the model's BFS spanning forest, Pudding selects the prefix-maximal set of shortest histories covering every explored initial state, state, and transition (no scheduled history is a prefix of another, avoiding redundant `create` calls on chains and trees), ordered shortest-first so shallow bugs are found first.
2. **Optional deterministic extra walks (Phase 2):** Setting `extraHistories > 0` runs additional bounded walks driven by a deterministic PRNG (`seed`, default `1`), prioritizing previously unseen transition pairs `(prevEdge, nextEdge)` to expose hidden-state or multi-cycle bugs that single-pass shortest histories cannot trigger.

Options and defaults:

| Option                            | Default                     | Effect                                                                             |
| --------------------------------- | --------------------------- | ---------------------------------------------------------------------------------- |
| `maxHistories`                    | `256`                       | Maximum number of histories to replay (positive integer)                           |
| `maxSteps`                        | `5_000`                     | Maximum total executed steps across all replayed histories (non-negative integer)  |
| `maxHistoryLength`                | `64`                        | Maximum action length of any single history (`Infinity` or non-negative integer)   |
| `maxStates`                       | `spec.maxStates ?? 10_000`  | Override model exploration state limit                                             |
| `maxDepth`                        | `spec.maxDepth ?? Infinity` | Override model exploration depth limit                                             |
| `extraHistories`                  | `0`                         | Additional deterministic walks beyond Phase 1 shortest histories                   |
| `seed`                            | `1`                         | Deterministic integer PRNG seed for `extraHistories`                               |
| `shrink`                          | `true`                      | Shrink failing histories to a shorter legal history with the same failure          |
| `maxShrinkAttempts`               | `100`                       | Maximum fresh replays attempted while shrinking a failure                          |
| `stopOnFailure`                   | `true`                      | Stop after the first failing history (`false` collects all failures within limits) |
| `strict` (`assertImplementation`) | `false`                     | Fail unless `model.status === 'exhaustive'` and `replay.status === 'complete'`     |

When a history would exceed the remaining `maxSteps` budget, it is truncated to the remaining steps so progress is still made within `coverage.steps <= maxSteps`, and replay stops with `replay.stopReason === 'maxSteps'`.

## Same-failure legal replay shrinking

When a history fails at step `k > 0`, Pudding immediately truncates any unexecuted suffix after step `k` and (when `shrink: true`) searches for a strictly shorter history that satisfies **both** conditions:

1. **Model legality:** Every candidate is re-validated against `spec` (`init`, `actions`, `constraint`) before touching the implementation. Illegal action sequences are never executed or reported.
2. **Same failure signature:** Every failure carries a deterministic `signature`:
   - `state-mismatch`: kind + phase (`init` vs `step`) + failing step `label` + sorted mismatched field paths.
   - Thrown errors (`create-error`, `execute-error`, `observe-error`, `project-error`, `equals-error`, `dispose-error`): kind + phase + failing step `label` + error name + error message.

   A shorter candidate is accepted only if replaying it on a fresh instance produces the exact same `signature`. This prevents shrinking from masking the original failure with an unrelated bug.

Shrinking applies four deterministic moves to fixpoint (within `maxShrinkAttempts`):

1. **Model-graph BFS shortcutting:** Replaces a prefix ending at node `v` with the shortest BFS path to `v`, collapsing long detours in one attempt.
2. **Loop removal:** Deletes repeated-state sub-cycles (largest loops first).
3. **Binary chunk & single-step deletion:** Delta-debugging chunk removal over the prefix.
4. **Alternative initial states:** Tests shorter suffixes from other initial states when `init()` branches.

If an implementation is flaky and no shorter candidate reproduces the failure, the original observed failing history is preserved intact.

## Coverage and model completeness

`ImplementationReport<State, Observed>` keeps model completeness and concrete replay coverage separate so neither can disguise a bound in the other:

- `report.model`: `{ status: 'exhaustive' | 'bounded' | 'incomplete', stopReason?, states, expandedStates, transitions, initStates, maxDepthReached, durationMs, collapsed, unusedActions }`
- `report.replay`: `{ status: 'complete' | 'bounded' | 'stopped' | 'incomplete', stopReason?, durationMs }`
- `report.coverage`: `{ histories, shortestHistories, extraHistories, steps, maxHistoryLengthReached, initStates, totalModelInitStates, states, totalModelStates, transitions, totalModelTransitions, actions, uncoveredActions, totalActions }`

Interpret the two reports together.

- A **bounded model** (`maxStates`, `maxDepth`, or `constraint`) whose explored subgraph is 100% replayed reports `model.status === 'bounded'` alongside `replay.status === 'complete'` and notes that coverage applies to the explored subgraph only.
- An **exhaustive model** whose replay hits `maxHistories`, `maxSteps`, or `maxHistoryLength` reports `model.status === 'exhaustive'` alongside `replay.status === 'bounded'` with exact covered vs total counts.
- Failed transitions are never counted as verified in `coverage.states` / `coverage.transitions`, and shrink replays are tracked in `failure.shrink` rather than inflating main coverage.
- `assertImplementation(spec, adapter, { strict: true })` throws `ImplementationViolationError` unless **both** `model.status === 'exhaustive'` and `replay.status === 'complete'`.

## Failure formatting

`report.format(options?)` and `formatReplayFailure(failure, options?)` render the failure kind, expected/observed values, concise state diff, shrink summary, and step-by-step diff history (pass `{ fullStates: true }` to print full model states at every step):

```text
state-mismatch at step 3 (ship): observed implementation state diverged from model
  Expected: { status: "shipped", paid: true }
  Observed: { status: "placed", paid: true }
  Diff:     status: "shipped" -> "placed"

  History:
    0. [init]   { status: "draft", paid: false }
    1. pay    -> paid: false -> true
    2. place  -> status: "draft" -> "placed"
    3. ship   -> status: "placed" -> "shipped"  ✗
```
