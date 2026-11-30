import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import test from 'node:test'

import {
  assertModel,
  branch,
  checkModel,
  formatStateDiff,
  ModelViolationError,
  step,
} from '../dist/model.js'

const ROOT = resolve(import.meta.dirname, '..')
const FIXTURES = join(ROOT, 'test', 'fixtures')
const VITEST_BIN = join(ROOT, 'node_modules', 'vitest', 'vitest.mjs')

function runVitest(args: readonly string[]) {
  return spawnSync(process.execPath, [VITEST_BIN, ...args], {
    cwd: ROOT,
    encoding: 'utf8',
  })
}

test('catches shortest multi-step transition counterexample on unfenced lease', () => {
  type Client = 'a' | 'b'

  interface LeaseState {
    leaseHolder: Client | null
    currentToken: number
    storageToken: number
    clients: Record<Client, { holding: boolean; token: number }>
  }

  const report = checkModel<LeaseState>({
    init: () => ({
      leaseHolder: null,
      currentToken: 0,
      storageToken: 0,
      clients: {
        a: { holding: false, token: 0 },
        b: { holding: false, token: 0 },
      },
    }),
    actions: {
      acquire: (s) => {
        if (s.leaseHolder !== null || s.currentToken >= 2) return undefined
        const clients: Client[] = ['a', 'b']
        return branch(
          clients
            .filter((c) => !s.clients[c].holding)
            .map((client) => {
              const token = s.currentToken + 1
              return step(client, {
                ...s,
                leaseHolder: client,
                currentToken: token,
                clients: { ...s.clients, [client]: { holding: true, token } },
              })
            }),
        )
      },
      expire: (s) => (s.leaseHolder !== null ? { ...s, leaseHolder: null } : undefined),
      writeUnfenced: (s) => {
        const clients: Client[] = ['a', 'b']
        return branch(
          clients
            .filter((c) => s.clients[c].holding)
            .map((client) => {
              const tok = s.clients[client].token
              return step(`${client}@tok${tok}`, {
                ...s,
                storageToken: tok,
                clients: { ...s.clients, [client]: { holding: false, token: 0 } },
                leaseHolder: s.leaseHolder === client ? null : s.leaseHolder,
              })
            }),
        )
      },
    },
    transitions: {
      'storage token never decreases': (prev, next) => next.storageToken >= prev.storageToken,
    },
  })

  assert.equal(report.ok, false)
  assert.equal(report.status, 'exhaustive')
  assert.equal(report.violations.length, 1)
  const violation = report.violations[0]!
  assert.equal(violation.kind, 'transition')
  assert.equal(violation.property, 'storage token never decreases')
  assert.equal(violation.trace.length, 6)
  assert.equal(violation.trace[4]!.state.storageToken, 2)
  assert.equal(violation.trace[5]!.state.storageToken, 1)

  const formatted = report.format()
  assert.match(formatted, /transition "storage token never decreases" violated/)
  assert.match(formatted, /storageToken: 2 -> 1/)
  assert.match(formatted, /writeUnfenced\(a@tok1\)/)
})

test('detects deadlocks when a non-terminal state has no enabled actions', () => {
  interface State {
    step: 'start' | 'stuck' | 'done'
  }

  const report = checkModel<State>({
    init: () => ({ step: 'start' }),
    actions: {
      goStuck: (s) => (s.step === 'start' ? { step: 'stuck' } : undefined),
      finish: (s) => (s.step === 'start' ? { step: 'done' } : undefined),
    },
    terminal: (s) => s.step === 'done',
  })

  assert.equal(report.ok, false)
  assert.equal(report.violations[0]?.kind, 'deadlock')
  assert.equal(report.violations[0]?.trace.length, 2)
  assert.equal(report.violations[0]?.trace[1]?.state.step, 'stuck')
})

test('eventually catches finite counterexample when a fault drops the only message', () => {
  interface NetState {
    inFlight: boolean
    delivered: boolean
  }

  const report = checkModel<NetState>({
    init: () => ({ inFlight: true, delivered: false }),
    actions: {
      deliver: (s) => (s.inFlight ? { inFlight: false, delivered: true } : undefined),
      drop: (s) => (s.inFlight ? { inFlight: false, delivered: false } : undefined),
    },
    eventually: {
      'message is delivered': (s) => s.delivered,
    },
  })

  assert.equal(report.ok, false)
  const v = report.violations[0]!
  assert.equal(v.kind, 'eventually')
  assert.equal(v.cycle, undefined)
  assert.deepEqual(
    v.trace.map((t) => t.action),
    [undefined, 'drop'],
  )
})

test('eventually checks <>Q from initial states so non-absorbing milestones pass', () => {
  interface PipelineState {
    stage: 'start' | 'authorized' | 'archived'
  }

  const report = checkModel<PipelineState>({
    init: () => ({ stage: 'start' }),
    actions: {
      authorize: (s) => (s.stage === 'start' ? { stage: 'authorized' } : undefined),
      archive: (s) => (s.stage === 'authorized' ? { stage: 'archived' } : undefined),
    },
    eventually: {
      'passes through authorized': (s) => s.stage === 'authorized',
    },
    leadsTo: {
      'always returns to authorized (recurrence)': {
        from: () => true,
        to: (s) => s.stage === 'authorized',
      },
    },
  })

  assert.equal(report.ok, false)
  assert.equal(report.violations.length, 1)
  assert.equal(report.violations[0]?.section, 'leads-to')
  assert.equal(report.violations[0]?.property, 'always returns to authorized (recurrence)')
})

test('weak fairness distinguishes unfair starvation cycles from genuinely fair cycles', () => {
  interface WorkerState {
    phase: 'ready' | 'retrying' | 'done'
  }

  const continuousSpec = {
    init: (): WorkerState => ({ phase: 'ready' }),
    actions: {
      retry: (s: WorkerState) =>
        s.phase === 'ready'
          ? { phase: 'retrying' as const }
          : s.phase === 'retrying'
            ? { phase: 'ready' as const }
            : undefined,
      complete: (s: WorkerState) => (s.phase !== 'done' ? { phase: 'done' as const } : undefined),
    },
    eventually: {
      'work completes': (s: WorkerState) => s.phase === 'done',
    },
  }

  const withoutFair = checkModel(continuousSpec)
  assert.equal(withoutFair.ok, false)
  assert.equal(withoutFair.violations[0]?.kind, 'eventually')
  assert.ok(withoutFair.violations[0]?.cycle && withoutFair.violations[0].cycle.length >= 2)
  assert.match(withoutFair.format(), /repeats from step/)

  const withFair = checkModel({ ...continuousSpec, fair: ['complete'] })
  assert.equal(withFair.ok, true)
  assert.equal(withFair.status, 'exhaustive')

  const intermittent = checkModel<WorkerState>({
    init: () => ({ phase: 'ready' }),
    actions: {
      retry: (s) =>
        s.phase === 'ready'
          ? { phase: 'retrying' }
          : s.phase === 'retrying'
            ? { phase: 'ready' }
            : undefined,
      complete: (s) => (s.phase === 'ready' ? { phase: 'done' } : undefined),
    },
    fair: ['complete'],
    eventually: {
      'work completes': (s) => s.phase === 'done',
    },
  })

  assert.equal(intermittent.ok, false)
  assert.equal(intermittent.violations[0]?.kind, 'eventually')
  assert.ok(intermittent.violations[0]?.cycle && intermittent.violations[0].cycle.length >= 2)
})

test('strongFair rules out intermittent-enable retry loops while still catching unfair-free sub-SCCs', () => {
  interface RetryState {
    phase: 'ready' | 'retrying' | 'stuck_a' | 'stuck_b' | 'done'
  }

  const retryLoopPasses = checkModel<RetryState>({
    init: () => ({ phase: 'ready' }),
    actions: {
      retry: (s) =>
        s.phase === 'ready'
          ? { phase: 'retrying' }
          : s.phase === 'retrying'
            ? { phase: 'ready' }
            : undefined,
      complete: (s) => (s.phase === 'ready' ? { phase: 'done' } : undefined),
    },
    strongFair: ['complete'],
    eventually: {
      'work completes': (s) => s.phase === 'done',
    },
  })
  assert.equal(retryLoopPasses.ok, true)

  const subSccStillCaught = checkModel<RetryState>({
    init: () => ({ phase: 'ready' }),
    actions: {
      retry: (s) =>
        s.phase === 'ready'
          ? { phase: 'retrying' }
          : s.phase === 'retrying'
            ? { phase: 'ready' }
            : undefined,
      enterStuck: (s) => (s.phase === 'retrying' ? { phase: 'stuck_a' } : undefined),
      bounceStuck: (s) =>
        s.phase === 'stuck_a'
          ? { phase: 'stuck_b' }
          : s.phase === 'stuck_b'
            ? { phase: 'stuck_a' }
            : undefined,
      recoverFromStuck: (s) => (s.phase === 'stuck_b' ? { phase: 'ready' } : undefined),
      complete: (s) => (s.phase === 'ready' ? { phase: 'done' } : undefined),
    },
    strongFair: ['complete'],
    eventually: {
      'work completes': (s) => s.phase === 'done',
    },
  })
  assert.equal(subSccStillCaught.ok, false)
  assert.equal(subSccStillCaught.violations[0]?.kind, 'eventually')
  assert.match(subSccStillCaught.format(), /strongly-fair cycle/)
  assert.ok(
    subSccStillCaught.violations[0]?.cycle?.every(
      (stepItem) => stepItem.state.phase === 'stuck_a' || stepItem.state.phase === 'stuck_b',
    ),
  )

  const badStrongFair = checkModel({
    init: () => ({ n: 0 }),
    actions: { inc: (s) => ({ n: s.n + 1 }) },
    strongFair: ['typo'],
  })
  assert.equal(badStrongFair.ok, false)
  assert.equal(badStrongFair.violations[0]?.kind, 'config-error')
})

test('view collapses symmetric states while still detecting mutations to hidden fields', () => {
  interface PoolState {
    workers: readonly ('idle' | 'busy' | 'done')[]
    auditLog: string[]
  }

  const withoutView = checkModel<PoolState>({
    init: () => ({ workers: ['idle', 'idle', 'idle'], auditLog: [] }),
    actions: {
      advance: (s) =>
        branch(
          [0, 1, 2].flatMap((i) => {
            const cur = s.workers[i]!
            if (cur === 'done') return []
            const next = [...s.workers]
            next[i] = cur === 'idle' ? 'busy' : 'done'
            return [step(`w${i}`, { workers: next, auditLog: s.auditLog })]
          }),
        ),
    },
  })

  const withView = checkModel<PoolState>({
    init: () => ({ workers: ['idle', 'idle', 'idle'], auditLog: [] }),
    actions: {
      advance: (s) =>
        branch(
          [0, 1, 2].flatMap((i) => {
            const cur = s.workers[i]!
            if (cur === 'done') return []
            const next = [...s.workers]
            next[i] = cur === 'idle' ? 'busy' : 'done'
            return [step(`w${i}`, { workers: next, auditLog: s.auditLog })]
          }),
        ),
    },
    view: (s) => [...s.workers].sort(),
  })

  assert.equal(withoutView.states, 27)
  assert.equal(withView.states, 10)

  const hiddenMutation = checkModel<PoolState>({
    init: () => ({ workers: ['idle', 'idle', 'idle'], auditLog: [] }),
    actions: {
      mutateHidden: (s) => {
        s.auditLog.push('mutated')
        return { workers: ['busy', 'idle', 'idle'], auditLog: [] }
      },
    },
    view: (s) => [...s.workers].sort(),
  })
  assert.equal(hiddenMutation.ok, false)
  assert.equal(hiddenMutation.violations[0]?.kind, 'state-mutated')

  const bothKeyAndView = checkModel({
    init: () => ({ n: 0 }),
    actions: {},
    key: (s) => String(s.n),
    view: (s) => s.n,
  })
  assert.equal(bothKeyAndView.ok, false)
  assert.equal(bothKeyAndView.violations[0]?.kind, 'config-error')
})

test('constraint prunes out-of-scope states without false deadlocks and marks run bounded', () => {
  const report = checkModel({
    init: () => ({ n: 0 }),
    actions: {
      inc: (s) => ({ n: s.n + 1 }),
    },
    constraint: (s) => s.n <= 5,
    invariants: {
      'stays within constraint': (s) => s.n <= 5,
    },
    deadlockFree: true,
    eventually: {
      'reaches 100': (s) => s.n === 100,
    },
  })

  assert.equal(report.ok, true)
  assert.equal(report.status, 'bounded')
  assert.equal(report.stopReason, 'constraint')
  assert.equal(report.states, 6)
  assert.ok(report.notes.some((n) => n.includes('constraint')))
})

test('leadsTo checks P ~> Q, records trigger step, and fails when vacuous', () => {
  interface State {
    requested: boolean
    granted: boolean
    aborted: boolean
  }

  const failing = checkModel<State>({
    init: () => ({ requested: false, granted: false, aborted: false }),
    actions: {
      request: (s) => (!s.requested ? { ...s, requested: true } : undefined),
      grant: (s) => (s.requested && !s.granted && !s.aborted ? { ...s, granted: true } : undefined),
      abort: (s) => (s.requested && !s.granted && !s.aborted ? { ...s, aborted: true } : undefined),
    },
    leadsTo: {
      'every request is granted': {
        from: (s) => s.requested,
        to: (s) => s.granted,
      },
      'impossible trigger is caught as vacuous': {
        from: (s) => s.granted && s.aborted,
        to: (s) => s.granted,
      },
    },
  })

  assert.equal(failing.ok, false)
  const leadsToViolation = failing.violations.find((v) => v.kind === 'leads-to')!
  assert.equal(leadsToViolation.triggerIndex, 1)
  assert.match(failing.format(), /◄ trigger/)

  const vacuousViolation = failing.violations.find((v) => v.kind === 'vacuous')!
  assert.equal(vacuousViolation.property, 'impossible trigger is caught as vacuous')
})

test('reachable, canReach, and unusedActions catch unreachable targets and traps', () => {
  interface WorkflowState {
    status: 'draft' | 'rejected' | 'approved' | 'trapped' | 'archived'
  }

  const report = checkModel<WorkflowState>({
    init: () => ({ status: 'draft' }),
    actions: {
      reject: (s) => (s.status === 'draft' ? { status: 'rejected' } : undefined),
      resubmit: (s) => (s.status === 'rejected' ? { status: 'draft' } : undefined),
      approve: (s) => (s.status === 'draft' ? { status: 'approved' } : undefined),
      trap: (s) => (s.status === 'draft' ? { status: 'trapped' } : undefined),
      neverEnabled: (s) => (s.status === 'archived' ? { status: 'draft' } : undefined),
    },
    reachable: {
      'approved is reachable': (s) => s.status === 'approved',
      'impossible state': (s) => s.status === 'archived',
    },
    canReach: {
      'rejected can still recover to approved': {
        from: (s) => s.status === 'rejected',
        to: (s) => s.status === 'approved',
      },
      'trapped can reach approved': {
        from: (s) => s.status === 'trapped',
        to: (s) => s.status === 'approved',
      },
    },
  })

  assert.equal(report.ok, false)
  assert.deepEqual(report.unusedActions, ['neverEnabled'])
  assert.ok(report.notes.some((n) => n.includes('neverEnabled')))

  const reachableFail = report.violations.find((v) => v.kind === 'reachable')
  assert.equal(reachableFail?.property, 'impossible state')

  const canReachFail = report.violations.find((v) => v.kind === 'can-reach')
  assert.equal(canReachFail?.property, 'trapped can reach approved')
  assert.equal(canReachFail?.trace.at(-1)?.state.status, 'trapped')
})

test('formatStateDiff shows concise diffs across nested objects, arrays, Sets, and Maps', () => {
  assert.equal(formatStateDiff({ a: 1, b: 2 }, { a: 1, b: 2 }), '(no state change)')
  assert.equal(
    formatStateDiff(
      {
        unchanged: { big: 'blob' },
        nested: { rev: 1, executor: 'r1' },
        list: [{ phase: 'queued' }],
        tags: new Set(['a']),
        counts: new Map([['x', 1]]),
      },
      {
        unchanged: { big: 'blob' },
        nested: { rev: 2, reason: 'cancelled' },
        list: [{ phase: 'running' }, { phase: 'queued' }],
        tags: new Set(['a', 'b']),
        counts: new Map([['x', 2]]),
      },
    ),
    'nested.rev: 1 -> 2, -nested.executor, nested.reason: "cancelled", list[0].phase: "queued" -> "running", list[+1]: { phase: "queued" }, tags: +"b", counts["x"]: 1 -> 2',
  )
})

test('handles array states unambiguously, multiple init states, bigint, Map, and Set', () => {
  const arrReport = checkModel<readonly number[]>({
    init: () => [1],
    actions: {
      push: (s) => (s.length < 3 ? [...s, s.length + 1] : undefined),
    },
    invariants: {
      'starts with 1': (s) => s[0] === 1,
    },
  })
  assert.equal(arrReport.ok, true)
  assert.equal(arrReport.states, 3)

  interface RichState {
    id: bigint
    tags: Set<string>
    counts: Map<string, bigint>
    meta: Record<string, number>
  }

  const richOrdered = checkModel<RichState>({
    init: () =>
      branch([
        step('from-a', {
          id: 1n,
          tags: new Set(['x', 'y']),
          counts: new Map([
            ['a', 1n],
            ['b', 2n],
          ]),
          meta: { p: 1, q: 2 },
        }),
        step('from-b', {
          id: 1n,
          tags: new Set(['y', 'x']),
          counts: new Map([
            ['b', 2n],
            ['a', 1n],
          ]),
          meta: { q: 2, p: 1 },
        }),
      ]),
    actions: {},
    invariants: {
      'first tag is x': (s) => [...s.tags][0] === 'x',
    },
  })

  assert.equal(richOrdered.ok, false)
  assert.equal(richOrdered.states, 2)
  assert.equal(richOrdered.violations[0]?.kind, 'invariant')

  const richUnorderedView = checkModel<RichState>({
    init: () =>
      branch([
        step('from-a', {
          id: 1n,
          tags: new Set(['x', 'y']),
          counts: new Map([
            ['a', 1n],
            ['b', 2n],
          ]),
          meta: { p: 1, q: 2 },
        }),
        step('from-b', {
          id: 1n,
          tags: new Set(['y', 'x']),
          counts: new Map([
            ['b', 2n],
            ['a', 1n],
          ]),
          meta: { q: 2, p: 1 },
        }),
      ]),
    actions: {},
    view: (s) => ({
      id: s.id,
      tags: [...s.tags].sort(),
      counts: [...s.counts.entries()].sort(([a], [b]) => a.localeCompare(b)),
      meta: s.meta,
    }),
  })

  assert.equal(richUnorderedView.ok, true)
  assert.equal(richUnorderedView.states, 1)
})

test('detects accidental in-place mutation, action errors, and invalid fair names', () => {
  const mutated = checkModel({
    init: () => ({ count: 0 }),
    actions: {
      badBump: (s) => {
        s.count += 1
        return s
      },
    },
  })
  assert.equal(mutated.ok, false)
  assert.equal(mutated.violations[0]?.kind, 'state-mutated')

  const threw = checkModel({
    init: () => ({ count: 0 }),
    actions: {
      boom: () => {
        throw new Error('kaboom')
      },
    },
  })
  assert.equal(threw.ok, false)
  assert.equal(threw.violations[0]?.kind, 'action-error')
  assert.match(threw.violations[0]!.message, /kaboom/)

  const badFair = checkModel({
    init: () => ({ count: 0 }),
    actions: { inc: (s) => ({ count: s.count + 1 }) },
    fair: ['nonexistent'],
  })
  assert.equal(badFair.ok, false)
  assert.equal(badFair.violations[0]?.kind, 'config-error')
})

test('bounded exploration reports honestly, skips liveness, and fails under strict mode', () => {
  const unboundedCounter = {
    init: () => ({ n: 0 }),
    actions: {
      inc: (s: { n: number }) => ({ n: s.n + 1 }),
    },
    invariants: {
      'non-negative': (s: { n: number }) => s.n >= 0,
    },
    eventually: {
      'reaches 1000': (s: { n: number }) => s.n === 1000,
    },
    maxStates: 25,
  }

  const report = checkModel(unboundedCounter)
  assert.equal(report.ok, true)
  assert.equal(report.status, 'bounded')
  assert.equal(report.stopReason, 'maxStates')
  assert.equal(report.states, 25)
  assert.ok(report.skipped.some((s) => s.section === 'eventually' && s.property === 'reaches 1000'))
  assert.ok(report.notes.some((n) => n.includes('skipped')))

  assert.throws(
    () => assertModel(unboundedCounter, { strict: true }),
    (err: unknown) =>
      err instanceof ModelViolationError &&
      /strict mode/.test(err.message) &&
      !Object.keys(err).includes('report') &&
      !Object.keys(err).includes('violation') &&
      err.report.status === 'bounded',
  )

  const depthBounded = checkModel({
    init: () => ({ n: 0 }),
    actions: { inc: (s) => ({ n: s.n + 1 }) },
    maxDepth: 4,
  })
  assert.equal(depthBounded.ok, true)
  assert.equal(depthBounded.status, 'bounded')
  assert.equal(depthBounded.stopReason, 'maxDepth')
  assert.equal(depthBounded.maxDepthReached, 4)
})

test('Vitest integration runs model() suites and reports clean diff traces without serialized noise', () => {
  const passRun = runVitest(['run', '--reporter=verbose', 'test/model.spec.ts'])
  assert.equal(passRun.status, 0, `${passRun.stdout}\n${passRun.stderr}`)
  assert.match(passRun.stdout, /order lifecycle/)
  assert.match(passRun.stdout, /transition: storage token is monotonically non-decreasing/)
  assert.match(passRun.stdout, /can reach: a queued job can always finish/)

  const dir = mkdtempSync(join(FIXTURES, '.tmp-model-vitest-'))

  try {
    const specFile = join(dir, 'broken.spec.ts')
    const modelImport = join(ROOT, 'src', 'model.ts')
    writeFileSync(
      specFile,
      `import { model } from ${JSON.stringify(modelImport)}

model('broken counter', {
  init: () => ({ n: 0, keep: 'static' }),
  actions: {
    inc: (s) => (s.n < 3 ? { ...s, n: s.n + 1 } : undefined),
    reset: (s) => (s.n === 2 ? { ...s, n: 0 } : undefined),
  },
  invariants: {
    'never reaches 3': (s) => s.n < 3,
  },
  transitions: {
    'never decreases': (prev, next) => next.n >= prev.n,
  },
  eventually: {
    'always reaches 3': (s) => s.n === 3,
  },
})
`,
    )
    const failRun = runVitest(['run', specFile])
    assert.notEqual(failRun.status, 0)
    const output = `${failRun.stdout}\n${failRun.stderr}`
    assert.match(output, /invariant "never reaches 3" violated/)
    assert.match(output, /transition "never decreases" violated/)
    assert.match(output, /n: 2 -> 0/)
    assert.match(output, /eventually "always reaches 3" violated/)
    assert.match(output, /repeats from step/)
    assert.doesNotMatch(output, /Serialized Error:/)
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('model() coexists with the pudding() Vitest plugin and isolates section property names', () => {
  const dir = mkdtempSync(join(FIXTURES, '.tmp-model-plugin-'))

  try {
    const modelImport = join(ROOT, 'src', 'model.ts')

    writeFileSync(
      join(dir, 'vitest.config.ts'),
      `import { defineConfig } from 'vitest/config'
import { pudding } from '@bytewaveco/pudding/vitest'

export default defineConfig({
  plugins: [pudding()],
})
`,
    )
    writeFileSync(
      join(dir, 'sample.law.ts'),
      `import { domain, expect, law } from '@bytewaveco/pudding'

law('boolean double negation', domain<boolean>(), (b) => {
  expect(!!b).toBe(b)
})
`,
    )
    writeFileSync(
      join(dir, 'sample.model.test.ts'),
      `import { model } from ${JSON.stringify(modelImport)}

model('coexists with laws', {
  init: () => ({ step: 'start' as 'start' | 'done' }),
  actions: {
    finish: (s) => (s.step === 'start' ? { step: 'done' } : undefined),
  },
  invariants: {
    'same name across sections': (s) => s.step === 'start' || s.step === 'done',
  },
  canReach: {
    'same name across sections': {
      from: (s) => s.step === 'start',
      to: (s) => s.step === 'done',
    },
  },
  leadsTo: {
    'same name across sections': {
      from: (s) => s.step === 'start',
      to: (s) => s.step === 'done',
    },
  },
  terminal: (s) => s.step === 'done',
})
`,
    )

    const run = runVitest(['run', '--root', dir, '--reporter=verbose'])
    assert.equal(run.status, 0, `${run.stdout}\n${run.stderr}`)
    assert.match(run.stdout, /boolean double negation/)
    assert.match(run.stdout, /coexists with laws/)
    assert.match(run.stdout, /can reach: same name across sections/)
    assert.match(run.stdout, /leads to: same name across sections/)
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('rejects non-plain objects, nested branches, invalid bounds, and marks errored runs incomplete', () => {
  class Box {
    #n: number
    constructor(n: number) {
      this.#n = n
    }
    get value(): number {
      return this.#n
    }
  }

  const privateFieldReport = checkModel({
    init: () => ({ box: new Box(0) }),
    actions: {
      inc: (s) => (s.box.value < 3 ? { box: new Box(s.box.value + 1) } : undefined),
    },
    invariants: {
      'never 3': (s) => s.box.value < 3,
    },
  })
  assert.equal(privateFieldReport.ok, false)
  assert.equal(privateFieldReport.status, 'incomplete')
  assert.equal(privateFieldReport.stopReason, 'error')
  assert.equal(privateFieldReport.violations[0]?.kind, 'key-error')

  const urlReport = checkModel({
    init: () => ({ url: new URL('https://example.com/a') }),
    actions: {
      nav: () => ({ url: new URL('https://example.com/b') }),
    },
  })
  assert.equal(urlReport.ok, false)
  assert.equal(urlReport.status, 'incomplete')
  assert.equal(urlReport.violations[0]?.kind, 'key-error')

  const nestedBranchReport = checkModel({
    init: () => ({ n: 0 }),
    actions: {
      bad: () => branch([branch([{ n: 1 }]) as unknown as { n: number }]),
    },
  })
  assert.equal(nestedBranchReport.ok, false)
  assert.equal(nestedBranchReport.status, 'incomplete')
  assert.equal(nestedBranchReport.violations[0]?.kind, 'action-error')

  const throwingActionReport = checkModel({
    init: () => ({ n: 0 }),
    actions: {
      boom: () => {
        throw new Error('boom')
      },
    },
    reachable: { 'reaches 1': (s) => s.n === 1 },
  })
  assert.equal(throwingActionReport.ok, false)
  assert.equal(throwingActionReport.status, 'incomplete')
  assert.deepEqual(throwingActionReport.unusedActions, [])
  assert.equal(throwingActionReport.violations.length, 1)
  assert.ok(
    throwingActionReport.skipped.some(
      (s) => s.section === 'reachable' && s.property === 'reaches 1',
    ),
  )

  const sparse = [undefined] as (number | undefined)[]
  const hole: (number | undefined)[] = []
  hole.length = 1
  const sparseReport = checkModel<(number | undefined)[]>({
    init: () => branch([sparse, hole]),
    actions: {},
  })
  assert.equal(sparseReport.ok, true)
  assert.equal(sparseReport.states, 2)

  for (const badMaxStates of [0, -1, 1.5, Number.NaN, Number.POSITIVE_INFINITY]) {
    const r = checkModel({ init: () => ({ n: 0 }), actions: {}, maxStates: badMaxStates })
    assert.equal(r.ok, false)
    assert.equal(r.status, 'incomplete')
    assert.equal(r.violations[0]?.kind, 'config-error')
  }

  for (const badMaxDepth of [-1, 1.5, Number.NaN]) {
    const r = checkModel({ init: () => ({ n: 0 }), actions: {}, maxDepth: badMaxDepth })
    assert.equal(r.ok, false)
    assert.equal(r.status, 'incomplete')
    assert.equal(r.violations[0]?.kind, 'config-error')
  }

  const initBounded = checkModel({
    init: () => branch([{ n: 0 }, { n: 1 }, { n: 2 }]),
    actions: {},
    maxStates: 2,
  })
  assert.equal(initBounded.ok, true)
  assert.equal(initBounded.status, 'bounded')
  assert.equal(initBounded.stopReason, 'maxStates')
  assert.equal(initBounded.states, 2)
})

test('handles invalid Date, circular state with key, function field with view, and throwing terminal', () => {
  const invalidDateReport = checkModel({
    init: () => ({ d: new Date(Number.NaN) }),
    actions: {},
    invariants: { alwaysFalse: () => false },
  })
  assert.equal(invalidDateReport.ok, false)
  assert.match(invalidDateReport.format(), /Date\(Invalid Date\)/)

  interface CyclicState {
    n: number
    self?: CyclicState
  }

  const makeCyclic = (n: number): CyclicState => {
    const state: CyclicState = { n }
    state.self = state
    return state
  }

  const cyclicReport = checkModel<CyclicState>({
    init: () => makeCyclic(0),
    actions: { inc: (s) => (s.n < 2 ? makeCyclic(s.n + 1) : undefined) },
    key: (s) => String(s.n),
    invariants: { lt2: (s) => s.n < 2 },
  })
  assert.equal(cyclicReport.ok, false)
  assert.match(cyclicReport.format(), /\[Circular\]/)

  const viewWithFn = checkModel({
    init: () => ({ n: 0, cb: () => 1 }),
    actions: {
      inc: (s) => (s.n < 2 ? { n: s.n + 1, cb: s.cb } : undefined),
    },
    view: (s) => s.n,
    invariants: { ok: (s) => s.n <= 2 },
  })
  assert.equal(viewWithFn.ok, true)
  assert.equal(viewWithFn.status, 'exhaustive')
  assert.equal(viewWithFn.states, 3)

  const throwingTerminal = checkModel({
    init: () => ({ n: 0 }),
    actions: {},
    terminal: () => {
      throw new Error('terminal exploded')
    },
  })
  assert.equal(throwingTerminal.ok, false)
  assert.equal(throwingTerminal.status, 'incomplete')
  assert.equal(throwingTerminal.violations[0]?.kind, 'terminal-error')

  const keyMutationReport = checkModel({
    init: () => ({ n: 0 }),
    actions: {
      bumpInPlace: (s) => {
        s.n += 1
        return { n: s.n }
      },
    },
    key: (s) => String(s.n),
  })
  assert.equal(keyMutationReport.ok, false)
  assert.equal(keyMutationReport.violations[0]?.kind, 'state-mutated')
})

test('preserves -0 vs 0, rejects built-in subclasses and symbol keys, catches view raw-to-fn mutation, and safely formats null-proto errors and throwing getters', () => {
  const signedZero = checkModel<number>({
    init: () => branch([0, -0]),
    actions: {},
    invariants: { 'positive reciprocal': (x) => 1 / x > 0 },
  })
  assert.equal(signedZero.ok, false)
  assert.equal(signedZero.states, 2)

  class CustomSet<T> extends Set<T> {
    #tag: number
    constructor(items: readonly T[], tag: number) {
      super(items)
      this.#tag = tag
    }
    get tag(): number {
      return this.#tag
    }
  }

  const subclassReport = checkModel({
    init: () => ({ s: new CustomSet(['a'], 1) }),
    actions: { change: () => ({ s: new CustomSet(['a'], 2) }) },
  })
  assert.equal(subclassReport.ok, false)
  assert.equal(subclassReport.status, 'incomplete')
  assert.equal(subclassReport.violations[0]?.kind, 'key-error')

  const sym = Symbol('hidden')
  const symKeyReport = checkModel({
    init: () => ({ [sym]: 1 }),
    actions: {},
  })
  assert.equal(symKeyReport.ok, false)
  assert.equal(symKeyReport.violations[0]?.kind, 'key-error')

  interface MutableViewState {
    n: number
    extra?: () => void
  }

  const rawToFnMutation = checkModel<MutableViewState>({
    init: () => ({ n: 0 }),
    actions: {
      attachFnInPlace: (s) => {
        s.extra = () => undefined
        return { n: 0 }
      },
    },
    view: (s) => ({ n: s.n }),
  })
  assert.equal(rawToFnMutation.ok, false)
  assert.equal(rawToFnMutation.violations[0]?.kind, 'state-mutated')

  const nullProtoThrow = checkModel({
    init: () => ({ n: 0 }),
    actions: {
      weirdThrow: () => {
        throw Object.create(null) as unknown
      },
    },
  })
  assert.equal(nullProtoThrow.ok, false)
  assert.equal(nullProtoThrow.status, 'incomplete')
  assert.equal(nullProtoThrow.violations[0]?.kind, 'action-error')

  const throwingGetterState = {
    n: 0,
    get boom(): number {
      throw new Error('getter exploded')
    },
  }
  const throwingGetterReport = checkModel({
    init: () => throwingGetterState,
    actions: {},
    view: (s) => s.n,
    invariants: { fail: () => false },
  })
  assert.equal(throwingGetterReport.ok, false)
  assert.match(throwingGetterReport.format(), /boom: \[unreadable\]/)

  const earlyInitErr = checkModel({
    init: () => {
      throw new Error('init boom')
    },
    actions: {},
    reachable: { r: () => true },
    eventually: { e: () => true },
  })
  assert.equal(earlyInitErr.ok, false)
  assert.equal(earlyInitErr.status, 'incomplete')
  assert.equal(earlyInitErr.skipped.length, 2)

  const holeArr: (number | undefined)[] = []
  holeArr.length = 1
  const diff = formatStateDiff({ a: 1, arr: [undefined] }, { a: 2, arr: holeArr })
  assert.match(diff, /arr\[0\]: undefined -> <empty>/)

  const symValReport = checkModel({
    init: () => branch([[Symbol('x),sym:Symbol(y')], [Symbol('x'), Symbol('y')]]),
    actions: {},
  })
  assert.equal(symValReport.ok, false)
  assert.equal(symValReport.status, 'incomplete')
  assert.equal(symValReport.violations[0]?.kind, 'key-error')

  const mutateAndReturnUndefined = checkModel({
    init: () => ({ n: 0 }),
    actions: {
      bad: (s) => {
        s.n = 1
      },
      readonly: (s) => ({ n: s.n }),
    },
  })
  assert.equal(mutateAndReturnUndefined.ok, false)
  assert.equal(mutateAndReturnUndefined.violations.length, 1)
  assert.equal(mutateAndReturnUndefined.violations[0]?.kind, 'state-mutated')
  assert.equal(mutateAndReturnUndefined.violations[0]?.property, 'bad')

  const mutateThenThrow = checkModel({
    init: () => ({ n: 0 }),
    actions: {
      bad: (s) => {
        s.n = 1
        throw new Error('after mutate')
      },
      readonly: (s) => ({ n: s.n }),
    },
  })
  assert.equal(mutateThenThrow.ok, false)
  assert.deepEqual(
    mutateThenThrow.violations.map((v) => [v.kind, v.property]),
    [
      ['action-error', 'bad'],
      ['state-mutated', 'bad'],
    ],
  )

  const zeroDepth = checkModel({
    init: () => ({ n: 0 }),
    actions: { inc: (s) => ({ n: s.n + 1 }) },
    transitions: { neverRuns: () => false },
    deadlockFree: true,
    maxDepth: 0,
  })
  assert.equal(zeroDepth.ok, true)
  assert.equal(zeroDepth.status, 'bounded')
  assert.ok(zeroDepth.skipped.some((s) => s.section === 'transition' && s.property === 'neverRuns'))
  assert.ok(zeroDepth.skipped.some((s) => s.section === 'deadlock'))
})

test('stuttering self-loops and combined fair + strongFair follow TLA+ semantics', () => {
  const stutter = checkModel({
    init: () => ({ done: false }),
    actions: {
      noop: (s) => (!s.done ? { ...s } : undefined),
      finish: (s) => (!s.done ? { done: true } : undefined),
    },
    eventually: { finishes: (s) => s.done },
  })
  assert.equal(stutter.ok, false)
  assert.equal(stutter.violations[0]?.cycle?.length, 1)

  const stutterWithFair = checkModel({
    init: () => ({ done: false }),
    actions: {
      noop: (s) => (!s.done ? { ...s } : undefined),
      finish: (s) => (!s.done ? { done: true } : undefined),
    },
    fair: ['finish'],
    eventually: { finishes: (s) => s.done },
  })
  assert.equal(stutterWithFair.ok, true)

  const combined = checkModel<{ phase: 'a' | 'b' | 'c' | 'done' }>({
    init: () => ({ phase: 'a' }),
    actions: {
      tick: (s) =>
        s.phase === 'a' ? { phase: 'b' } : s.phase === 'b' ? { phase: 'a' } : undefined,
      toC: (s) => (s.phase === 'a' ? { phase: 'c' } : undefined),
      finish: (s) => (s.phase === 'c' ? { phase: 'done' } : undefined),
    },
    fair: ['finish'],
    strongFair: ['toC'],
    eventually: { 'reaches done': (s) => s.phase === 'done' },
  })
  assert.equal(combined.ok, true)
})

test('Vitest strict mode fails filtered unchecked reachable and non-strict skips bounded liveness', () => {
  const dir = mkdtempSync(join(FIXTURES, '.tmp-model-strict-'))

  try {
    const specFile = join(dir, 'bounded.spec.ts')
    const modelImport = join(ROOT, 'src', 'model.ts')
    writeFileSync(
      specFile,
      `import { model } from ${JSON.stringify(modelImport)}

model(
  'strict bounded',
  {
    init: () => ({ n: 0 }),
    actions: { inc: (s) => ({ n: s.n + 1 }) },
    reachable: {
      'reaches 5': (s) => s.n === 5,
      'reaches 1000': (s) => s.n === 1000,
    },
    eventually: { 'hits 1000': (s) => s.n === 1000 },
    maxStates: 10,
  },
  { strict: true },
)

model('lax bounded', {
  init: () => ({ n: 0 }),
  actions: { inc: (s) => ({ n: s.n + 1 }) },
  reachable: {
    'reaches 5': (s) => s.n === 5,
    'reaches 1000': (s) => s.n === 1000,
  },
  eventually: { 'hits 1000': (s) => s.n === 1000 },
  maxStates: 10,
})

model.skip('skipped model', {
  init: () => ({ n: 0 }),
  actions: {},
  invariants: { impossible: () => false },
})
`,
    )

    const filteredStrict = runVitest(['run', specFile, '-t', 'strict bounded.*reaches 1000$'])
    assert.notEqual(filteredStrict.status, 0, `${filteredStrict.stdout}\n${filteredStrict.stderr}`)
    assert.match(filteredStrict.stdout + filteredStrict.stderr, /strict mode/)

    const filteredWitnessedStrict = runVitest(['run', specFile, '-t', 'strict bounded.*reaches 5$'])
    assert.notEqual(
      filteredWitnessedStrict.status,
      0,
      `${filteredWitnessedStrict.stdout}\n${filteredWitnessedStrict.stderr}`,
    )
    assert.match(filteredWitnessedStrict.stdout + filteredWitnessedStrict.stderr, /strict mode/)

    const laxRun = runVitest(['run', specFile, '-t', 'lax bounded', '--reporter=verbose'])
    assert.equal(laxRun.status, 0, `${laxRun.stdout}\n${laxRun.stderr}`)
    assert.match(laxRun.stdout, /reachable: reaches 5/)
    assert.match(
      laxRun.stdout,
      /reachable: reaches 1000.*\[skipped: state space was bounded \(maxStates\)\]/,
    )
    assert.match(
      laxRun.stdout,
      /eventually: hits 1000.*\[skipped: state space was bounded \(maxStates\)\]/,
    )
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})

test('differential fuzz: weak + strong fairness liveness matches brute force across random graphs', () => {
  let seed = 0x5eed1234

  const nextRand = () => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0
    return seed / 0x100000000
  }

  const randInt = (n: number) => Math.floor(nextRand() * n)

  const actionNames = ['a', 'b', 'c'] as const

  const bruteForceViolated = (
    numStates: number,
    edges: readonly { from: number; to: number; action: string }[],
    initMask: number,
    fromMask: number,
    toMask: number,
    wf: readonly string[],
    sf: readonly string[],
    isEventually: boolean,
  ): boolean => {
    const out: { from: number; to: number; action: string }[][] = Array.from(
      { length: numStates },
      () => [],
    )
    for (const e of edges) out[e.from]!.push(e)

    const reachable = new Set<number>()
    const q: number[] = []

    for (let s = 0; s < numStates; s++) {
      if ((initMask & (1 << s)) !== 0) {
        reachable.add(s)
        q.push(s)
      }
    }

    for (let i = 0; i < q.length; i++) {
      for (const e of out[q[i]!]!) {
        if (!reachable.has(e.to)) {
          reachable.add(e.to)
          q.push(e.to)
        }
      }
    }

    const triggers: number[] = []
    let sawFrom = false

    for (const s of reachable) {
      if ((fromMask & (1 << s)) !== 0) sawFrom = true
      const isStart = isEventually ? (initMask & (1 << s)) !== 0 : (fromMask & (1 << s)) !== 0
      if (isStart && (toMask & (1 << s)) === 0) triggers.push(s)
    }

    if (!isEventually && !sawFrom) return true

    const avoidReachable = new Set<number>(triggers)
    const aq = [...triggers]

    for (let i = 0; i < aq.length; i++) {
      const u = aq[i]!
      if (out[u]!.length === 0) return true

      for (const e of out[u]!) {
        if ((toMask & (1 << e.to)) === 0 && !avoidReachable.has(e.to)) {
          avoidReachable.add(e.to)
          aq.push(e.to)
        }
      }
    }

    const avoidList = [...avoidReachable]
    const n = avoidList.length

    for (let mask = 1; mask < 1 << n; mask++) {
      const subset: number[] = []
      const inSubset = new Set<number>()

      for (let i = 0; i < n; i++) {
        if ((mask & (1 << i)) !== 0) {
          subset.push(avoidList[i]!)
          inSubset.add(avoidList[i]!)
        }
      }

      let hasEdge = false
      let stronglyConnected = true

      for (const u of subset) {
        const visited = new Set<number>()
        const bfs = [u]

        for (let i = 0; i < bfs.length; i++) {
          for (const e of out[bfs[i]!]!) {
            if (!inSubset.has(e.to)) continue
            hasEdge = true

            if (!visited.has(e.to)) {
              visited.add(e.to)
              bfs.push(e.to)
            }
          }
        }

        if (subset.some((v) => !visited.has(v))) {
          stronglyConnected = false
          break
        }
      }

      if (!hasEdge || !stronglyConnected) continue

      const enabledAt = (u: number, action: string) =>
        out[u]!.some((e) => e.action === action && e.to !== u)

      const takenIn = (action: string) =>
        subset.some((u) =>
          out[u]!.some((e) => inSubset.has(e.to) && e.action === action && e.to !== u),
        )

      const wfHolds = wf.every((a) => subset.some((u) => !enabledAt(u, a)) || takenIn(a))
      const sfHolds = sf.every((a) => subset.every((u) => !enabledAt(u, a)) || takenIn(a))
      if (wfHolds && sfHolds) return true
    }

    return false
  }

  for (let trial = 0; trial < 600; trial++) {
    const numStates = 2 + randInt(4)
    const edges: { from: number; to: number; action: string }[] = []

    for (let u = 0; u < numStates; u++) {
      for (const action of actionNames) {
        for (let v = 0; v < numStates; v++) {
          if (nextRand() < 0.28) edges.push({ from: u, to: v, action })
        }
      }
    }

    const initMask = 1 + randInt((1 << numStates) - 1)
    const fromMask = randInt(1 << numStates)
    const toMask = randInt(1 << numStates)
    const wf = actionNames.filter(() => nextRand() < 0.4)
    const sf = actionNames.filter(() => nextRand() < 0.4)
    const isEventually = nextRand() < 0.5

    const actions: Record<string, (s: number) => ReturnType<typeof branch<number>>> = {}

    for (const action of actionNames) {
      actions[action] = (s: number) =>
        branch(edges.filter((e) => e.from === s && e.action === action).map((e) => e.to))
    }

    const inits: number[] = []

    for (let s = 0; s < numStates; s++) {
      if ((initMask & (1 << s)) !== 0) inits.push(s)
    }

    const report = checkModel<number>({
      init: () => branch(inits),
      actions,
      fair: wf,
      strongFair: sf,
      ...(isEventually
        ? { eventually: { prop: (s) => (toMask & (1 << s)) !== 0 } }
        : {
            leadsTo: {
              prop: {
                from: (s) => (fromMask & (1 << s)) !== 0,
                to: (s) => (toMask & (1 << s)) !== 0,
              },
            },
          }),
    })

    const expectedViolated = bruteForceViolated(
      numStates,
      edges,
      initMask,
      fromMask,
      toMask,
      wf,
      sf,
      isEventually,
    )

    assert.equal(!report.ok, expectedViolated, `mismatch on trial ${trial}`)

    if (!report.ok) {
      const violation = report.violations[0]!

      if (violation.cycle && violation.cycleStartIndex !== undefined) {
        const entryState = violation.trace[violation.cycleStartIndex]!.state
        assert.equal(
          violation.cycle.at(-1)!.state,
          entryState,
          `cycle did not close on trial ${trial}`,
        )

        const cycleStates = [entryState, ...violation.cycle.map((stepItem) => stepItem.state)]

        for (const st of cycleStates) {
          assert.equal((toMask & (1 << st)) === 0, true, `cycle hit target on trial ${trial}`)
        }
      }
    }
  }
})
