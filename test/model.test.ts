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

  const richReport = checkModel<RichState>({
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
  })

  assert.equal(richReport.ok, true)
  assert.equal(richReport.states, 1)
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
  assert.ok(report.notes.some((n) => n.includes('liveness')))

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
  const passRun = spawnSync('npx', ['vitest', 'run', '--reporter=verbose', 'test/model.spec.ts'], {
    cwd: ROOT,
    encoding: 'utf8',
  })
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
    const failRun = spawnSync('npx', ['vitest', 'run', specFile], {
      cwd: ROOT,
      encoding: 'utf8',
    })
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

    const run = spawnSync('npx', ['vitest', 'run', '--root', dir, '--reporter=verbose'], {
      cwd: ROOT,
      encoding: 'utf8',
    })
    assert.equal(run.status, 0, `${run.stdout}\n${run.stderr}`)
    assert.match(run.stdout, /boolean double negation/)
    assert.match(run.stdout, /coexists with laws/)
    assert.match(run.stdout, /can reach: same name across sections/)
    assert.match(run.stdout, /leads to: same name across sections/)
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})
