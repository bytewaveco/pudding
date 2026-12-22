import assert from 'node:assert/strict'
import test from 'node:test'

import {
  assertImplementation,
  branch,
  checkImplementation,
  formatReplayFailure,
  ImplementationViolationError,
  step,
  type ModelSpec,
} from '../dist/model.js'
import { cancel, type JobState } from '../examples/jobs.ts'
import { canMove, isTerminal, ship, type Order } from '../examples/orders.ts'

const orderModel: ModelSpec<Order> = {
  init: () => ({ status: 'draft', paid: false }),
  actions: {
    pay: (s) => (s.status === 'draft' && !s.paid ? { ...s, paid: true } : undefined),
    place: (s) => (s.status === 'draft' ? { ...s, status: 'placed' } : undefined),
    ship: (s) => (s.status === 'placed' && s.paid ? ship(s) : undefined),
    cancel: (s) => (canMove(s.status, 'cancelled') ? { ...s, status: 'cancelled' } : undefined),
  },
  invariants: {
    'shipped orders are always paid': (s) => s.status !== 'shipped' || s.paid,
  },
  terminal: (s) => isTerminal(s.status),
}

class AsyncOrderService {
  #status: Order['status']
  #paid: boolean
  #disposed = false
  readonly #buggyShip: boolean

  constructor(initial: Order, buggyShip = false) {
    this.#status = initial.status
    this.#paid = initial.paid
    this.#buggyShip = buggyShip
  }

  async pay(): Promise<void> {
    await Promise.resolve()
    this.#paid = true
  }

  async place(): Promise<void> {
    await Promise.resolve()
    this.#status = 'placed'
  }

  async ship(): Promise<void> {
    await Promise.resolve()
    this.#status = this.#buggyShip ? 'placed' : 'shipped'
  }

  async cancel(): Promise<void> {
    await Promise.resolve()
    this.#status = 'cancelled'
  }

  async snapshot(): Promise<Order> {
    await Promise.resolve()
    return { status: this.#status, paid: this.#paid }
  }

  async close(): Promise<void> {
    await Promise.resolve()
    this.#disposed = true
  }

  get disposed(): boolean {
    return this.#disposed
  }
}

test('verifies async implementation against order model with full concrete coverage and fresh instances', async () => {
  const created: AsyncOrderService[] = []
  let active = 0
  let maxConcurrent = 0

  const report = await assertImplementation(
    orderModel,
    {
      create: async (initial) => {
        active++
        if (active > maxConcurrent) maxConcurrent = active
        const svc = new AsyncOrderService(initial)
        created.push(svc)
        return svc
      },
      execute: async (svc, { action }) => {
        if (action === 'pay') await svc.pay()
        else if (action === 'place') await svc.place()
        else if (action === 'ship') await svc.ship()
        else if (action === 'cancel') await svc.cancel()
      },
      observe: (svc) => svc.snapshot(),
      dispose: async (svc) => {
        active--
        await svc.close()
      },
    },
    { strict: true },
  )

  assert.equal(report.ok, true)
  assert.equal(report.model.status, 'exhaustive')
  assert.equal(report.replay.status, 'complete')
  assert.equal(report.coverage.states, report.model.states)
  assert.equal(report.coverage.transitions, report.model.transitions)
  assert.equal(report.coverage.initStates, 1)
  assert.deepEqual(report.coverage.uncoveredActions, [])
  assert.equal(created.length, report.coverage.histories)
  assert.equal(active, 0)
  assert.equal(maxConcurrent, 1)
  assert.ok(created.every((svc) => svc.disposed))
  assert.match(report.format(), /Implementation passed:/)
  assert.match(report.format(), /model: exhaustive, replay: complete/)
})

test('detects state mismatch on buggy implementation and formats actionable diff history', async () => {
  const report = await checkImplementation(orderModel, {
    create: (initial) => new AsyncOrderService(initial, true),
    execute: async (svc, { action }) => {
      if (action === 'pay') await svc.pay()
      else if (action === 'place') await svc.place()
      else if (action === 'ship') await svc.ship()
      else if (action === 'cancel') await svc.cancel()
    },
    observe: (svc) => svc.snapshot(),
  })

  assert.equal(report.ok, false)
  assert.equal(report.model.status, 'exhaustive')
  assert.equal(report.replay.status, 'stopped')
  assert.equal(report.replay.stopReason, 'failure')
  assert.equal(report.failures.length, 1)

  const failure = report.failures[0]!
  assert.equal(failure.kind, 'state-mismatch')
  assert.equal(failure.action, 'ship')
  assert.equal(failure.label, 'ship')
  assert.equal(failure.stepIndex, 3)
  assert.deepEqual(failure.expected, { status: 'shipped', paid: true })
  assert.deepEqual(failure.observed, { status: 'placed', paid: true })
  assert.match(failure.diff ?? '', /status: "shipped" -> "placed"/)
  assert.deepEqual(
    failure.history.map((h) => h.action),
    [undefined, 'pay', 'place', 'ship'],
  )

  const formatted = report.format()
  assert.match(formatted, /state-mismatch at step 3 \(ship\)/)
  assert.match(formatted, /Expected:/)
  assert.match(formatted, /Observed:/)
  assert.match(formatted, /Diff:/)
  assert.equal(formatReplayFailure(failure), formatted)

  await assert.rejects(
    () =>
      assertImplementation(orderModel, {
        create: (initial) => new AsyncOrderService(initial, true),
        execute: async (svc, { action }) => {
          if (action === 'pay') await svc.pay()
          else if (action === 'place') await svc.place()
          else if (action === 'ship') await svc.ship()
          else if (action === 'cancel') await svc.cancel()
        },
        observe: (svc) => svc.snapshot(),
      }),
    (err: unknown) =>
      err instanceof ImplementationViolationError &&
      err.name === 'ImplementationViolation' &&
      !Object.keys(err).includes('report') &&
      !Object.keys(err).includes('failure') &&
      err.failure?.kind === 'state-mismatch',
  )
})

test('supports labeled branches, unlabeled branchIndex, multi-init, and project/equals adapters', async () => {
  type Event = 'auth' | 'capture' | 'refund'

  interface PayModel {
    stage: 'pending' | 'authorized' | 'captured' | 'refunded'
    balance: number
    queue: readonly Event[]
    ghostSeen: readonly Event[]
  }

  const paySpec: ModelSpec<PayModel> = {
    init: () =>
      branch<PayModel>([
        step('fresh', { stage: 'pending', balance: 0, queue: ['auth'], ghostSeen: [] }),
        step('preauth', {
          stage: 'authorized',
          balance: 0,
          queue: ['capture'],
          ghostSeen: ['auth'],
        }),
      ]),
    actions: {
      deliver: (s) =>
        branch(
          s.queue.map((ev, idx) => {
            const rest = s.queue.filter((_, i) => i !== idx)

            if (ev === 'auth' && s.stage === 'pending') {
              return step(ev, {
                stage: 'authorized',
                balance: 0,
                queue: [...rest, 'capture'],
                ghostSeen: [...s.ghostSeen, ev],
              })
            }

            if (ev === 'capture' && s.stage === 'authorized') {
              return step(ev, {
                stage: 'captured',
                balance: 100,
                queue: [...rest, 'refund'],
                ghostSeen: [...s.ghostSeen, ev],
              })
            }

            if (ev === 'refund' && s.stage === 'captured') {
              return step(ev, {
                stage: 'refunded',
                balance: 0,
                queue: rest,
                ghostSeen: [...s.ghostSeen, ev],
              })
            }

            return step(ev, { ...s, queue: rest })
          }),
        ),
    },
  }

  const seenInitLabels = new Set<string | undefined>()
  const seenStepLabels = new Set<string | undefined>()

  const projectedReport = await assertImplementation(
    paySpec,
    {
      create: (initial, ctx) => {
        seenInitLabels.add(ctx.initLabel)
        return { stage: initial.stage, balance: initial.balance }
      },
      execute: (impl, { action, stepLabel }) => {
        seenStepLabels.add(stepLabel)
        if (action !== 'deliver') return

        if (stepLabel === 'auth' && impl.stage === 'pending') impl.stage = 'authorized'
        else if (stepLabel === 'capture' && impl.stage === 'authorized') {
          impl.stage = 'captured'
          impl.balance = 100
        } else if (stepLabel === 'refund' && impl.stage === 'captured') {
          impl.stage = 'refunded'
          impl.balance = 0
        }
      },
      project: (s) => ({ stage: s.stage, balance: s.balance }),
      observe: (impl) => ({ stage: impl.stage, balance: impl.balance }),
    },
    { strict: true },
  )

  assert.equal(projectedReport.ok, true)
  assert.equal(projectedReport.coverage.initStates, 2)
  assert.equal(projectedReport.coverage.totalModelInitStates, 2)
  assert.deepEqual(seenInitLabels, new Set(['fresh', 'preauth']))
  assert.deepEqual(seenStepLabels, new Set(['auth', 'capture', 'refund']))

  const unlabeledSpec: ModelSpec<{ v: number }> = {
    init: () => ({ v: 0 }),
    actions: {
      choose: (s) => (s.v === 0 ? branch([{ v: 10 }, { v: 20 }]) : undefined),
    },
  }

  const unlabeledReport = await assertImplementation(
    unlabeledSpec,
    {
      create: (s) => ({ v: s.v }),
      execute: (impl, { branchIndex }) => {
        impl.v = branchIndex === 0 ? 10 : 20
      },
      observe: (impl) => ({ v: impl.v }),
    },
    { strict: true },
  )
  assert.equal(unlabeledReport.ok, true)
  assert.equal(unlabeledReport.coverage.states, 3)
  assert.equal(unlabeledReport.coverage.transitions, 2)

  const floatSpec: ModelSpec<{ x: number }> = {
    init: () => ({ x: 0 }),
    actions: { step: (s) => (s.x < 2 ? { x: s.x + 1 } : undefined) },
  }

  const tolReport = await checkImplementation(floatSpec, {
    create: () => ({ x: 0.001 }),
    execute: (impl) => {
      impl.x += 1
    },
    observe: (impl) => ({ x: impl.x }),
    equals: (expected, observed) => Math.abs(expected.x - observed.x) < 0.01,
  })
  assert.equal(tolReport.ok, true)
})

test('prefix subsumption replays a long chain in a single history and handles zero-action models', async () => {
  const chainSpec: ModelSpec<{ n: number }> = {
    init: () => ({ n: 0 }),
    actions: { inc: (s) => (s.n < 25 ? { n: s.n + 1 } : undefined) },
  }

  let creates = 0
  const chainReport = await assertImplementation(
    chainSpec,
    {
      create: (s) => {
        creates++
        return { n: s.n }
      },
      execute: (impl) => {
        impl.n++
      },
      observe: (impl) => ({ n: impl.n }),
    },
    { strict: true },
  )

  assert.equal(creates, 1)
  assert.equal(chainReport.coverage.histories, 1)
  assert.equal(chainReport.coverage.steps, 25)
  assert.equal(chainReport.coverage.states, 26)
  assert.equal(chainReport.coverage.transitions, 25)

  const zeroActionSpec: ModelSpec<{ ready: boolean }> = {
    init: () => ({ ready: true }),
    actions: {},
  }
  const zeroReport = await assertImplementation(
    zeroActionSpec,
    {
      create: () => ({ ready: true }),
      execute: () => undefined,
      observe: (impl) => ({ ready: impl.ready }),
    },
    { strict: true },
  )
  assert.equal(zeroReport.ok, true)
  assert.equal(zeroReport.coverage.histories, 1)
  assert.equal(zeroReport.coverage.steps, 0)
  assert.equal(zeroReport.coverage.states, 1)
  assert.equal(zeroReport.coverage.transitions, 0)
})

test('shrinking minimizes deep extra-walk failures to shortest legal history with the exact same failure', async () => {
  type Phase = 'idle' | 'busy'
  const cycleSpec: ModelSpec<{ phase: Phase }> = {
    init: () => ({ phase: 'idle' }),
    actions: {
      noop: (s) => (s.phase === 'idle' ? { phase: 'idle' } : undefined),
      start: (s) => (s.phase === 'idle' ? { phase: 'busy' } : undefined),
      finish: (s) => (s.phase === 'busy' ? { phase: 'idle' } : undefined),
    },
  }

  const shortestOnly = await checkImplementation(cycleSpec, {
    create: () => ({ phase: 'idle' as Phase, starts: 0 }),
    execute: (impl, { action }) => {
      if (action === 'start') {
        impl.starts++
        impl.phase = impl.starts >= 2 ? 'idle' : 'busy'
      } else if (action === 'finish') {
        impl.phase = 'idle'
      }
    },
    observe: (impl) => ({ phase: impl.phase }),
  })
  assert.equal(shortestOnly.ok, true)
  assert.equal(shortestOnly.coverage.states, 2)
  assert.equal(shortestOnly.coverage.transitions, 3)

  const withWalks1 = await checkImplementation(
    cycleSpec,
    {
      create: () => ({ phase: 'idle' as Phase, starts: 0 }),
      execute: (impl, { action }) => {
        if (action === 'start') {
          impl.starts++
          impl.phase = impl.starts >= 2 ? 'idle' : 'busy'
        } else if (action === 'finish') {
          impl.phase = 'idle'
        }
      },
      observe: (impl) => ({ phase: impl.phase }),
    },
    { extraHistories: 25, maxHistoryLength: 14, seed: 7 },
  )

  const withWalks2 = await checkImplementation(
    cycleSpec,
    {
      create: () => ({ phase: 'idle' as Phase, starts: 0 }),
      execute: (impl, { action }) => {
        if (action === 'start') {
          impl.starts++
          impl.phase = impl.starts >= 2 ? 'idle' : 'busy'
        } else if (action === 'finish') {
          impl.phase = 'idle'
        }
      },
      observe: (impl) => ({ phase: impl.phase }),
    },
    { extraHistories: 25, maxHistoryLength: 14, seed: 7 },
  )

  assert.equal(withWalks1.ok, false)
  const f1 = withWalks1.failures[0]!
  const f2 = withWalks2.failures[0]!
  assert.deepEqual(
    f1.history.map((h) => h.action),
    [undefined, 'start', 'finish', 'start'],
  )
  assert.deepEqual(
    f2.history.map((h) => h.action),
    [undefined, 'start', 'finish', 'start'],
  )
  assert.equal(f1.shrink.shrunkLength, 3)
  assert.equal(f1.shrink.attempts, f2.shrink.attempts)
  assert.equal(withWalks1.coverage.histories, withWalks2.coverage.histories)
  assert.equal(withWalks1.coverage.steps, withWalks2.coverage.steps)
})

test('shrinking refuses illegal histories and refuses shorter histories with a different failure signature', async () => {
  interface DocState {
    authed: boolean
    tagged: boolean
    writes: number
    flag: boolean
  }

  const docSpec: ModelSpec<DocState> = {
    init: () => ({ authed: false, tagged: false, writes: 0, flag: false }),
    actions: {
      tag: (s) => (!s.tagged ? { ...s, tagged: true } : undefined),
      auth: (s) => (!s.authed ? { ...s, authed: true } : undefined),
      write: (s) => (s.authed && s.writes < 2 ? { ...s, writes: s.writes + 1 } : undefined),
    },
  }

  const reportDiffField = await checkImplementation(
    docSpec,
    {
      create: (s) => ({ ...s }),
      execute: (impl, { action }) => {
        if (action === 'tag') impl.tagged = true
        else if (action === 'auth') impl.authed = true
        else if (action === 'write') {
          if (impl.tagged) {
          } else {
            impl.writes += 1
            impl.flag = true
          }
        }
      },
      observe: (impl) => ({ ...impl }),
    },
    { stopOnFailure: false },
  )

  assert.equal(reportDiffField.ok, false)
  assert.equal(reportDiffField.replay.status, 'incomplete')
  const writesFailure = reportDiffField.failures.find((f) => f.signature.endsWith(':writes'))
  assert.ok(writesFailure, 'expected a failure with writes mismatch signature')
  assert.deepEqual(
    writesFailure.history.map((h) => h.action),
    [undefined, 'tag', 'auth', 'write'],
  )
  assert.equal(writesFailure.shrink.shrunk, false)

  const sameErrorReport = await checkImplementation(
    docSpec,
    {
      create: (s) => ({ ...s }),
      execute: (impl, { action }) => {
        if (action === 'tag') impl.tagged = true
        else if (action === 'auth') impl.authed = true
        else if (action === 'write') {
          if (impl.tagged) throw new Error('write-boom')
          throw new Error('other-boom')
        }
      },
      observe: (impl) => ({ ...impl }),
    },
    { stopOnFailure: false },
  )
  const taggedBoom = sameErrorReport.failures.find((f) => f.message.includes('write-boom'))
  assert.ok(taggedBoom)
  assert.deepEqual(
    taggedBoom.history.map((h) => h.action),
    [undefined, 'tag', 'auth', 'write'],
  )
  assert.equal(taggedBoom.shrink.shrunk, false)
})

test('shrinking collapses unrelated setup steps while respecting shrink: false and maxShrinkAttempts', async () => {
  interface SetupState {
    a: boolean
    b: boolean
    c: boolean
    done: boolean
  }

  const setupSpec: ModelSpec<SetupState> = {
    init: () => ({ a: false, b: false, c: false, done: false }),
    actions: {
      doA: (s) => (!s.a && !s.done ? { ...s, a: true } : undefined),
      doB: (s) => (!s.b && !s.done ? { ...s, b: true } : undefined),
      doC: (s) => (!s.c && !s.done ? { ...s, c: true } : undefined),
      finish: (s) => (s.c && !s.done ? { ...s, done: true } : undefined),
    },
  }

  const adapter = {
    create: (s: SetupState) => ({ ...s }),
    execute: (impl: SetupState, { action }: { action: string }) => {
      if (action === 'doA') impl.a = true
      else if (action === 'doB') impl.b = true
      else if (action === 'doC') impl.c = true
      else if (action === 'finish') {
        if (impl.b && impl.c) return
        impl.done = true
      }
    },
    observe: (impl: SetupState) => ({ ...impl }),
  }

  const shortestReport = await checkImplementation(setupSpec, adapter)
  assert.equal(shortestReport.ok, false)
  assert.equal(shortestReport.failures[0]!.history.length, 4)

  const noShrinkReport = await checkImplementation(setupSpec, adapter, { shrink: false })
  assert.equal(noShrinkReport.failures[0]!.shrink.attempted, false)

  const deepCycleSpec: ModelSpec<{ step: number }> = {
    init: () => ({ step: 0 }),
    actions: {
      next: (s) => ({ step: (s.step + 1) % 3 }),
      stay: (s) => ({ step: s.step }),
    },
  }
  const limitedShrink = await checkImplementation(
    deepCycleSpec,
    {
      create: () => ({ step: 0, count: 0 }),
      execute: (impl, { action }) => {
        impl.count++

        if (action === 'next') {
          if (impl.count >= 6) return
          impl.step = (impl.step + 1) % 3
        }
      },
      observe: (impl) => ({ step: impl.step }),
    },
    { extraHistories: 20, maxHistoryLength: 12, seed: 3, maxShrinkAttempts: 1 },
  )
  assert.equal(limitedShrink.ok, false)
  assert.ok(limitedShrink.failures[0]!.shrink.attempts <= 1)
  assert.equal(limitedShrink.failures[0]!.shrink.hitLimit, true)
})

test('separates honest concrete coverage from model completeness and enforces strict mode accurately', async () => {
  const unboundedModel: ModelSpec<{ n: number }> = {
    init: () => ({ n: 0 }),
    actions: { inc: (s) => ({ n: s.n + 1 }) },
    maxStates: 8,
  }
  const boundedModelAdapter = {
    create: (s: { n: number }) => ({ n: s.n }),
    execute: (impl: { n: number }) => {
      impl.n++
    },
    observe: (impl: { n: number }) => ({ n: impl.n }),
  }

  const r1 = await checkImplementation(unboundedModel, boundedModelAdapter)
  assert.equal(r1.ok, true)
  assert.equal(r1.model.status, 'bounded')
  assert.equal(r1.model.stopReason, 'maxStates')
  assert.equal(r1.replay.status, 'complete')
  assert.equal(r1.coverage.states, 8)
  assert.equal(r1.coverage.totalModelStates, 8)
  assert.ok(r1.notes.some((n) => n.includes('explored subgraph only')))

  await assert.rejects(
    () => assertImplementation(unboundedModel, boundedModelAdapter, { strict: true }),
    (err: unknown) =>
      err instanceof ImplementationViolationError &&
      /model exploration hit maxStates/.test(err.message),
  )

  const r2 = await checkImplementation(
    orderModel,
    {
      create: (s) => new AsyncOrderService(s),
      execute: async (svc, { action }) => {
        if (action === 'pay') await svc.pay()
        else if (action === 'place') await svc.place()
        else if (action === 'ship') await svc.ship()
        else if (action === 'cancel') await svc.cancel()
      },
      observe: (svc) => svc.snapshot(),
    },
    { maxHistories: 2 },
  )
  assert.equal(r2.ok, true)
  assert.equal(r2.model.status, 'exhaustive')
  assert.equal(r2.replay.status, 'bounded')
  assert.equal(r2.replay.stopReason, 'maxHistories')
  assert.equal(r2.coverage.histories, 2)
  assert.ok(r2.coverage.transitions < r2.coverage.totalModelTransitions)

  await assert.rejects(
    () =>
      assertImplementation(
        orderModel,
        {
          create: (s) => new AsyncOrderService(s),
          execute: async (svc, { action }) => {
            if (action === 'pay') await svc.pay()
            else if (action === 'place') await svc.place()
            else if (action === 'ship') await svc.ship()
            else if (action === 'cancel') await svc.cancel()
          },
          observe: (svc) => svc.snapshot(),
        },
        { maxHistories: 2, strict: true },
      ),
    (err: unknown) =>
      err instanceof ImplementationViolationError &&
      /concrete replay was bounded/.test(err.message),
  )

  const chain20: ModelSpec<{ n: number }> = {
    init: () => ({ n: 0 }),
    actions: { inc: (s) => (s.n < 20 ? { n: s.n + 1 } : undefined) },
  }
  const r3 = await checkImplementation(chain20, boundedModelAdapter, { maxSteps: 5 })
  assert.equal(r3.ok, true)
  assert.equal(r3.model.status, 'exhaustive')
  assert.equal(r3.replay.status, 'bounded')
  assert.equal(r3.replay.stopReason, 'maxSteps')
  assert.equal(r3.coverage.steps, 5)
  assert.equal(r3.coverage.states, 6)
  assert.equal(r3.coverage.totalModelStates, 21)
  assert.equal(r3.coverage.transitions, 5)
  assert.equal(r3.coverage.totalModelTransitions, 20)

  const r4 = await checkImplementation(chain20, boundedModelAdapter, { maxHistoryLength: 4 })
  assert.equal(r4.ok, true)
  assert.equal(r4.model.status, 'exhaustive')
  assert.equal(r4.replay.status, 'bounded')
  assert.equal(r4.replay.stopReason, 'maxHistoryLength')
  assert.equal(r4.coverage.maxHistoryLengthReached, 4)
  assert.equal(r4.coverage.states, 5)
  assert.equal(r4.coverage.transitions, 4)

  const constrained: ModelSpec<{ n: number }> = {
    init: () => ({ n: 0 }),
    actions: { inc: (s) => ({ n: s.n + 1 }) },
    constraint: (s) => s.n <= 4,
  }
  const r5 = await checkImplementation(constrained, boundedModelAdapter)
  assert.equal(r5.ok, true)
  assert.equal(r5.model.status, 'bounded')
  assert.equal(r5.model.stopReason, 'constraint')
  assert.equal(r5.replay.status, 'complete')
  assert.equal(r5.coverage.states, 5)
  assert.equal(r5.coverage.transitions, 4)
})

test('preserves view and key semantics during model exploration and replay', async () => {
  interface PoolState {
    workers: readonly ('idle' | 'busy')[]
    audit: readonly string[]
  }

  const poolSpec: ModelSpec<PoolState> = {
    init: () => ({ workers: ['idle', 'idle'], audit: [] }),
    actions: {
      start: (s) =>
        branch(
          [0, 1].flatMap((i) => {
            if (s.workers[i] !== 'idle') return []
            const next = [...s.workers]
            next[i] = 'busy'
            return [step(`w${i}`, { workers: next, audit: [...s.audit, `s${i}`] })]
          }),
        ),
      stop: (s) =>
        branch(
          [0, 1].flatMap((i) => {
            if (s.workers[i] !== 'busy') return []
            const next = [...s.workers]
            next[i] = 'idle'
            return [step(`w${i}`, { workers: next, audit: [...s.audit, `e${i}`] })]
          }),
        ),
    },
    view: (s) => [...s.workers].sort(),
  }

  const viewReport = await assertImplementation(
    poolSpec,
    {
      create: (s) => ({ workers: [...s.workers] as ('idle' | 'busy')[], audit: [...s.audit] }),
      execute: (impl, { action, stepLabel }) => {
        const idx = stepLabel === 'w0' ? 0 : 1
        impl.workers[idx] = action === 'start' ? 'busy' : 'idle'
      },
      observe: (impl) => ({ workers: [...impl.workers].reverse(), audit: [] }),
    },
    { extraHistories: 10, seed: 2, strict: true },
  )
  assert.equal(viewReport.ok, true)
  assert.equal(viewReport.model.collapsed, true)
  assert.equal(viewReport.model.states, 3)
  assert.ok(viewReport.notes.some((n) => n.includes('collapsed by view')))

  class CounterBox {
    readonly n: number
    constructor(n: number) {
      this.n = n
    }
  }

  const keySpec: ModelSpec<CounterBox> = {
    init: () => new CounterBox(0),
    actions: { inc: (s) => (s.n < 3 ? new CounterBox(s.n + 1) : undefined) },
    key: (s) => String(s.n),
  }
  const keyReport = await assertImplementation(
    keySpec,
    {
      create: (s) => ({ n: s.n }),
      execute: (impl) => {
        impl.n++
      },
      observe: (impl) => new CounterBox(impl.n),
    },
    { strict: true },
  )
  assert.equal(keyReport.ok, true)
  assert.equal(keyReport.model.collapsed, true)
  assert.equal(keyReport.coverage.states, 4)
})

test('handles all adapter/model error kinds, dispose cleanup, and hostile values durably', async () => {
  const tinySpec: ModelSpec<{ n: number }> = {
    init: () => ({ n: 0 }),
    actions: { inc: (s) => (s.n < 2 ? { n: s.n + 1 } : undefined) },
  }

  let disposedOnCreateErr = false
  const createErr = await checkImplementation(tinySpec, {
    create: async () => {
      throw new Error('open failed')
    },
    execute: () => undefined,
    observe: () => ({ n: 0 }),
    dispose: () => {
      disposedOnCreateErr = true
    },
  })
  assert.equal(createErr.ok, false)
  assert.equal(createErr.failures[0]?.kind, 'create-error')
  assert.equal(disposedOnCreateErr, false)

  let disposedOnObsErr = false
  const obsErr = await checkImplementation(tinySpec, {
    create: () => ({ n: 0 }),
    execute: () => undefined,
    observe: () => {
      throw Object.create(null) as unknown
    },
    dispose: () => {
      disposedOnObsErr = true
    },
  })
  assert.equal(obsErr.ok, false)
  assert.equal(obsErr.failures[0]?.kind, 'observe-error')
  assert.equal(disposedOnObsErr, true)

  const initMismatch = await checkImplementation(tinySpec, {
    create: () => ({ n: 99 }),
    execute: () => undefined,
    observe: (impl) => ({ n: impl.n }),
  })
  assert.equal(initMismatch.ok, false)
  assert.equal(initMismatch.failures[0]?.kind, 'state-mismatch')
  assert.equal(initMismatch.failures[0]?.stepIndex, 0)

  const execAndDisposeErr = await checkImplementation(
    tinySpec,
    {
      create: () => ({ n: 0 }),
      execute: () => {
        throw new RangeError('boom exec')
      },
      observe: (impl) => ({ n: impl.n }),
      dispose: () => {
        throw new Error('boom dispose')
      },
    },
    { shrink: false },
  )
  assert.equal(execAndDisposeErr.ok, false)
  assert.equal(execAndDisposeErr.failures[0]?.kind, 'execute-error')
  assert.equal(execAndDisposeErr.failures[0]?.disposeError, 'boom dispose')
  assert.match(execAndDisposeErr.format(), /Dispose:\s+boom dispose/)

  let disposeCount = 0
  const disposeOnlyErr = await checkImplementation(
    tinySpec,
    {
      create: () => undefined,
      execute: () => undefined,
      observe: (_impl, ctx) => ({ n: ctx.expected.n }),
      dispose: () => {
        disposeCount++
        throw new Error('cleanup leaked')
      },
    },
    { shrink: false },
  )
  assert.equal(disposeOnlyErr.ok, false)
  assert.equal(disposeOnlyErr.failures[0]?.kind, 'dispose-error')
  assert.equal(disposeCount, 1)

  const projectErr = await checkImplementation(tinySpec, {
    create: () => ({ n: 0 }),
    execute: () => undefined,
    project: () => {
      throw new Error('bad projection')
    },
    observe: () => 0,
  })
  assert.equal(projectErr.ok, false)
  assert.equal(projectErr.failures[0]?.kind, 'project-error')

  const equalsErr = await checkImplementation(tinySpec, {
    create: () => ({ n: 0 }),
    execute: () => undefined,
    observe: () => ({ n: 0 }),
    equals: () => {
      throw new Error('bad equals')
    },
  })
  assert.equal(equalsErr.ok, false)
  assert.equal(equalsErr.failures[0]?.kind, 'equals-error')

  const nonPlainObs = await checkImplementation(tinySpec, {
    create: () => ({ n: 0 }),
    execute: () => undefined,
    observe: () => new URL('https://example.com') as unknown as { n: number },
  })
  assert.equal(nonPlainObs.ok, false)
  assert.equal(nonPlainObs.failures[0]?.kind, 'observe-error')

  const mutatedModel = await checkImplementation(
    {
      init: () => ({ n: 0 }),
      actions: {
        bad: (s) => {
          s.n += 1
          return s
        },
      },
    },
    {
      create: () => ({ n: 0 }),
      execute: () => undefined,
      observe: (impl) => impl,
    },
  )
  assert.equal(mutatedModel.ok, false)
  assert.equal(mutatedModel.model.status, 'incomplete')
  assert.equal(mutatedModel.replay.status, 'incomplete')
  assert.equal(mutatedModel.replay.stopReason, 'model-incomplete')
  assert.equal(mutatedModel.modelErrors[0]?.kind, 'state-mutated')
  assert.equal(mutatedModel.coverage.histories, 0)

  for (const badOpts of [
    { maxHistories: 0 },
    { maxSteps: -1 },
    { maxHistoryLength: -1 },
    { extraHistories: -1 },
    { seed: 1.5 },
    { maxShrinkAttempts: -1 },
  ]) {
    const r = await checkImplementation(
      tinySpec,
      {
        create: () => ({ n: 0 }),
        execute: () => undefined,
        observe: (impl) => impl,
      },
      badOpts,
    )
    assert.equal(r.ok, false)
    assert.equal(r.replay.stopReason, 'config-error')
    assert.equal(r.modelErrors[0]?.kind, 'config-error')
  }
})

test('works with examples/jobs.ts retry model and differential fuzz validates shrunk counterexamples are always model-legal and reproduce', async () => {
  interface JobRun {
    status: JobState
    attempts: number
  }

  const jobSpec: ModelSpec<JobRun> = {
    init: () => ({ status: 'queued', attempts: 0 }),
    actions: {
      start: (s) =>
        s.status === 'queued' ? { status: 'running', attempts: s.attempts + 1 } : undefined,
      succeed: (s) => (s.status === 'running' ? { ...s, status: 'finished' } : undefined),
      retry: (s) =>
        s.status === 'running' && s.attempts < 2 ? { ...s, status: 'queued' } : undefined,
      cancel: (s) =>
        s.status !== 'finished' && s.status !== 'cancelled'
          ? { ...s, status: cancel(s.status) }
          : undefined,
    },
  }

  const jobReport = await assertImplementation(
    jobSpec,
    {
      create: (s) => ({ ...s }),
      execute: (impl, { action }) => {
        if (action === 'start') {
          impl.status = 'running'
          impl.attempts += 1
        } else if (action === 'succeed') {
          impl.status = 'finished'
        } else if (action === 'retry') {
          impl.status = 'queued'
        } else if (action === 'cancel') {
          impl.status = cancel(impl.status)
        }
      },
      observe: (impl) => ({ ...impl }),
    },
    { extraHistories: 15, seed: 11, strict: true },
  )
  assert.equal(jobReport.ok, true)
  assert.equal(jobReport.coverage.states, jobReport.model.states)
  assert.equal(jobReport.coverage.transitions, jobReport.model.transitions)

  let rngState = 0x12345678

  const rand = () => {
    rngState = (Math.imul(rngState, 1664525) + 1013904223) >>> 0
    return rngState / 0x100000000
  }

  const actions = ['a', 'b', 'c'] as const

  for (let trial = 0; trial < 40; trial++) {
    const numStates = 4 + Math.floor(rand() * 4)
    const table: Record<string, number[]> = { a: [], b: [], c: [] }

    for (const act of actions) {
      for (let s = 0; s < numStates; s++) {
        table[act]!.push(rand() < 0.65 ? Math.floor(rand() * numStates) : -1)
      }
    }

    const buggyAction = actions[Math.floor(rand() * actions.length)]!
    const triggerCount = 1 + Math.floor(rand() * 3)

    const spec: ModelSpec<{ s: number }> = {
      init: () => ({ s: 0 }),
      actions: Object.fromEntries(
        actions.map((act) => [
          act,
          (st: { s: number }) => {
            const next = table[act]![st.s]!
            return next >= 0 ? { s: next } : undefined
          },
        ]),
      ),
    }

    const adapter = {
      create: (st: { s: number }) => ({ s: st.s, hits: 0 }),
      execute: (impl: { s: number; hits: number }, { action }: { action: string }) => {
        const next = table[action]![impl.s]!

        if (action === buggyAction) {
          impl.hits++

          if (impl.hits >= triggerCount) {
            impl.s = (next + 1) % numStates
            return
          }
        }

        impl.s = next
      },
      observe: (impl: { s: number }) => ({ s: impl.s }),
    }

    const report = await checkImplementation(spec, adapter, {
      extraHistories: 20,
      maxHistoryLength: 10,
      seed: trial + 1,
    })

    if (!report.ok) {
      const failure = report.failures[0]!
      assert.equal(failure.kind, 'state-mismatch')
      assert.ok(failure.shrink.shrunkLength <= failure.shrink.originalLength)

      let modelCur: number = failure.history[0]!.modelState.s
      assert.equal(modelCur, 0)
      const fresh = adapter.create({ s: 0 })

      for (let i = 1; i < failure.history.length; i++) {
        const act = failure.history[i]!.action!
        const expectedNext: number = table[act]![modelCur]!
        assert.ok(
          expectedNext >= 0,
          `trial ${trial}: shrunk step ${i} (${act}) is illegal from ${modelCur}`,
        )
        modelCur = expectedNext
        assert.equal(failure.history[i]!.modelState.s, modelCur)
        adapter.execute(fresh, { action: act })

        if (i < failure.history.length - 1) {
          assert.equal(fresh.s, modelCur, `trial ${trial}: diverged earlier than reported step`)
        } else {
          assert.notEqual(
            fresh.s,
            modelCur,
            `trial ${trial}: shrunk history did not reproduce mismatch`,
          )
        }
      }
    }
  }
})

test('stays fast and bounded on large state graphs (1,500+ states, 3,000+ transitions)', async () => {
  const gridSpec: ModelSpec<{ x: number; y: number }> = {
    init: () => ({ x: 0, y: 0 }),
    actions: {
      right: (s) => (s.x < 39 ? { x: s.x + 1, y: s.y } : undefined),
      down: (s) => (s.y < 39 ? { x: s.x, y: s.y + 1 } : undefined),
    },
  }

  const started = performance.now()
  const report = await checkImplementation(
    gridSpec,
    {
      create: (s) => ({ x: s.x, y: s.y }),
      execute: (impl, { action }) => {
        if (action === 'right') impl.x++
        else impl.y++
      },
      observe: (impl) => ({ x: impl.x, y: impl.y }),
    },
    { maxHistories: 200, maxSteps: 5_000, maxHistoryLength: 80 },
  )
  const elapsedMs = performance.now() - started

  assert.equal(report.ok, true)
  assert.equal(report.model.status, 'exhaustive')
  assert.equal(report.model.states, 1600)
  assert.equal(report.model.transitions, 3120)
  assert.equal(report.replay.status, 'bounded')
  assert.equal(report.replay.stopReason, 'maxHistories')
  assert.equal(report.coverage.histories, 200)
  assert.ok(
    elapsedMs < 2000,
    `expected bounded large-graph replay under 2s, took ${elapsedMs.toFixed(1)}ms`,
  )
})

test('shrinks across alternative initial states, preserves flaky failures, and handles plain-data edge cases', async () => {
  interface BootState {
    ready: boolean
    step: number
    done: boolean
  }

  const multiInitSpec: ModelSpec<BootState> = {
    init: () =>
      branch<BootState>([
        step('cold', { ready: false, step: 0, done: false }),
        step('warm', { ready: true, step: 2, done: false }),
      ]),
    actions: {
      prep: (s) => (!s.ready && s.step === 0 ? { ready: false, step: 1, done: false } : undefined),
      arm: (s) => (!s.ready && s.step === 1 ? { ready: true, step: 2, done: false } : undefined),
      fire: (s) => (s.ready && !s.done ? { ...s, done: true } : undefined),
    },
  }

  const multiInitReport = await checkImplementation(multiInitSpec, {
    create: (s) => ({ ...s }),
    execute: (impl, { action }) => {
      if (action === 'prep') impl.step = 1
      else if (action === 'arm') {
        impl.ready = true
        impl.step = 2
      } else if (action === 'fire') {
      }
    },
    observe: (impl) => ({ ...impl }),
  })
  assert.equal(multiInitReport.ok, false)
  assert.equal(multiInitReport.failures[0]!.stepIndex, 1)
  assert.equal(multiInitReport.failures[0]!.history[0]!.label, '[init:warm]')

  let flakyRuns = 0
  const flakyReport = await checkImplementation(
    {
      init: () => ({ n: 0 }),
      actions: { inc: (s) => (s.n < 3 ? { n: s.n + 1 } : undefined) },
    },
    {
      create: (s) => {
        flakyRuns++
        return { n: s.n, run: flakyRuns }
      },
      execute: (impl) => {
        impl.n = impl.run === 1 && impl.n === 2 ? 99 : impl.n + 1
      },
      observe: (impl) => ({ n: impl.n }),
    },
  )
  assert.equal(flakyReport.ok, false)
  assert.equal(flakyReport.failures.length, 1)
  assert.equal(flakyReport.failures[0]!.kind, 'state-mismatch')
  assert.equal(flakyReport.failures[0]!.shrink.shrunk, false)

  const signedZeroMismatch = await checkImplementation<number, { v: number }>(
    { init: () => -0, actions: {} },
    {
      create: () => ({ v: 0 }),
      execute: () => undefined,
      observe: (impl) => impl.v,
    },
  )
  assert.equal(signedZeroMismatch.ok, false)
  assert.equal(signedZeroMismatch.failures[0]!.kind, 'state-mismatch')

  interface RichObs {
    n: number
    big: bigint
    d: Date
    tags: Set<string>
    meta: Map<string, number>
  }

  const richPass = await assertImplementation<RichObs, RichObs>(
    {
      init: () => ({
        n: Number.NaN,
        big: 42n,
        d: new Date(Number.NaN),
        tags: new Set(['a', 'b']),
        meta: new Map([
          ['k1', 1],
          ['k2', 2],
        ]),
      }),
      actions: {},
    },
    {
      create: (s) => ({
        n: s.n,
        big: s.big,
        d: new Date(s.d.getTime()),
        tags: new Set(s.tags),
        meta: new Map(s.meta),
      }),
      execute: () => undefined,
      observe: (impl) => impl,
    },
    { strict: true },
  )
  assert.equal(richPass.ok, true)

  const zeroLenBounded = await checkImplementation(
    orderModel,
    {
      create: (s) => new AsyncOrderService(s),
      execute: () => undefined,
      observe: (svc) => svc.snapshot(),
    },
    { maxHistoryLength: 0 },
  )
  assert.equal(zeroLenBounded.ok, true)
  assert.equal(zeroLenBounded.replay.status, 'bounded')
  assert.equal(zeroLenBounded.replay.stopReason, 'maxHistoryLength')
  assert.equal(zeroLenBounded.coverage.states, 1)
  assert.equal(zeroLenBounded.coverage.transitions, 0)

  const extraBounded = await checkImplementation(
    {
      init: () => ({ phase: 'a' as 'a' | 'b' }),
      actions: {
        flip: (s) => ({ phase: s.phase === 'a' ? ('b' as const) : ('a' as const) }),
      },
    },
    {
      create: (s) => ({ phase: s.phase }),
      execute: (impl) => {
        impl.phase = impl.phase === 'a' ? 'b' : 'a'
      },
      observe: (impl) => ({ phase: impl.phase }),
    },
    { extraHistories: 20, maxHistories: 5, seed: 3 },
  )
  assert.equal(extraBounded.ok, true)
  assert.equal(extraBounded.coverage.states, 2)
  assert.equal(extraBounded.coverage.transitions, 2)
  assert.equal(extraBounded.replay.status, 'bounded')
  assert.equal(extraBounded.replay.stopReason, 'maxHistories')
})

test('replay preserves adapter methods and rejects ambiguous comparisons', async () => {
  const spec: ModelSpec<number> = {
    init: () => 0,
    actions: { inc: (n) => (n === 0 ? 1 : undefined) },
  }

  class Adapter {
    #offset = 1
    create(n: number) {
      return { n: n + this.#offset }
    }
    execute(impl: { n: number }) {
      impl.n++
    }
    observe(impl: { n: number }) {
      return impl.n - this.#offset
    }
    equals(expected: number, actual: number) {
      return expected + this.#offset === actual + this.#offset
    }
  }

  await assertImplementation(spec, new Adapter(), { strict: true })
  const bad = new Adapter()
  bad.equals = (async () => false) as unknown as Adapter['equals']
  const report = await checkImplementation(spec, bad)
  assert.equal(report.failures[0]?.kind, 'equals-error')
})

test('collapsed replay distinguishes an explicit undefined successor from a missing successor', async () => {
  const spec: ModelSpec<number | undefined> = {
    init: () => 0,
    key: () => 'one',
    actions: { unset: () => branch([step('unset', undefined)]) },
  }
  await assertImplementation(
    spec,
    {
      create: (value) => ({ value }),
      execute(impl) {
        impl.value = undefined
      },
      observe: (impl) => impl.value,
      project: (state) => state,
    },
    { strict: true },
  )
})

test('errors in concrete walks prevent successful replay after state collapse', async () => {
  for (const mode of ['throw', 'nested', 'constraint', 'mutate', 'unchecked'] as const) {
    type State = { n: number }
    const spec: ModelSpec<State> = {
      init: () => ({ n: 0 }),
      key: () => 'one',
      detectMutation: mode !== 'unchecked',
      actions: {
        tick(state) {
          if (state.n === 1) {
            if (mode === 'throw') throw new Error('bad tick')
            if (mode === 'nested') return branch([branch([]) as unknown as State])
            if (mode === 'mutate' || mode === 'unchecked') state.n++
          }

          return { n: state.n + 1 }
        },
      },
      constraint(state) {
        if (mode === 'constraint' && state.n === 2) throw new Error('bad constraint')
        return true
      },
    }
    const report = await checkImplementation(
      spec,
      {
        create: () => ({ n: 0 }),
        execute(impl) {
          impl.n++
        },
        project: (state) => state.n,
        observe: (impl) => impl.n,
      },
      { extraHistories: 1, maxHistoryLength: 2 },
    )

    if (mode === 'unchecked') {
      assert.equal(report.modelErrors.length, 0)
      assert.equal(report.failures[0]?.kind, 'state-mismatch')
      continue
    }

    assert.equal(report.ok, false, mode)
    assert.equal(report.model.status, 'incomplete')
    assert.equal(report.replay.stopReason, 'model-incomplete')
    assert.equal(report.failures.length, 0)
    assert.equal(
      report.modelErrors[0]?.kind,
      mode === 'mutate'
        ? 'state-mutated'
        : mode === 'constraint'
          ? 'constraint-error'
          : 'action-error',
    )
  }
})
