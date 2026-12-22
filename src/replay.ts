import type {
  ActionResult,
  BranchResult,
  CheckImplementationOptions,
  FormatReplayOptions,
  ImplementationAdapter,
  ImplementationReport,
  LabeledStep,
  ModelSpec,
  ModelViolation,
  ReplayCoverage,
  ReplayFailure,
  ReplayFailureKind,
  ReplayInitContext,
  ReplayModelSummary,
  ReplayObserveContext,
  ReplayShrinkInfo,
  ReplayStatusSummary,
  ReplayStepContext,
  ReplayStopReason,
  ReplayTraceStep,
  StopReason,
} from './model.ts'

export interface ExploredNode<State> {
  readonly id: number
  readonly state: State
  readonly key: string
  readonly depth: number
  readonly parent: number
  readonly parentEdgeId: number
  readonly initIndex: number
  readonly initLabel?: string
  readonly parentAction?: string
}

export interface ExploredEdge<State> {
  readonly id: number
  readonly from: number
  readonly to: number
  readonly action: string
  readonly stepLabel?: string
  readonly label: string
  readonly branchIndex: number
  readonly concreteNext?: State
}

export interface ExploredGraphResult<State> {
  readonly nodes: readonly ExploredNode<State>[]
  readonly edges: readonly ExploredEdge<State>[]
  readonly outEdges: readonly (readonly ExploredEdge<State>[])[]
  readonly initNodeIds: readonly number[]
  readonly actionNames: readonly string[]
  readonly collapsed: boolean
  readonly keyOf: (state: State) => string
  readonly expandedStates: number
  readonly maxDepthReached: number
  readonly stopReason?: StopReason
  readonly unusedActions: readonly string[]
  readonly errors: readonly ModelViolation<State>[]
  readonly durationMs: number
}

export interface ReplayInternals {
  isBranch: <State>(value: unknown) => value is BranchResult<State>
  isLabeledStep: <State>(value: unknown) => value is LabeledStep<State>
  isPlainObject: (value: unknown) => value is Record<string, unknown>
  canonicalKey: (value: unknown) => string
  sameValue: (a: unknown, b: unknown) => boolean
  formatValue: (value: unknown) => string
  formatStateDiff: (prev: unknown, next: unknown) => string
  errorMessage: (error: unknown) => string
  exploreStateGraph: <State>(
    spec: ModelSpec<State>,
    maxStatesOverride: number | undefined,
    maxDepthOverride: number | undefined,
  ) => ExploredGraphResult<State>
}

interface HistoryStep<State> {
  readonly action: string
  readonly stepLabel?: string
  readonly label: string
  readonly branchIndex: number
  readonly prev: State
  readonly next: State
  readonly fromNodeId: number
  readonly toNodeId: number
  readonly edgeId: number
  readonly hasDistinctConcreteNext: boolean
}

interface ConcreteHistory<State> {
  readonly initNodeId: number
  readonly initIndex: number
  readonly initLabel?: string
  readonly initTraceLabel?: string
  readonly initState: State
  readonly steps: readonly HistoryStep<State>[]
}

interface RawFailure<Observed> {
  readonly kind: ReplayFailureKind
  readonly message: string
  readonly signature: string
  readonly stepIndex: number
  readonly action?: string
  readonly stepLabel?: string
  readonly label?: string
  readonly expected?: Observed
  readonly observed?: Observed
  readonly diff?: string
  readonly disposeError?: string
  readonly observedByStep: readonly (Observed | undefined)[]
  readonly expectedByStep: readonly (Observed | undefined)[]
  readonly hasObservedByStep: readonly boolean[]
  readonly hasExpectedByStep: readonly boolean[]
}

const DEFAULT_MAX_HISTORIES = 256
const DEFAULT_MAX_STEPS = 5_000
const DEFAULT_MAX_HISTORY_LENGTH = 64
const DEFAULT_EXTRA_HISTORIES = 0
const DEFAULT_SEED = 1
const DEFAULT_MAX_SHRINK_ATTEMPTS = 100

function isPromiseLike<T>(value: T | PromiseLike<T>): value is PromiseLike<T> {
  return (
    (typeof value === 'object' || typeof value === 'function') &&
    value !== null &&
    typeof (value as { then?: unknown }).then === 'function'
  )
}

function errorNameOf(error: unknown): string {
  if (error instanceof Error) {
    try {
      return typeof error.name === 'string' && error.name.length > 0 ? error.name : 'Error'
    } catch {
      return 'Error'
    }
  }

  return typeof error
}

function collectDiffPathsInner(
  prev: unknown,
  next: unknown,
  prefix: string,
  out: Set<string>,
  seenPrev: Set<object>,
  seenNext: Set<object>,
  internals: ReplayInternals,
): void {
  if (internals.sameValue(prev, next)) return

  if (typeof prev === 'object' && prev !== null && typeof next === 'object' && next !== null) {
    if (seenPrev.has(prev) || seenNext.has(next)) {
      out.add(prefix || '$')
      return
    }

    seenPrev.add(prev)
    seenNext.add(next)
  }

  try {
    if (internals.isPlainObject(prev) && internals.isPlainObject(next)) {
      const keys = new Set([...Object.keys(prev), ...Object.keys(next)])

      for (const key of keys) {
        const path = prefix ? `${prefix}.${key}` : key
        const inPrev = Object.hasOwn(prev, key)
        const inNext = Object.hasOwn(next, key)

        if (inPrev !== inNext) out.add(path)
        else collectDiffPathsInner(prev[key], next[key], path, out, seenPrev, seenNext, internals)
      }

      return
    }

    if (Array.isArray(prev) && Array.isArray(next)) {
      if (prev.length !== next.length) out.add(prefix ? `${prefix}.length` : '$.length')

      const len = Math.min(prev.length, next.length)

      for (let i = 0; i < len; i++) {
        const path = prefix ? `${prefix}[${i}]` : `[${i}]`
        const inPrev = i in prev
        const inNext = i in next

        if (inPrev !== inNext) out.add(path)
        else if (inPrev) {
          collectDiffPathsInner(prev[i], next[i], path, out, seenPrev, seenNext, internals)
        }
      }

      return
    }

    out.add(prefix || '$')
  } finally {
    if (typeof prev === 'object' && prev !== null) seenPrev.delete(prev)
    if (typeof next === 'object' && next !== null) seenNext.delete(next)
  }
}

function collectDiffPaths(prev: unknown, next: unknown, internals: ReplayInternals): string[] {
  const paths = new Set<string>()

  try {
    collectDiffPathsInner(prev, next, '', paths, new Set<object>(), new Set<object>(), internals)
  } catch {
    return ['$']
  }

  return paths.size > 0 ? [...paths].sort() : ['$']
}

function makeFailureSignature(
  kind: ReplayFailureKind,
  stepIndex: number,
  label: string | undefined,
  detail: string,
): string {
  return `${kind}:${stepIndex === 0 ? 'init' : 'step'}:${label ?? ''}:${detail}`
}

function historySignatureKey<State>(history: ConcreteHistory<State>, collapsed: boolean): string {
  let out = `${history.initNodeId}:`

  for (let i = 0; i < history.steps.length; i++) {
    const s = history.steps[i]!
    if (i > 0) out += ';'
    out +=
      !collapsed && s.edgeId >= 0
        ? `#${s.edgeId}`
        : `${s.action}@${s.stepLabel ?? ''}#${s.branchIndex}`
  }

  return out
}

function makeRng(seed: number): () => number {
  let state = seed >>> 0
  return () => {
    state = (state + 0x6d2b79f5) >>> 0
    let t = Math.imul(state ^ (state >>> 15), 1 | state)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 0x100000000
  }
}

export function formatReplayFailureImpl<State, Observed>(
  failure: ReplayFailure<State, Observed>,
  internals: ReplayInternals,
  options?: FormatReplayOptions,
): string {
  const lines: string[] = [failure.message]

  if (failure.kind === 'state-mismatch') {
    lines.push(`  Expected: ${internals.formatValue(failure.expected)}`)
    lines.push(`  Observed: ${internals.formatValue(failure.observed)}`)
    if (failure.diff !== undefined) lines.push(`  Diff:     ${failure.diff}`)
  }

  if (failure.disposeError !== undefined) {
    lines.push(`  Dispose:  ${failure.disposeError}`)
  }

  if (failure.shrink.shrunk) {
    lines.push(
      `  Shrunk:   ${failure.shrink.originalLength} -> ${failure.shrink.shrunkLength} ${failure.shrink.shrunkLength === 1 ? 'step' : 'steps'} (${failure.shrink.attempts} ${failure.shrink.attempts === 1 ? 'attempt' : 'attempts'})`,
    )
  }

  if (failure.history.length > 0) {
    lines.push('')
    lines.push('  History:')
    const fullStates = options?.fullStates === true
    const actionWidth = Math.max(
      6,
      ...failure.history.map((entry) => (entry.label ?? '[init]').length),
    )

    for (let i = 0; i < failure.history.length; i++) {
      const entry = failure.history[i]!
      const label = (entry.label ?? '[init]').padEnd(actionWidth)
      const arrow = i === 0 ? '  ' : '-> '
      const suffix = i === failure.history.length - 1 ? '  ✗' : ''
      const body =
        i === 0 || fullStates
          ? internals.formatValue(entry.modelState)
          : internals.formatStateDiff(failure.history[i - 1]!.modelState, entry.modelState)
      lines.push(`    ${entry.stepIndex}. ${label} ${arrow}${body}${suffix}`)
    }
  }

  return lines.join('\n')
}

export async function runCheckImplementation<State, Impl, Observed>(
  spec: ModelSpec<State>,
  adapter: ImplementationAdapter<State, Impl, Observed>,
  options: CheckImplementationOptions | undefined,
  internals: ReplayInternals,
): Promise<ImplementationReport<State, Observed>> {
  const maxHistories = options?.maxHistories ?? DEFAULT_MAX_HISTORIES
  const maxSteps = options?.maxSteps ?? DEFAULT_MAX_STEPS
  const maxHistoryLength = options?.maxHistoryLength ?? DEFAULT_MAX_HISTORY_LENGTH
  const extraHistoriesRequested = options?.extraHistories ?? DEFAULT_EXTRA_HISTORIES
  const seed = options?.seed ?? DEFAULT_SEED
  const shrinkEnabled = options?.shrink ?? true
  const maxShrinkAttempts = options?.maxShrinkAttempts ?? DEFAULT_MAX_SHRINK_ATTEMPTS
  const stopOnFailure = options?.stopOnFailure ?? true

  const configErrors: ModelViolation<State>[] = []

  if (!Number.isInteger(maxHistories) || maxHistories < 1) {
    configErrors.push({
      kind: 'config-error',
      message: `maxHistories must be a positive integer, got ${String(maxHistories)}`,
      trace: [],
    })
  }

  if (!Number.isInteger(maxSteps) || maxSteps < 0) {
    configErrors.push({
      kind: 'config-error',
      message: `maxSteps must be a non-negative integer, got ${String(maxSteps)}`,
      trace: [],
    })
  }

  if (
    maxHistoryLength !== Number.POSITIVE_INFINITY &&
    (!Number.isInteger(maxHistoryLength) || maxHistoryLength < 0)
  ) {
    configErrors.push({
      kind: 'config-error',
      message: `maxHistoryLength must be Infinity or a non-negative integer, got ${String(maxHistoryLength)}`,
      trace: [],
    })
  }

  if (!Number.isInteger(extraHistoriesRequested) || extraHistoriesRequested < 0) {
    configErrors.push({
      kind: 'config-error',
      message: `extraHistories must be a non-negative integer, got ${String(extraHistoriesRequested)}`,
      trace: [],
    })
  }

  if (!Number.isInteger(seed)) {
    configErrors.push({
      kind: 'config-error',
      message: `seed must be a finite integer, got ${String(seed)}`,
      trace: [],
    })
  }

  if (!Number.isInteger(maxShrinkAttempts) || maxShrinkAttempts < 0) {
    configErrors.push({
      kind: 'config-error',
      message: `maxShrinkAttempts must be a non-negative integer, got ${String(maxShrinkAttempts)}`,
      trace: [],
    })
  }

  const makeReport = (
    modelSummary: ReplayModelSummary,
    replaySummary: ReplayStatusSummary,
    coverage: ReplayCoverage,
    modelErrors: readonly ModelViolation<State>[],
    failures: readonly ReplayFailure<State, Observed>[],
    notes: readonly string[],
  ): ImplementationReport<State, Observed> => {
    const ok = modelErrors.length === 0 && failures.length === 0
    return {
      ok,
      model: modelSummary,
      replay: replaySummary,
      coverage,
      modelErrors,
      failures,
      notes,
      format(formatOptions?: FormatReplayOptions) {
        if (ok) {
          const modelDesc =
            modelSummary.status === 'exhaustive'
              ? 'exhaustive'
              : `${modelSummary.status} at ${modelSummary.stopReason}`
          const replayDesc =
            replaySummary.status === 'complete'
              ? 'complete'
              : `${replaySummary.status} at ${replaySummary.stopReason}`
          return `Implementation passed: replayed ${coverage.histories} ${coverage.histories === 1 ? 'history' : 'histories'} (${coverage.steps} ${coverage.steps === 1 ? 'step' : 'steps'}); concrete coverage ${coverage.states}/${coverage.totalModelStates} states, ${coverage.transitions}/${coverage.totalModelTransitions} transitions (model: ${modelDesc}, replay: ${replayDesc})`
        }

        const sections: string[] = []
        for (const err of modelErrors) sections.push(err.message)

        for (const failure of failures) {
          sections.push(formatReplayFailureImpl(failure, internals, formatOptions))
        }

        return sections.join('\n\n')
      },
    }
  }

  const actionNames = Object.keys(spec.actions)

  if (configErrors.length > 0) {
    return makeReport(
      {
        status: 'incomplete',
        stopReason: 'error',
        states: 0,
        expandedStates: 0,
        transitions: 0,
        initStates: 0,
        maxDepthReached: 0,
        durationMs: 0,
        collapsed: spec.key !== undefined || spec.view !== undefined,
        unusedActions: [],
      },
      { status: 'incomplete', stopReason: 'config-error', durationMs: 0 },
      {
        histories: 0,
        shortestHistories: 0,
        extraHistories: 0,
        steps: 0,
        maxHistoryLengthReached: 0,
        initStates: 0,
        totalModelInitStates: 0,
        states: 0,
        totalModelStates: 0,
        transitions: 0,
        totalModelTransitions: 0,
        actions: [],
        uncoveredActions: [...actionNames],
        totalActions: actionNames.length,
      },
      configErrors,
      [],
      ['replay skipped because configuration is invalid'],
    )
  }

  const explored = internals.exploreStateGraph(spec, options?.maxStates, options?.maxDepth)
  const modelStatus: ReplayModelSummary['status'] =
    explored.stopReason === undefined
      ? 'exhaustive'
      : explored.stopReason === 'error'
        ? 'incomplete'
        : 'bounded'
  const modelSummary: ReplayModelSummary = {
    status: modelStatus,
    ...(explored.stopReason !== undefined ? { stopReason: explored.stopReason } : {}),
    states: explored.nodes.length,
    expandedStates: explored.expandedStates,
    transitions: explored.edges.length,
    initStates: explored.initNodeIds.length,
    maxDepthReached: explored.maxDepthReached,
    durationMs: explored.durationMs,
    collapsed: explored.collapsed,
    unusedActions: explored.unusedActions,
  }

  if (explored.errors.length > 0) {
    return makeReport(
      modelSummary,
      { status: 'incomplete', stopReason: 'model-incomplete', durationMs: 0 },
      {
        histories: 0,
        shortestHistories: 0,
        extraHistories: 0,
        steps: 0,
        maxHistoryLengthReached: 0,
        initStates: 0,
        totalModelInitStates: explored.initNodeIds.length,
        states: 0,
        totalModelStates: explored.nodes.length,
        transitions: 0,
        totalModelTransitions: explored.edges.length,
        actions: [],
        uncoveredActions: [...explored.actionNames],
        totalActions: explored.actionNames.length,
      },
      explored.errors,
      [],
      ['replay skipped because model exploration stopped due to an error'],
    )
  }

  const replayStarted = performance.now()
  const { nodes, edges, outEdges, initNodeIds, collapsed, keyOf } = explored

  const projectedExpectedCache = new Map<number, { value: Observed; key?: string }>()
  const observeFn = adapter.observe.bind(adapter) as (
    impl: Impl,
    context: ReplayObserveContext<State>,
  ) => Observed | Promise<Observed>
  const equalsFn = adapter.equals?.bind(adapter) as
    | ((expected: Observed, observed: Observed) => boolean)
    | undefined
  const hashObserved = adapter.project
    ? (value: Observed) => internals.canonicalKey(value)
    : (value: Observed) => keyOf(value as unknown as State)

  const resolveExpected = (
    modelState: State,
    nodeId: number,
    canUseNodeCache: boolean,
  ):
    | { ok: true; value: Observed; key?: string }
    | { ok: false; kind: 'project-error' | 'observe-error'; error: unknown } => {
    if (!adapter.project) {
      const expectedValue = modelState as unknown as Observed
      if (equalsFn) return { ok: true, value: expectedValue }

      if (canUseNodeCache && nodeId >= 0) {
        return { ok: true, value: expectedValue, key: nodes[nodeId]!.key }
      }

      try {
        return { ok: true, value: expectedValue, key: keyOf(modelState) }
      } catch (error) {
        return { ok: false, kind: 'observe-error', error }
      }
    }

    if (canUseNodeCache && nodeId >= 0) {
      const cached = projectedExpectedCache.get(nodeId)
      if (cached !== undefined) return { ok: true, ...cached }
    }

    let projected: Observed

    try {
      projected = adapter.project(modelState)
    } catch (error) {
      return { ok: false, kind: 'project-error', error }
    }

    if (equalsFn) {
      if (canUseNodeCache && nodeId >= 0) projectedExpectedCache.set(nodeId, { value: projected })
      return { ok: true, value: projected }
    }

    let projectedKey: string

    try {
      projectedKey = internals.canonicalKey(projected)
    } catch (error) {
      return { ok: false, kind: 'project-error', error }
    }

    const entry = { value: projected, key: projectedKey }
    if (canUseNodeCache && nodeId >= 0) projectedExpectedCache.set(nodeId, entry)
    return { ok: true, ...entry }
  }

  const compareObserved = (
    expected: Observed,
    expectedKey: string | undefined,
    observed: Observed,
  ):
    | { ok: true; equal: boolean }
    | { ok: false; kind: 'equals-error' | 'observe-error'; error: unknown } => {
    if (equalsFn) {
      try {
        const equal = equalsFn(expected, observed)

        if (typeof equal !== 'boolean') {
          if (isPromiseLike(equal)) void Promise.allSettled([equal])
          throw new TypeError('equals must return a boolean synchronously')
        }

        return { ok: true, equal }
      } catch (error) {
        return { ok: false, kind: 'equals-error', error }
      }
    }

    try {
      return { ok: true, equal: expectedKey === hashObserved(observed) }
    } catch (error) {
      return { ok: false, kind: 'observe-error', error }
    }
  }

  const coveredInitNodes = new Uint8Array(nodes.length)
  const coveredNodes = new Uint8Array(nodes.length)
  const coveredEdges = new Uint8Array(edges.length)
  const coveredActionSet = new Set<string>()
  let coveredInitCount = 0
  let coveredNodeCount = 0
  let coveredEdgeCount = 0
  let historiesReplayed = 0
  let shortestHistoriesReplayed = 0
  let extraHistoriesReplayed = 0
  let stepsExecuted = 0
  let maxHistoryLengthReached = 0

  const markNodeCovered = (nodeId: number) => {
    if (nodeId >= 0 && coveredNodes[nodeId] === 0) {
      coveredNodes[nodeId] = 1
      coveredNodeCount++
    }
  }

  const markInitCovered = (nodeId: number) => {
    if (nodeId >= 0 && coveredInitNodes[nodeId] === 0) {
      coveredInitNodes[nodeId] = 1
      coveredInitCount++
    }

    markNodeCovered(nodeId)
  }

  const markEdgeCovered = (edgeId: number, action: string) => {
    if (edgeId >= 0 && coveredEdges[edgeId] === 0) {
      coveredEdges[edgeId] = 1
      coveredEdgeCount++
    }

    coveredActionSet.add(action)
  }

  const scratchExpected: (Observed | undefined)[] = []
  const scratchObserved: (Observed | undefined)[] = []
  const scratchHasExpected: boolean[] = []
  const scratchHasObserved: boolean[] = []

  const snapshotScratch = (slotCount: number) => ({
    expectedByStep: scratchExpected.slice(0, slotCount),
    observedByStep: scratchObserved.slice(0, slotCount),
    hasExpectedByStep: scratchHasExpected.slice(0, slotCount),
    hasObservedByStep: scratchHasObserved.slice(0, slotCount),
  })

  const makeErrorFailure = (
    kind: Exclude<ReplayFailureKind, 'state-mismatch'>,
    stepIndex: number,
    error: unknown,
    slotCount: number,
    step?: HistoryStep<State>,
  ): RawFailure<Observed> => {
    const errName = errorNameOf(error)
    const errMsg = internals.errorMessage(error)
    const stepDesc =
      stepIndex === 0 ? 'initial state' : `step ${stepIndex} (${step?.label ?? step?.action ?? ''})`
    return {
      kind,
      message: `${kind} at ${stepDesc}: ${errMsg}`,
      signature: makeFailureSignature(kind, stepIndex, step?.label, `${errName}:${errMsg}`),
      stepIndex,
      ...(step !== undefined
        ? {
            action: step.action,
            ...(step.stepLabel !== undefined ? { stepLabel: step.stepLabel } : {}),
            label: step.label,
          }
        : {}),
      ...snapshotScratch(slotCount),
    }
  }

  const makeMismatchFailure = (
    stepIndex: number,
    expected: Observed,
    observed: Observed,
    slotCount: number,
    step?: HistoryStep<State>,
  ): RawFailure<Observed> => {
    const diffPaths = collectDiffPaths(expected, observed, internals)
    const diff = internals.formatStateDiff(expected, observed)
    const stepDesc =
      stepIndex === 0 ? 'initial state' : `step ${stepIndex} (${step?.label ?? step?.action ?? ''})`
    return {
      kind: 'state-mismatch',
      message: `state-mismatch at ${stepDesc}: observed implementation state diverged from model`,
      signature: makeFailureSignature(
        'state-mismatch',
        stepIndex,
        step?.label,
        diffPaths.join(','),
      ),
      stepIndex,
      ...(step !== undefined
        ? {
            action: step.action,
            ...(step.stepLabel !== undefined ? { stepLabel: step.stepLabel } : {}),
            label: step.label,
          }
        : {}),
      expected,
      observed,
      diff,
      ...snapshotScratch(slotCount),
    }
  }

  const executeHistory = async (
    history: ConcreteHistory<State>,
    recordCoverage: boolean,
  ): Promise<RawFailure<Observed> | undefined> => {
    let created = false
    let impl: Impl
    let failure: RawFailure<Observed> | undefined
    let reachedSlots = 0

    try {
      run: {
        const initCtx: ReplayInitContext<State> = {
          initIndex: history.initIndex,
          ...(history.initLabel !== undefined ? { initLabel: history.initLabel } : {}),
          ...(history.initTraceLabel !== undefined ? { label: history.initTraceLabel } : {}),
          state: history.initState,
        }

        try {
          const maybeImpl = adapter.create(history.initState, initCtx)
          impl = isPromiseLike(maybeImpl) ? await maybeImpl : maybeImpl
          created = true
        } catch (error) {
          failure = makeErrorFailure('create-error', 0, error, 0)
          break run
        }

        reachedSlots = 1
        scratchHasExpected[0] = false
        scratchHasObserved[0] = false

        const initExpected = resolveExpected(history.initState, history.initNodeId, true)

        if (!initExpected.ok) {
          failure = makeErrorFailure(initExpected.kind, 0, initExpected.error, 1)
          break run
        }

        scratchExpected[0] = initExpected.value
        scratchHasExpected[0] = true

        let observedInit: Observed

        try {
          const maybeObs = observeFn(impl, { stepIndex: 0, expected: history.initState })
          observedInit = isPromiseLike(maybeObs) ? await maybeObs : maybeObs
        } catch (error) {
          failure = makeErrorFailure('observe-error', 0, error, 1)
          break run
        }

        scratchObserved[0] = observedInit
        scratchHasObserved[0] = true

        const initCmp = compareObserved(initExpected.value, initExpected.key, observedInit)

        if (!initCmp.ok) {
          failure = makeErrorFailure(initCmp.kind, 0, initCmp.error, 1)
          break run
        }

        if (!initCmp.equal) {
          failure = makeMismatchFailure(0, initExpected.value, observedInit, 1)
          break run
        }

        if (recordCoverage) markInitCovered(history.initNodeId)

        for (let i = 0; i < history.steps.length; i++) {
          const step = history.steps[i]!
          const stepIndex = i + 1
          reachedSlots = stepIndex + 1
          scratchHasExpected[stepIndex] = false
          scratchHasObserved[stepIndex] = false

          const stepCtx: ReplayStepContext<State> = {
            stepIndex,
            action: step.action,
            ...(step.stepLabel !== undefined ? { stepLabel: step.stepLabel } : {}),
            label: step.label,
            branchIndex: step.branchIndex,
            prev: step.prev,
            next: step.next,
          }

          if (recordCoverage) {
            stepsExecuted++
            if (stepIndex > maxHistoryLengthReached) maxHistoryLengthReached = stepIndex
          }

          try {
            const maybeExec = adapter.execute(impl, stepCtx)
            if (isPromiseLike(maybeExec)) await maybeExec
          } catch (error) {
            failure = makeErrorFailure('execute-error', stepIndex, error, reachedSlots, step)
            break run
          }

          const expectedRes = resolveExpected(
            step.next,
            step.toNodeId,
            !step.hasDistinctConcreteNext,
          )

          if (!expectedRes.ok) {
            failure = makeErrorFailure(
              expectedRes.kind,
              stepIndex,
              expectedRes.error,
              reachedSlots,
              step,
            )
            break run
          }

          scratchExpected[stepIndex] = expectedRes.value
          scratchHasExpected[stepIndex] = true

          let observed: Observed

          try {
            const obsCtx: ReplayObserveContext<State> = {
              stepIndex,
              expected: step.next,
              action: step.action,
              ...(step.stepLabel !== undefined ? { stepLabel: step.stepLabel } : {}),
              label: step.label,
            }
            const maybeObs = observeFn(impl, obsCtx)
            observed = isPromiseLike(maybeObs) ? await maybeObs : maybeObs
          } catch (error) {
            failure = makeErrorFailure('observe-error', stepIndex, error, reachedSlots, step)
            break run
          }

          scratchObserved[stepIndex] = observed
          scratchHasObserved[stepIndex] = true

          const cmp = compareObserved(expectedRes.value, expectedRes.key, observed)

          if (!cmp.ok) {
            failure = makeErrorFailure(cmp.kind, stepIndex, cmp.error, reachedSlots, step)
            break run
          }

          if (!cmp.equal) {
            failure = makeMismatchFailure(
              stepIndex,
              expectedRes.value,
              observed,
              reachedSlots,
              step,
            )
            break run
          }

          if (recordCoverage) {
            markNodeCovered(step.toNodeId)
            markEdgeCovered(step.edgeId, step.action)
          }
        }
      }
    } finally {
      if (created && adapter.dispose) {
        try {
          const maybeDispose = adapter.dispose(impl!)
          if (isPromiseLike(maybeDispose)) await maybeDispose
        } catch (error) {
          if (failure !== undefined) {
            failure = { ...failure, disposeError: internals.errorMessage(error) }
          } else {
            const lastStepIndex = history.steps.length
            const lastStep = lastStepIndex > 0 ? history.steps[lastStepIndex - 1] : undefined
            failure = makeErrorFailure(
              'dispose-error',
              lastStepIndex,
              error,
              reachedSlots,
              lastStep,
            )
          }
        }
      }
    }

    return failure
  }

  const edgeToHistoryStep = (edge: ExploredEdge<State>): HistoryStep<State> => {
    const prev = nodes[edge.from]!.state
    const hasDistinctConcreteNext = Object.hasOwn(edge, 'concreteNext')
    const next = hasDistinctConcreteNext ? edge.concreteNext! : nodes[edge.to]!.state
    return {
      action: edge.action,
      ...(edge.stepLabel !== undefined ? { stepLabel: edge.stepLabel } : {}),
      label: edge.label,
      branchIndex: edge.branchIndex,
      prev,
      next,
      fromNodeId: edge.from,
      toNodeId: edge.to,
      edgeId: edge.id,
      hasDistinctConcreteNext,
    }
  }

  const reconstructHistory = (
    targetNodeId: number,
    trailingEdge?: ExploredEdge<State>,
  ): ConcreteHistory<State> => {
    const reversedSteps: HistoryStep<State>[] = trailingEdge
      ? [edgeToHistoryStep(trailingEdge)]
      : []
    let cur = targetNodeId

    while (nodes[cur]!.parent !== -1) {
      const edge = edges[nodes[cur]!.parentEdgeId]!
      reversedSteps.push(edgeToHistoryStep(edge))
      cur = edge.from
    }

    reversedSteps.reverse()
    const initNode = nodes[cur]!
    return {
      initNodeId: initNode.id,
      initIndex: initNode.initIndex,
      ...(initNode.initLabel !== undefined ? { initLabel: initNode.initLabel } : {}),
      ...(initNode.parentAction !== undefined ? { initTraceLabel: initNode.parentAction } : {}),
      initState: initNode.state,
      steps: reversedSteps,
    }
  }

  const concreteErrors: ModelViolation<State>[] = []

  const mutationKey = (state: State) => {
    if (spec.key && !adapter.project && !equalsFn) return keyOf(state)

    try {
      return internals.canonicalKey(state)
    } catch {
      return keyOf(state)
    }
  }

  const enumerateActionOutcomes = (
    curState: State,
    curNodeId: number,
    action: string,
    out: HistoryStep<State>[],
  ): void => {
    const handler = spec.actions[action]
    if (!handler || concreteErrors.length) return

    const fail = (kind: ModelViolation<State>['kind'], message: string) => {
      concreteErrors.push({ kind, property: action, message, trace: [{ state: curState }] })
    }

    let raw: ActionResult<State>
    let before: string | undefined

    try {
      if (spec.detectMutation !== false) before = mutationKey(curState)
    } catch (error) {
      return fail('key-error', `state key threw: ${internals.errorMessage(error)}`)
    }

    try {
      raw = handler(curState)
    } catch (error) {
      return fail('action-error', `action "${action}" threw: ${internals.errorMessage(error)}`)
    }

    if (before !== undefined) {
      let changed = true

      try {
        changed = mutationKey(curState) !== before
      } catch {}

      if (changed)
        return fail('state-mutated', `action "${action}" mutated its input state in place`)
    }

    if (raw === undefined) return
    const items = internals.isBranch<State>(raw) ? raw.items : [raw]

    for (let branchIndex = 0; branchIndex < items.length; branchIndex++) {
      const item = items[branchIndex]!
      const sl = internals.isLabeledStep<State>(item) ? item.label : undefined
      const st = internals.isLabeledStep<State>(item) ? item.state : item

      if (internals.isBranch(st) || internals.isLabeledStep(st))
        return fail('action-error', 'nested branch() or step() inside branch() is not allowed')

      if (spec.constraint) {
        try {
          if (!spec.constraint(st)) continue
        } catch (error) {
          return fail('constraint-error', `constraint threw: ${internals.errorMessage(error)}`)
        }
      }

      const label = sl !== undefined ? `${action}(${sl})` : action
      let toNodeId = -1
      let edgeId = -1

      if (curNodeId >= 0) {
        for (const edge of outEdges[curNodeId]!) {
          if (edge.action === action && edge.stepLabel === sl && edge.branchIndex === branchIndex) {
            toNodeId = edge.to
            edgeId = edge.id
            break
          }
        }
      }

      out.push({
        action,
        ...(sl !== undefined ? { stepLabel: sl } : {}),
        label,
        branchIndex,
        prev: curState,
        next: st,
        fromNodeId: curNodeId,
        toNodeId,
        edgeId,
        hasDistinctConcreteNext: true,
      })
    }
  }

  const stepModelConcretely = (
    curState: State,
    curNodeId: number,
    action: string,
    stepLabel: string | undefined,
    branchIndex: number,
  ): HistoryStep<State> | undefined => {
    if (!collapsed && curNodeId >= 0) {
      const outgoing = outEdges[curNodeId]!
      let fallback: ExploredEdge<State> | undefined

      for (let i = 0; i < outgoing.length; i++) {
        const edge = outgoing[i]!
        if (edge.action !== action) continue

        if (stepLabel !== undefined) {
          if (edge.stepLabel === stepLabel) {
            if (edge.branchIndex === branchIndex) return edgeToHistoryStep(edge)
            if (fallback === undefined) fallback = edge
          }
        } else if (edge.stepLabel === undefined && edge.branchIndex === branchIndex) {
          return edgeToHistoryStep(edge)
        }
      }

      return fallback !== undefined ? edgeToHistoryStep(fallback) : undefined
    }

    const candidates: HistoryStep<State>[] = []
    enumerateActionOutcomes(curState, curNodeId, action, candidates)
    if (concreteErrors.length) return undefined
    let fallback: HistoryStep<State> | undefined

    for (const cand of candidates) {
      if (stepLabel !== undefined) {
        if (cand.stepLabel === stepLabel) {
          if (cand.branchIndex === branchIndex) return cand
          if (fallback === undefined) fallback = cand
        }
      } else if (cand.stepLabel === undefined && cand.branchIndex === branchIndex) {
        return cand
      }
    }

    return fallback
  }

  const validateCandidateSteps = (
    initNodeId: number,
    specs: readonly { action: string; stepLabel?: string; branchIndex: number }[],
  ): ConcreteHistory<State> | undefined => {
    const initNode = nodes[initNodeId]
    if (!initNode) return undefined
    const built: HistoryStep<State>[] = []
    let curState = initNode.state
    let curNodeId = initNode.id

    for (let i = 0; i < specs.length; i++) {
      const req = specs[i]!
      const step = stepModelConcretely(
        curState,
        curNodeId,
        req.action,
        req.stepLabel,
        req.branchIndex,
      )
      if (!step) return undefined
      built.push(step)
      curState = step.next
      curNodeId = step.toNodeId
    }

    return {
      initNodeId: initNode.id,
      initIndex: initNode.initIndex,
      ...(initNode.initLabel !== undefined ? { initLabel: initNode.initLabel } : {}),
      ...(initNode.parentAction !== undefined ? { initTraceLabel: initNode.parentAction } : {}),
      initState: initNode.state,
      steps: built,
    }
  }

  const truncateHistory = (
    history: ConcreteHistory<State>,
    length: number,
  ): ConcreteHistory<State> =>
    length >= history.steps.length ? history : { ...history, steps: history.steps.slice(0, length) }

  const isStrictPrefixOf = (
    candidate: ConcreteHistory<State>,
    target: ConcreteHistory<State>,
  ): boolean => {
    if (candidate.initNodeId !== target.initNodeId) return false
    if (candidate.steps.length >= target.steps.length) return false

    for (let i = 0; i < candidate.steps.length; i++) {
      const a = candidate.steps[i]!
      const b = target.steps[i]!

      if (a.action !== b.action || a.stepLabel !== b.stepLabel || a.branchIndex !== b.branchIndex) {
        return false
      }
    }

    return true
  }

  const buildReplayFailure = (
    raw: RawFailure<Observed>,
    history: ConcreteHistory<State>,
    shrink: ReplayShrinkInfo,
  ): ReplayFailure<State, Observed> => {
    const truncated = truncateHistory(history, raw.stepIndex)
    const trace: ReplayTraceStep<State, Observed>[] = [
      {
        stepIndex: 0,
        ...(truncated.initTraceLabel !== undefined ? { label: truncated.initTraceLabel } : {}),
        modelState: truncated.initState,
        ...(raw.hasExpectedByStep[0] ? { expected: raw.expectedByStep[0] as Observed } : {}),
        ...(raw.hasObservedByStep[0] ? { observed: raw.observedByStep[0] as Observed } : {}),
      },
    ]

    for (let i = 0; i < truncated.steps.length; i++) {
      const st = truncated.steps[i]!
      const slot = i + 1
      trace.push({
        stepIndex: slot,
        action: st.action,
        ...(st.stepLabel !== undefined ? { stepLabel: st.stepLabel } : {}),
        label: st.label,
        branchIndex: st.branchIndex,
        modelState: st.next,
        ...(raw.hasExpectedByStep[slot] ? { expected: raw.expectedByStep[slot] as Observed } : {}),
        ...(raw.hasObservedByStep[slot] ? { observed: raw.observedByStep[slot] as Observed } : {}),
      })
    }

    return {
      kind: raw.kind,
      message: raw.message,
      signature: raw.signature,
      stepIndex: raw.stepIndex,
      ...(raw.action !== undefined ? { action: raw.action } : {}),
      ...(raw.stepLabel !== undefined ? { stepLabel: raw.stepLabel } : {}),
      ...(raw.label !== undefined ? { label: raw.label } : {}),
      ...(raw.kind === 'state-mismatch'
        ? {
            expected: raw.expected as Observed,
            observed: raw.observed as Observed,
            ...(raw.diff !== undefined ? { diff: raw.diff } : {}),
          }
        : {}),
      ...(raw.disposeError !== undefined ? { disposeError: raw.disposeError } : {}),
      history: trace,
      shrink,
    }
  }

  const shrinkFailure = async (
    initialRaw: RawFailure<Observed>,
    initialHistory: ConcreteHistory<State>,
  ): Promise<ReplayFailure<State, Observed>> => {
    let bestHistory = truncateHistory(initialHistory, initialRaw.stepIndex)
    let bestRaw = initialRaw
    const originalLength = bestHistory.steps.length

    if (!shrinkEnabled || originalLength === 0 || maxShrinkAttempts === 0) {
      return buildReplayFailure(bestRaw, bestHistory, {
        attempted: false,
        shrunk: false,
        originalLength,
        shrunkLength: originalLength,
        attempts: 0,
        hitLimit: false,
      })
    }

    const targetSignature = initialRaw.signature
    const tried = new Set<string>([historySignatureKey(bestHistory, collapsed)])
    let attempts = 0
    let hitLimit = false

    const tryCandidate = async (
      candidate: ConcreteHistory<State> | undefined,
    ): Promise<'improved' | 'no' | 'skip' | 'limit'> => {
      if (concreteErrors.length) {
        hitLimit = true
        return 'limit'
      }

      if (!candidate || candidate.steps.length >= bestHistory.steps.length) return 'skip'

      if (bestRaw.kind !== 'dispose-error' && isStrictPrefixOf(candidate, bestHistory)) {
        return 'skip'
      }

      const key = historySignatureKey(candidate, collapsed)
      if (tried.has(key)) return 'skip'

      if (attempts >= maxShrinkAttempts) {
        hitLimit = true
        return 'limit'
      }

      tried.add(key)
      attempts++

      const res = await executeHistory(candidate, false)

      if (res !== undefined && res.signature === targetSignature) {
        const shrunkCandidate = truncateHistory(candidate, res.stepIndex)

        if (shrunkCandidate.steps.length < bestHistory.steps.length) {
          bestHistory = shrunkCandidate
          bestRaw = res
          return 'improved'
        }
      }

      return 'no'
    }

    while (bestHistory.steps.length > 0 && !hitLimit) {
      let improved = false
      const n = bestHistory.steps.length

      for (let i = n - 1; i >= 1; i--) {
        const nodeId = bestHistory.steps[i - 1]!.toNodeId
        if (nodeId < 0 || nodes[nodeId]!.depth >= i) continue
        const prefix = reconstructHistory(nodeId)
        const candidate = validateCandidateSteps(prefix.initNodeId, [
          ...prefix.steps,
          ...bestHistory.steps.slice(i),
        ])
        const outcome = await tryCandidate(candidate)

        if (outcome === 'improved') {
          improved = true
          break
        }

        if (outcome === 'limit') break
      }

      if (improved || hitLimit) continue

      const stateIds: number[] = [bestHistory.initNodeId]
      for (const st of bestHistory.steps) stateIds.push(st.toNodeId)

      const loops: { a: number; b: number }[] = []

      for (let a = 0; a < stateIds.length; a++) {
        const sid = stateIds[a]!
        if (sid < 0) continue

        for (let b = stateIds.length - 1; b > a; b--) {
          if (stateIds[b] === sid) loops.push({ a, b })
        }
      }

      loops.sort((x, y) => y.b - y.a - (x.b - x.a) || x.a - y.a)

      for (const { a, b } of loops) {
        const candidate = validateCandidateSteps(bestHistory.initNodeId, [
          ...bestHistory.steps.slice(0, a),
          ...bestHistory.steps.slice(b),
        ])
        const outcome = await tryCandidate(candidate)

        if (outcome === 'improved') {
          improved = true
          break
        }

        if (outcome === 'limit') break
      }

      if (improved || hitLimit) continue

      const prefixLen = n - 1
      const canDropLast =
        bestRaw.kind === 'dispose-error' ||
        bestHistory.steps.slice(0, prefixLen).some((st) => st.label === bestRaw.label)
      const maxSpan = canDropLast ? n : prefixLen

      for (
        let chunk = Math.max(1, Math.floor(maxSpan / 2));
        chunk >= 1 && !improved && !hitLimit;
        chunk = chunk === 1 ? 0 : Math.floor(chunk / 2)
      ) {
        for (let start = 0; start + chunk <= maxSpan; start += chunk) {
          const candidate = validateCandidateSteps(bestHistory.initNodeId, [
            ...bestHistory.steps.slice(0, start),
            ...bestHistory.steps.slice(start + chunk),
          ])
          const outcome = await tryCandidate(candidate)

          if (outcome === 'improved') {
            improved = true
            break
          }

          if (outcome === 'limit') break
        }
      }

      if (improved || hitLimit) continue

      if (initNodeIds.length > 1) {
        for (const altInitId of initNodeIds) {
          if (altInitId === bestHistory.initNodeId) continue

          for (let drop = n - 1; drop >= 1; drop--) {
            const candidate = validateCandidateSteps(altInitId, bestHistory.steps.slice(drop))
            const outcome = await tryCandidate(candidate)

            if (outcome === 'improved') {
              improved = true
              break
            }

            if (outcome === 'limit') break
          }

          if (improved || hitLimit) break
        }
      }

      if (!improved) break
    }

    return buildReplayFailure(bestRaw, bestHistory, {
      attempted: attempts > 0,
      shrunk: bestHistory.steps.length < originalLength,
      originalLength,
      shrunkLength: bestHistory.steps.length,
      attempts,
      hitLimit: hitLimit && !concreteErrors.length,
    })
  }

  let hitMaxHistoryLength = false
  const hasEligibleOutgoing = new Uint8Array(nodes.length)

  for (let i = 0; i < edges.length; i++) {
    const edge = edges[i]!

    if (nodes[edge.from]!.depth + 1 <= maxHistoryLength) {
      hasEligibleOutgoing[edge.from] = 1
    } else {
      hitMaxHistoryLength = true
    }
  }

  for (let i = 0; i < nodes.length; i++) {
    if (nodes[i]!.depth > maxHistoryLength) {
      hitMaxHistoryLength = true
      break
    }
  }

  const maxBucketLen = Math.min(
    maxHistoryLength === Number.POSITIVE_INFINITY
      ? modelSummary.maxDepthReached + 1
      : maxHistoryLength,
    modelSummary.maxDepthReached + 1,
  )
  const buckets: number[][] = Array.from({ length: maxBucketLen + 1 }, () => [])

  for (let v = 0; v < nodes.length; v++) {
    const depth = nodes[v]!.depth

    if (depth <= maxHistoryLength && hasEligibleOutgoing[v] === 0) {
      buckets[depth]!.push(-(v + 1))
    }
  }

  for (let e = 0; e < edges.length; e++) {
    const edge = edges[e]!
    const len = nodes[edge.from]!.depth + 1

    if (len <= maxHistoryLength && nodes[edge.to]!.parentEdgeId !== edge.id) {
      buckets[len]!.push(e)
    }
  }

  const executedHistoryKeys = extraHistoriesRequested > 0 ? new Set<string>() : undefined
  const seenEdgePairs = extraHistoriesRequested > 0 ? new Set<number>() : undefined
  const pairStride = edges.length + 1

  const recordWalkEdgePairs = (history: ConcreteHistory<State>) => {
    if (!seenEdgePairs) return
    let prevEdgeId = -1

    for (const st of history.steps) {
      if (st.edgeId >= 0) {
        seenEdgePairs.add((prevEdgeId + 1) * pairStride + st.edgeId)
        prevEdgeId = st.edgeId
      } else {
        prevEdgeId = -1
      }
    }
  }

  const failures: ReplayFailure<State, Observed>[] = []
  let replayStopReason: ReplayStopReason | undefined
  let stopped = false

  for (let len = 0; len < buckets.length && !stopped; len++) {
    const bucket = buckets[len]!

    for (let idx = 0; idx < bucket.length; idx++) {
      if (historiesReplayed >= maxHistories) {
        replayStopReason ??= 'maxHistories'
        stopped = true
        break
      }

      if (len > 0 && stepsExecuted >= maxSteps) {
        replayStopReason ??= 'maxSteps'
        stopped = true
        break
      }

      const desc = bucket[idx]!
      let history =
        desc < 0
          ? reconstructHistory(-(desc + 1))
          : reconstructHistory(edges[desc]!.from, edges[desc]!)

      let truncatedForMaxSteps = false

      if (history.steps.length > 0 && stepsExecuted + history.steps.length > maxSteps) {
        history = truncateHistory(history, maxSteps - stepsExecuted)
        truncatedForMaxSteps = true
      }

      if (executedHistoryKeys) executedHistoryKeys.add(historySignatureKey(history, collapsed))
      recordWalkEdgePairs(history)

      historiesReplayed++
      shortestHistoriesReplayed++
      const rawFailure = await executeHistory(history, true)

      if (rawFailure !== undefined) {
        const finalFailure = await shrinkFailure(rawFailure, history)
        failures.push(finalFailure)

        if (stopOnFailure || concreteErrors.length) {
          replayStopReason = 'failure'
          stopped = true
          break
        }
      }

      if (truncatedForMaxSteps) {
        replayStopReason ??= 'maxSteps'
        stopped = true
        break
      }
    }
  }

  const enumerateConcreteOutgoing = (curState: State, curNodeId: number): HistoryStep<State>[] => {
    if (!collapsed && curNodeId >= 0) {
      return outEdges[curNodeId]!.map((edge) => edgeToHistoryStep(edge))
    }

    const result: HistoryStep<State>[] = []

    for (const action of explored.actionNames) {
      enumerateActionOutcomes(curState, curNodeId, action, result)
    }

    return result
  }

  if (
    !stopped &&
    extraHistoriesRequested > 0 &&
    initNodeIds.length > 0 &&
    edges.length > 0 &&
    maxHistoryLength > 0
  ) {
    const rng = makeRng(seed)

    walks: for (let w = 0; w < extraHistoriesRequested && !stopped; w++) {
      if (historiesReplayed >= maxHistories) {
        replayStopReason ??= 'maxHistories'
        stopped = true
        break
      }

      if (stepsExecuted >= maxSteps) {
        replayStopReason ??= 'maxSteps'
        stopped = true
        break
      }

      const stepLimit = Math.min(
        maxHistoryLength === Number.POSITIVE_INFINITY ? maxSteps - stepsExecuted : maxHistoryLength,
        maxSteps - stepsExecuted,
      )

      if (stepLimit <= 0) {
        replayStopReason ??= 'maxSteps'
        stopped = true
        break
      }

      let chosenHistory: ConcreteHistory<State> | undefined

      for (let retry = 0; retry < 4; retry++) {
        const initNodeId = initNodeIds[(w + retry) % initNodeIds.length]!
        const initNode = nodes[initNodeId]!
        const walkSteps: HistoryStep<State>[] = []
        let curState = initNode.state
        let curNodeId = initNode.id
        let prevEdgeId = -1
        const targetLen =
          stepLimit <= 1
            ? stepLimit
            : Math.max(1, Math.min(stepLimit, 2 + Math.floor(rng() * stepLimit)))

        for (let s = 0; s < targetLen; s++) {
          const outgoing = enumerateConcreteOutgoing(curState, curNodeId)
          if (concreteErrors.length) break walks
          if (outgoing.length === 0) break

          let selected: HistoryStep<State>

          if (seenEdgePairs) {
            const unseen = outgoing.filter(
              (cand) =>
                cand.edgeId < 0 || !seenEdgePairs.has((prevEdgeId + 1) * pairStride + cand.edgeId),
            )
            const pool = unseen.length > 0 ? unseen : outgoing
            selected = pool[Math.floor(rng() * pool.length)]!
          } else {
            selected = outgoing[Math.floor(rng() * outgoing.length)]!
          }

          walkSteps.push(selected)
          curState = selected.next
          curNodeId = selected.toNodeId
          prevEdgeId = selected.edgeId
        }

        if (walkSteps.length === 0) continue

        const candidate: ConcreteHistory<State> = {
          initNodeId: initNode.id,
          initIndex: initNode.initIndex,
          ...(initNode.initLabel !== undefined ? { initLabel: initNode.initLabel } : {}),
          ...(initNode.parentAction !== undefined ? { initTraceLabel: initNode.parentAction } : {}),
          initState: initNode.state,
          steps: walkSteps,
        }
        const hKey = historySignatureKey(candidate, collapsed)

        if (!executedHistoryKeys?.has(hKey)) {
          executedHistoryKeys?.add(hKey)
          chosenHistory = candidate
          break
        }
      }

      if (!chosenHistory) continue
      recordWalkEdgePairs(chosenHistory)
      historiesReplayed++
      extraHistoriesReplayed++

      const rawFailure = await executeHistory(chosenHistory, true)

      if (rawFailure !== undefined) {
        const finalFailure = await shrinkFailure(rawFailure, chosenHistory)
        failures.push(finalFailure)

        if (stopOnFailure || concreteErrors.length) {
          replayStopReason = 'failure'
          stopped = true
          break
        }
      }
    }
  }

  scratchExpected.length = 0
  scratchObserved.length = 0
  scratchHasExpected.length = 0
  scratchHasObserved.length = 0

  if (concreteErrors.length) {
    replayStopReason = 'model-incomplete'
  } else if (replayStopReason === undefined && hitMaxHistoryLength) {
    replayStopReason = 'maxHistoryLength'
  } else if (replayStopReason === undefined && failures.length > 0) {
    replayStopReason = 'failure'
  }

  const replayStatus: ReplayStatusSummary['status'] =
    replayStopReason === undefined
      ? 'complete'
      : replayStopReason === 'model-incomplete'
        ? 'incomplete'
        : replayStopReason === 'failure'
          ? stopOnFailure
            ? 'stopped'
            : 'incomplete'
          : 'bounded'

  const coveredActions = explored.actionNames.filter((name) => coveredActionSet.has(name))
  const uncoveredActions = explored.actionNames.filter((name) => !coveredActionSet.has(name))

  const coverage: ReplayCoverage = {
    histories: historiesReplayed,
    shortestHistories: shortestHistoriesReplayed,
    extraHistories: extraHistoriesReplayed,
    steps: stepsExecuted,
    maxHistoryLengthReached,
    initStates: coveredInitCount,
    totalModelInitStates: initNodeIds.length,
    states: coveredNodeCount,
    totalModelStates: nodes.length,
    transitions: coveredEdgeCount,
    totalModelTransitions: edges.length,
    actions: coveredActions,
    uncoveredActions,
    totalActions: explored.actionNames.length,
  }

  const notes: string[] = []

  if (modelSummary.status === 'bounded') {
    notes.push(
      `model exploration was bounded at ${modelSummary.stopReason} (${modelSummary.states} states, ${modelSummary.transitions} transitions); concrete coverage is measured against the explored subgraph only`,
    )
  }

  if (collapsed) {
    notes.push(
      `model states were collapsed by ${spec.key ? 'key' : 'view'}; concrete coverage counts abstract model states and transitions`,
    )
  }

  if (replayStatus === 'bounded') {
    notes.push(
      `replay stopped at ${replayStopReason} (${coverage.histories} histories, ${coverage.steps} steps; covered ${coverage.states}/${coverage.totalModelStates} states, ${coverage.transitions}/${coverage.totalModelTransitions} transitions)`,
    )
  } else if (replayStatus === 'stopped') {
    notes.push(
      `replay stopped after failure (${coverage.histories} histories, ${coverage.steps} steps before stopping)`,
    )
  }

  if (uncoveredActions.length > 0) {
    notes.push(`actions not concretely verified: ${uncoveredActions.join(', ')}`)
  }

  return makeReport(
    concreteErrors.length
      ? { ...modelSummary, status: 'incomplete', stopReason: 'error' }
      : modelSummary,
    {
      status: replayStatus,
      ...(replayStopReason !== undefined ? { stopReason: replayStopReason } : {}),
      durationMs: Math.round(performance.now() - replayStarted),
    },
    coverage,
    concreteErrors,
    failures,
    notes,
  )
}
