const BRANCH = Symbol('pudding.model.branch')
const STEP = Symbol('pudding.model.step')

export interface LabeledStep<State> {
  readonly [STEP]: true
  readonly label: string
  readonly state: State
}

export interface BranchResult<State> {
  readonly [BRANCH]: true
  readonly items: readonly (State | LabeledStep<State>)[]
}

export type InitResult<State> = State | BranchResult<State>
export type ActionResult<State> = State | BranchResult<State> | void | undefined
export type ActionHandler<State> = (state: State) => ActionResult<State>

export type TransitionCheck<State> = (
  prev: State,
  next: State,
  action: string,
  label: string,
) => boolean

export interface LeadsTo<State> {
  from: (state: State) => boolean
  to: (state: State) => boolean
}

export interface ModelSpec<State> {
  init: () => InitResult<State>
  actions: Record<string, ActionHandler<State>>
  invariants?: Record<string, (state: State) => boolean>
  transitions?: Record<string, TransitionCheck<State>>
  reachable?: Record<string, (state: State) => boolean>
  canReach?: Record<string, LeadsTo<State>>
  terminal?: (state: State) => boolean
  deadlockFree?: boolean
  eventually?: Record<string, (state: State) => boolean>
  leadsTo?: Record<string, LeadsTo<State>>
  fair?: 'all' | readonly string[]
  strongFair?: 'all' | readonly string[]
  constraint?: (state: State) => boolean
  view?: (state: State) => unknown
  maxStates?: number
  maxDepth?: number
  key?: (state: State) => string
  detectMutation?: boolean
}

export type ViolationKind =
  | 'init-error'
  | 'empty-init'
  | 'config-error'
  | 'action-error'
  | 'state-mutated'
  | 'invariant'
  | 'invariant-error'
  | 'transition'
  | 'transition-error'
  | 'reachable'
  | 'reachable-error'
  | 'can-reach'
  | 'deadlock'
  | 'eventually'
  | 'leads-to'
  | 'liveness-error'
  | 'vacuous'

export type PropertySection =
  | 'invariant'
  | 'transition'
  | 'reachable'
  | 'can-reach'
  | 'eventually'
  | 'leads-to'

export type StopReason = 'maxStates' | 'maxDepth' | 'constraint'

export interface TraceStep<State> {
  action?: string
  state: State
}

export interface ModelViolation<State> {
  kind: ViolationKind
  section?: PropertySection
  property?: string
  message: string
  trace: readonly TraceStep<State>[]
  triggerIndex?: number
  cycle?: readonly TraceStep<State>[]
  cycleStartIndex?: number
}

export interface ModelReport<State> {
  ok: boolean
  status: 'exhaustive' | 'bounded'
  stopReason?: StopReason
  states: number
  expandedStates: number
  transitions: number
  maxDepthReached: number
  durationMs: number
  unusedActions: readonly string[]
  violations: readonly ModelViolation<State>[]
  notes: readonly string[]
  format(options?: FormatViolationOptions): string
}

export interface AssertModelOptions {
  strict?: boolean
}

export interface FormatViolationOptions {
  states?: number
  transitions?: number
  fullStates?: boolean
}

export function step<State>(label: string, state: State): LabeledStep<State> {
  return { [STEP]: true, label, state }
}

export function branch<State>(items: readonly (State | LabeledStep<State>)[]): BranchResult<State> {
  return { [BRANCH]: true, items }
}

function isBranch<State>(value: unknown): value is BranchResult<State> {
  return typeof value === 'object' && value !== null && BRANCH in value
}

function isLabeledStep<State>(value: unknown): value is LabeledStep<State> {
  return typeof value === 'object' && value !== null && STEP in value
}

function isPlainObject(value: unknown): value is Record<string, unknown> {
  if (typeof value !== 'object' || value === null) return false

  if (
    Array.isArray(value) ||
    value instanceof Date ||
    value instanceof Map ||
    value instanceof Set
  ) {
    return false
  }

  const proto = Object.getPrototypeOf(value) as unknown
  return proto === Object.prototype || proto === null
}

function isScalar(value: unknown): boolean {
  return value === null || typeof value !== 'object'
}

const sharedSeen = new Set<object>()

function canonicalKeyInner(value: unknown, seen: Set<object>): string {
  if (value === null) return 'null'

  switch (typeof value) {
    case 'undefined':
      return 'undef'
    case 'boolean':
      return value ? 'true' : 'false'
    case 'number':
      if (Number.isNaN(value)) return 'num:NaN'
      if (value === 0) return 'num:0'
      return `num:${String(value)}`
    case 'bigint':
      return `big:${value.toString()}`
    case 'string':
      return `str:${JSON.stringify(value)}`
    case 'symbol':
      return `sym:${String(value)}`
    case 'function':
      throw new Error('model state cannot contain functions without a custom `key` function')
    case 'object': {
      if (seen.has(value)) throw new Error('model state cannot contain circular references')
      seen.add(value)

      try {
        if (value instanceof Date) return `date:${String(value.getTime())}`

        if (Array.isArray(value)) {
          let out = 'arr:['

          for (let i = 0; i < value.length; i++) {
            if (i > 0) out += ','
            out += canonicalKeyInner(value[i], seen)
          }

          return `${out}]`
        }

        if (value instanceof Set) {
          const entries: string[] = []
          for (const item of value) entries.push(canonicalKeyInner(item, seen))
          if (entries.length > 1) entries.sort()
          return `set:{${entries.join(',')}}`
        }

        if (value instanceof Map) {
          const entries: string[] = []

          for (const [k, v] of value) {
            entries.push(`${canonicalKeyInner(k, seen)}=>${canonicalKeyInner(v, seen)}`)
          }

          if (entries.length > 1) entries.sort()
          return `map:{${entries.join(',')}}`
        }

        const record = value as Record<string, unknown>
        const keys = Object.keys(record)
        if (keys.length > 1) keys.sort()
        let out = 'obj:{'

        for (let i = 0; i < keys.length; i++) {
          const k = keys[i]!
          if (i > 0) out += ','
          out += `${JSON.stringify(k)}:${canonicalKeyInner(record[k], seen)}`
        }

        return `${out}}`
      } finally {
        seen.delete(value)
      }
    }
    default:
      return `other:${String(value)}`
  }
}

function canonicalKey(value: unknown): string {
  if (sharedSeen.size > 0) sharedSeen.clear()
  return canonicalKeyInner(value, sharedSeen)
}

function sameValue(a: unknown, b: unknown): boolean {
  if (Object.is(a, b)) return true

  try {
    return canonicalKey(a) === canonicalKey(b)
  } catch {
    return false
  }
}

export function formatValue(value: unknown): string {
  if (value === null) return 'null'

  switch (typeof value) {
    case 'undefined':
      return 'undefined'
    case 'boolean':
      return value ? 'true' : 'false'
    case 'number':
      return Object.is(value, -0) ? '0' : String(value)
    case 'bigint':
      return `${value.toString()}n`
    case 'string':
      return JSON.stringify(value)
    case 'symbol':
    case 'function':
      return String(value)
    case 'object': {
      if (value instanceof Date) return `Date(${value.toISOString()})`
      if (Array.isArray(value)) return `[${value.map((item) => formatValue(item)).join(', ')}]`
      if (value instanceof Set) return `Set { ${[...value].map(formatValue).join(', ')} }`

      if (value instanceof Map) {
        const entries = [...value.entries()].map(
          ([k, v]) => `${formatValue(k)} => ${formatValue(v)}`,
        )
        return `Map { ${entries.join(', ')} }`
      }

      const record = value as Record<string, unknown>
      const keys = Object.keys(record)
      if (!keys.length) return '{}'
      return `{ ${keys.map((k) => `${k}: ${formatValue(record[k])}`).join(', ')} }`
    }
    default:
      return String(value)
  }
}

function collectDiffs(prev: unknown, next: unknown, prefix: string, out: string[]): void {
  if (sameValue(prev, next)) return

  if (isPlainObject(prev) && isPlainObject(next)) {
    const keys = new Set([...Object.keys(prev), ...Object.keys(next)])

    for (const key of keys) {
      const path = prefix ? `${prefix}.${key}` : key
      const inPrev = Object.hasOwn(prev, key)
      const inNext = Object.hasOwn(next, key)

      if (inPrev && !inNext) {
        out.push(`-${path}`)
      } else if (!inPrev && inNext) {
        out.push(`${path}: ${formatValue(next[key])}`)
      } else {
        collectDiffs(prev[key], next[key], path, out)
      }
    }

    return
  }

  if (Array.isArray(prev) && Array.isArray(next)) {
    if (next.length >= prev.length) {
      for (let i = 0; i < prev.length; i++) {
        const path = prefix ? `${prefix}[${i}]` : `[${i}]`
        collectDiffs(prev[i], next[i], path, out)
      }

      for (let i = prev.length; i < next.length; i++) {
        const path = prefix ? `${prefix}[+${i}]` : `[+${i}]`
        out.push(`${path}: ${formatValue(next[i])}`)
      }

      return
    }

    out.push(prefix ? `${prefix}: ${formatValue(next)}` : formatValue(next))
    return
  }

  if (prev instanceof Set && next instanceof Set) {
    const prevByKey = new Map<string, unknown>()
    const nextByKey = new Map<string, unknown>()

    for (const item of prev) prevByKey.set(canonicalKey(item), item)
    for (const item of next) nextByKey.set(canonicalKey(item), item)

    const parts: string[] = []

    for (const [k, v] of nextByKey) {
      if (!prevByKey.has(k)) parts.push(`+${formatValue(v)}`)
    }

    for (const [k, v] of prevByKey) {
      if (!nextByKey.has(k)) parts.push(`-${formatValue(v)}`)
    }

    if (parts.length > 0) {
      out.push(prefix ? `${prefix}: ${parts.join(' ')}` : parts.join(' '))
      return
    }
  }

  if (prev instanceof Map && next instanceof Map) {
    const prevByKey = new Map<string, [unknown, unknown]>()
    const nextByKey = new Map<string, [unknown, unknown]>()

    for (const [k, v] of prev) prevByKey.set(canonicalKey(k), [k, v])
    for (const [k, v] of next) nextByKey.set(canonicalKey(k), [k, v])

    for (const [k, [rawKey, nextVal]] of nextByKey) {
      const path = prefix ? `${prefix}[${formatValue(rawKey)}]` : `[${formatValue(rawKey)}]`
      const existing = prevByKey.get(k)

      if (!existing) {
        out.push(`${path}: ${formatValue(nextVal)}`)
      } else {
        collectDiffs(existing[1], nextVal, path, out)
      }
    }

    for (const [k, [rawKey]] of prevByKey) {
      if (!nextByKey.has(k)) {
        const path = prefix ? `${prefix}[${formatValue(rawKey)}]` : `[${formatValue(rawKey)}]`
        out.push(`-${path}`)
      }
    }

    return
  }

  if (isScalar(prev) && isScalar(next)) {
    const change = `${formatValue(prev)} -> ${formatValue(next)}`
    out.push(prefix ? `${prefix}: ${change}` : change)
    return
  }

  out.push(prefix ? `${prefix}: ${formatValue(next)}` : formatValue(next))
}

export function formatStateDiff(prev: unknown, next: unknown): string {
  if (sameValue(prev, next)) return '(no state change)'

  const diffs: string[] = []

  try {
    collectDiffs(prev, next, '', diffs)
  } catch {
    return formatValue(next)
  }

  return diffs.length > 0 ? diffs.join(', ') : formatValue(next)
}

export function formatViolation<State>(
  violation: ModelViolation<State>,
  options?: FormatViolationOptions,
): string {
  const lines: string[] = [violation.message]

  if (options?.states !== undefined && options?.transitions !== undefined) {
    lines.push(
      `  Explored ${options.states} ${options.states === 1 ? 'state' : 'states'}, ${options.transitions} ${options.transitions === 1 ? 'transition' : 'transitions'}`,
    )
  }

  if (violation.trace.length > 0) {
    lines.push('')
    lines.push('  Trace:')
    const lastTraceIndex = violation.trace.length - 1
    const fullStates = options?.fullStates === true
    const actionWidth = Math.max(
      6,
      ...violation.trace.map((t) => (t.action ?? '[init]').length),
      ...(violation.cycle ?? []).map((t) => (t.action ?? '').length),
    )

    for (let i = 0; i < violation.trace.length; i++) {
      const entry = violation.trace[i]!
      const label = (entry.action ?? '[init]').padEnd(actionWidth)
      const arrow = i === 0 ? '  ' : '-> '
      const tags: string[] = []
      if (violation.triggerIndex === i) tags.push('◄ trigger')
      if (violation.cycleStartIndex === i) tags.push('◄ cycle starts')
      if (!violation.cycle && i === lastTraceIndex) tags.push('✗')
      const suffix = tags.length ? `  ${tags.join(' ')}` : ''
      const body =
        i === 0 || fullStates
          ? formatValue(entry.state)
          : formatStateDiff(violation.trace[i - 1]!.state, entry.state)
      lines.push(`    ${i}. ${label} ${arrow}${body}${suffix}`)
    }

    if (violation.cycle && violation.cycle.length > 0 && violation.cycleStartIndex !== undefined) {
      const base = violation.trace.length

      for (let i = 0; i < violation.cycle.length; i++) {
        const entry = violation.cycle[i]!
        const label = (entry.action ?? '').padEnd(actionWidth)
        const isLast = i === violation.cycle.length - 1
        const prevState =
          i === 0 ? violation.trace[lastTraceIndex]!.state : violation.cycle[i - 1]!.state
        const body = isLast
          ? `(returns to step ${violation.cycleStartIndex})`
          : fullStates
            ? formatValue(entry.state)
            : formatStateDiff(prevState, entry.state)
        lines.push(`    ${base + i}. ${label} -> ${body}`)
      }

      lines.push(`    ↺ repeats from step ${violation.cycleStartIndex}`)
    }
  }

  return lines.join('\n')
}

const errorDetails = new WeakMap<
  ModelViolationError<unknown>,
  { report: ModelReport<unknown>; violation: ModelViolation<unknown> | undefined }
>()

export class ModelViolationError<State = unknown> extends Error {
  constructor(message: string, report: ModelReport<State>, violation?: ModelViolation<State>) {
    super(message)
    this.name = 'ModelViolation'
    errorDetails.set(this as ModelViolationError<unknown>, {
      report: report as ModelReport<unknown>,
      violation: violation as ModelViolation<unknown> | undefined,
    })
  }

  get report(): ModelReport<State> {
    return errorDetails.get(this as ModelViolationError<unknown>)!.report as ModelReport<State>
  }

  get violation(): ModelViolation<State> | undefined {
    return errorDetails.get(this as ModelViolationError<unknown>)?.violation as
      | ModelViolation<State>
      | undefined
  }
}

interface Node<State> {
  id: number
  state: State
  key: string
  mutationKey?: string
  depth: number
  parent: number
  parentAction?: string
  expanded: boolean
}

interface Edge {
  from: number
  to: number
  action: string
  label: string
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : String(error)
}

function traceTo<State>(nodes: readonly Node<State>[], targetId: number): TraceStep<State>[] {
  const reversed: TraceStep<State>[] = []
  let current = targetId

  while (current !== -1) {
    const node = nodes[current]!
    reversed.push(
      node.parentAction !== undefined
        ? { action: node.parentAction, state: node.state }
        : { state: node.state },
    )
    current = node.parent
  }

  reversed.reverse()
  return reversed
}

function tarjanScc(
  nodeIds: readonly number[],
  adjacency: ReadonlyMap<number, readonly Edge[]>,
): number[][] {
  const index = new Map<number, number>()
  const lowlink = new Map<number, number>()
  const onStack = new Set<number>()
  const tarjanStack: number[] = []
  const sccs: number[][] = []
  let nextIndex = 0

  interface Frame {
    u: number
    edgeIdx: number
    edges: readonly Edge[]
  }

  for (const start of nodeIds) {
    if (index.has(start)) continue
    const callStack: Frame[] = [{ u: start, edgeIdx: 0, edges: adjacency.get(start) ?? [] }]
    index.set(start, nextIndex)
    lowlink.set(start, nextIndex)
    nextIndex++
    tarjanStack.push(start)
    onStack.add(start)

    while (callStack.length > 0) {
      const frame = callStack[callStack.length - 1]!
      const { u, edges } = frame

      if (frame.edgeIdx < edges.length) {
        const v = edges[frame.edgeIdx++]!.to

        if (!index.has(v)) {
          index.set(v, nextIndex)
          lowlink.set(v, nextIndex)
          nextIndex++
          tarjanStack.push(v)
          onStack.add(v)
          callStack.push({ u: v, edgeIdx: 0, edges: adjacency.get(v) ?? [] })
        } else if (onStack.has(v)) {
          lowlink.set(u, Math.min(lowlink.get(u)!, index.get(v)!))
        }
      } else {
        callStack.pop()

        if (callStack.length > 0) {
          const parent = callStack[callStack.length - 1]!.u
          lowlink.set(parent, Math.min(lowlink.get(parent)!, lowlink.get(u)!))
        }

        if (lowlink.get(u) === index.get(u)) {
          const scc: number[] = []

          while (true) {
            const w = tarjanStack.pop()!
            onStack.delete(w)
            scc.push(w)
            if (w === u) break
          }

          sccs.push(scc)
        }
      }
    }
  }

  return sccs
}

function shortestPathInSet(
  from: number,
  isTarget: (nodeId: number) => boolean,
  adjacency: ReadonlyMap<number, readonly Edge[]>,
  allowed: ReadonlySet<number>,
): Edge[] | undefined {
  if (isTarget(from)) return []
  const parentEdge = new Map<number, Edge>()
  const visited = new Set<number>([from])
  const queue: number[] = [from]
  let head = 0

  while (head < queue.length) {
    const u = queue[head++]!

    for (const edge of adjacency.get(u) ?? []) {
      if (!allowed.has(edge.to) || visited.has(edge.to)) continue
      visited.add(edge.to)
      parentEdge.set(edge.to, edge)

      if (isTarget(edge.to)) {
        const path: Edge[] = []
        let cur = edge.to

        while (cur !== from) {
          const e = parentEdge.get(cur)!
          path.push(e)
          cur = e.from
        }

        path.reverse()
        return path
      }

      queue.push(edge.to)
    }
  }

  return undefined
}

function shortestNonEmptyCycle(
  entry: number,
  adjacency: ReadonlyMap<number, readonly Edge[]>,
  allowed: ReadonlySet<number>,
): Edge[] {
  let best: Edge[] | undefined

  for (const first of adjacency.get(entry) ?? []) {
    if (!allowed.has(first.to)) continue

    if (first.to === entry) return [first]

    const back = shortestPathInSet(first.to, (id) => id === entry, adjacency, allowed)
    if (!back) continue
    const candidate = [first, ...back]
    if (!best || candidate.length < best.length) best = candidate
  }

  return best ?? []
}

function checkCanReachProperty<State>(
  name: string,
  fromPred: (state: State) => boolean,
  toPred: (state: State) => boolean,
  nodes: readonly Node<State>[],
  outEdges: readonly (readonly Edge[])[],
): ModelViolation<State> | undefined {
  const triggers: number[] = []
  const targets: number[] = []

  for (const node of nodes) {
    try {
      if (fromPred(node.state)) triggers.push(node.id)
      if (toPred(node.state)) targets.push(node.id)
    } catch (error) {
      return {
        kind: 'liveness-error',
        section: 'can-reach',
        property: name,
        message: `canReach "${name}" predicate threw: ${errorMessage(error)}`,
        trace: traceTo(nodes, node.id),
      }
    }
  }

  if (triggers.length === 0) {
    return {
      kind: 'vacuous',
      section: 'can-reach',
      property: name,
      message: `canReach "${name}" is vacuous (trigger predicate never matched any reachable state)`,
      trace: [],
    }
  }

  const inNeighbors: number[][] = Array.from({ length: nodes.length }, () => [])

  for (let u = 0; u < outEdges.length; u++) {
    for (const edge of outEdges[u]!) {
      inNeighbors[edge.to]!.push(u)
    }
  }

  const canReachTarget = new Set<number>(targets)
  const queue = [...targets]
  let head = 0

  while (head < queue.length) {
    const v = queue[head++]!

    for (const u of inNeighbors[v]!) {
      if (canReachTarget.has(u)) continue
      canReachTarget.add(u)
      queue.push(u)
    }
  }

  for (const triggerId of triggers) {
    if (!canReachTarget.has(triggerId)) {
      return {
        kind: 'can-reach',
        section: 'can-reach',
        property: name,
        message: `canReach "${name}" violated (target is unreachable from this state)`,
        trace: traceTo(nodes, triggerId),
      }
    }
  }

  return undefined
}

function checkLivenessProperty<State>(
  kind: 'eventually' | 'leads-to',
  name: string,
  fromPred: (state: State) => boolean,
  toPred: (state: State) => boolean,
  nodes: readonly Node<State>[],
  outEdges: readonly (readonly Edge[])[],
  weakFair: readonly string[],
  strongFair: readonly string[],
): ModelViolation<State> | undefined {
  const satisfiesTo: boolean[] = []
  const satisfiesFrom: boolean[] = []

  for (const node of nodes) {
    try {
      satisfiesTo.push(toPred(node.state))
      satisfiesFrom.push(fromPred(node.state))
    } catch (error) {
      const label = kind === 'eventually' ? `eventually "${name}"` : `leadsTo "${name}"`
      return {
        kind: 'liveness-error',
        section: kind,
        property: name,
        message: `${label} predicate threw: ${errorMessage(error)}`,
        trace: traceTo(nodes, node.id),
      }
    }
  }

  if (kind === 'leads-to' && !satisfiesFrom.some(Boolean)) {
    return {
      kind: 'vacuous',
      section: 'leads-to',
      property: name,
      message: `leadsTo "${name}" is vacuous (trigger predicate never matched any reachable state)`,
      trace: [],
    }
  }

  const triggers: number[] = []
  const reachableAvoid = new Set<number>()
  const avoidParent = new Map<number, Edge>()
  const avoidOrigin = new Map<number, number>()
  const queue: number[] = []

  for (const node of nodes) {
    const isStart = kind === 'eventually' ? node.parent === -1 : Boolean(satisfiesFrom[node.id])

    if (!satisfiesTo[node.id] && isStart) {
      triggers.push(node.id)
      reachableAvoid.add(node.id)
      avoidOrigin.set(node.id, node.id)
      queue.push(node.id)
    }
  }

  if (triggers.length === 0) return undefined

  let head = 0
  let deadEndId: number | undefined

  while (head < queue.length) {
    const u = queue[head++]!
    const edges = outEdges[u] ?? []

    if (edges.length === 0 && deadEndId === undefined) {
      deadEndId = u
    }

    for (const edge of edges) {
      if (satisfiesTo[edge.to] || reachableAvoid.has(edge.to)) continue
      reachableAvoid.add(edge.to)
      avoidParent.set(edge.to, edge)
      avoidOrigin.set(edge.to, avoidOrigin.get(u)!)
      queue.push(edge.to)
    }
  }

  const buildAvoidTrace = (
    targetId: number,
  ): { trace: TraceStep<State>[]; triggerIndex: number } => {
    const originId = avoidOrigin.get(targetId)!
    const prefix = traceTo(nodes, originId)
    const suffix: TraceStep<State>[] = []
    let cur = targetId

    while (cur !== originId) {
      const edge = avoidParent.get(cur)!
      suffix.push({ action: edge.label, state: nodes[edge.to]!.state })
      cur = edge.from
    }

    suffix.reverse()
    const trace = [...prefix, ...suffix]

    let triggerIndex = prefix.length - 1
    let lastTo = -1

    for (let i = 0; i < trace.length; i++) {
      if (toPred(trace[i]!.state)) lastTo = i
    }

    for (let i = lastTo + 1; i < trace.length; i++) {
      if (fromPred(trace[i]!.state)) {
        triggerIndex = i
        break
      }
    }

    return { trace, triggerIndex }
  }

  if (deadEndId !== undefined) {
    const { trace, triggerIndex } = buildAvoidTrace(deadEndId)
    const label = kind === 'eventually' ? `eventually "${name}"` : `leadsTo "${name}"`
    return {
      kind,
      section: kind,
      property: name,
      message: `${label} violated (stopped in a state that never satisfied the target)`,
      trace,
      ...(kind === 'leads-to' ? { triggerIndex } : {}),
    }
  }

  const avoidAdj = new Map<number, Edge[]>()

  for (const u of reachableAvoid) {
    const edges = (outEdges[u] ?? []).filter((e) => reachableAvoid.has(e.to))
    avoidAdj.set(u, edges)
  }

  const enabledFull = new Map<number, Set<string>>()

  for (const u of reachableAvoid) {
    const enabled = new Set<string>()

    for (const edge of outEdges[u] ?? []) {
      if (edge.to !== u) enabled.add(edge.action)
    }

    enabledFull.set(u, enabled)
  }

  const worklist: number[][] = tarjanScc([...reachableAvoid], avoidAdj)

  while (worklist.length > 0) {
    const scc = worklist.pop()!
    const sccSet = new Set(scc)
    const hasInternalEdge =
      scc.length > 1 || (avoidAdj.get(scc[0]!) ?? []).some((e) => sccSet.has(e.to))
    if (!hasInternalEdge) continue

    let wfOk = true

    for (const action of weakFair) {
      const disabledSomewhere = scc.some((u) => !enabledFull.get(u)!.has(action))
      if (disabledSomewhere) continue

      const takenInside = scc.some((u) =>
        (avoidAdj.get(u) ?? []).some((e) => sccSet.has(e.to) && e.to !== u && e.action === action),
      )

      if (!takenInside) {
        wfOk = false
        break
      }
    }

    if (!wfOk) continue

    const toRemove = new Set<number>()

    for (const action of strongFair) {
      const takenInside = scc.some((u) =>
        (avoidAdj.get(u) ?? []).some((e) => sccSet.has(e.to) && e.to !== u && e.action === action),
      )
      if (takenInside) continue

      for (const u of scc) {
        if (enabledFull.get(u)!.has(action)) toRemove.add(u)
      }
    }

    if (toRemove.size > 0) {
      const remaining = scc.filter((u) => !toRemove.has(u))

      if (remaining.length > 0) {
        const remSet = new Set(remaining)
        const subAdj = new Map<number, Edge[]>()

        for (const u of remaining) {
          subAdj.set(
            u,
            (avoidAdj.get(u) ?? []).filter((e) => remSet.has(e.to)),
          )
        }

        for (const subScc of tarjanScc(remaining, subAdj)) {
          worklist.push(subScc)
        }
      }

      continue
    }

    let entry = scc[0]!
    let bestBuilt = buildAvoidTrace(entry)

    for (let i = 1; i < scc.length; i++) {
      const candidate = scc[i]!
      const built = buildAvoidTrace(candidate)

      if (built.trace.length < bestBuilt.trace.length) {
        entry = candidate
        bestBuilt = built
      }
    }

    const { trace, triggerIndex } = bestBuilt
    const cycleStartIndex = trace.length - 1

    let current = entry
    const cycleEdges: Edge[] = []
    const visitedInCycle = new Set<number>([entry])
    const takenActions = new Set<string>()

    const appendEdges = (edges: readonly Edge[]) => {
      for (const edge of edges) {
        cycleEdges.push(edge)
        visitedInCycle.add(edge.to)
        if (edge.to !== edge.from) takenActions.add(edge.action)
        current = edge.to
      }
    }

    for (const action of weakFair) {
      const alreadySatisfied =
        takenActions.has(action) ||
        [...visitedInCycle].some((u) => !enabledFull.get(u)!.has(action))
      if (alreadySatisfied) continue

      const toDisabled = shortestPathInSet(
        current,
        (u) => !enabledFull.get(u)!.has(action),
        avoidAdj,
        sccSet,
      )
      const toEdgeOrigin = shortestPathInSet(
        current,
        (u) =>
          (avoidAdj.get(u) ?? []).some(
            (e) => sccSet.has(e.to) && e.to !== u && e.action === action,
          ),
        avoidAdj,
        sccSet,
      )

      if (toDisabled && (!toEdgeOrigin || toDisabled.length <= toEdgeOrigin.length + 1)) {
        appendEdges(toDisabled)
      } else if (toEdgeOrigin) {
        appendEdges(toEdgeOrigin)
        const witnessEdge = (avoidAdj.get(current) ?? []).find(
          (e) => sccSet.has(e.to) && e.to !== current && e.action === action,
        )!
        appendEdges([witnessEdge])
      }
    }

    for (const action of strongFair) {
      const enabledInScc = scc.some((u) => enabledFull.get(u)!.has(action))
      if (!enabledInScc || takenActions.has(action)) continue

      const toEdgeOrigin = shortestPathInSet(
        current,
        (u) =>
          (avoidAdj.get(u) ?? []).some(
            (e) => sccSet.has(e.to) && e.to !== u && e.action === action,
          ),
        avoidAdj,
        sccSet,
      )

      if (toEdgeOrigin) {
        appendEdges(toEdgeOrigin)
        const witnessEdge = (avoidAdj.get(current) ?? []).find(
          (e) => sccSet.has(e.to) && e.to !== current && e.action === action,
        )!
        appendEdges([witnessEdge])
      }
    }

    if (cycleEdges.length === 0) {
      appendEdges(shortestNonEmptyCycle(entry, avoidAdj, sccSet))
    } else if (current !== entry) {
      const closePath = shortestPathInSet(current, (id) => id === entry, avoidAdj, sccSet)
      if (closePath) appendEdges(closePath)
    }

    const cycle: TraceStep<State>[] = cycleEdges.map((e) => ({
      action: e.label,
      state: nodes[e.to]!.state,
    }))
    const label = kind === 'eventually' ? `eventually "${name}"` : `leadsTo "${name}"`
    const fairnessNote =
      strongFair.length > 0 && weakFair.length > 0
        ? ' (fair cycle)'
        : strongFair.length > 0
          ? ' (strongly-fair cycle)'
          : weakFair.length > 0
            ? ' (weakly-fair cycle)'
            : ' (cycle without progress)'

    return {
      kind,
      section: kind,
      property: name,
      message: `${label} violated${fairnessNote}`,
      trace,
      ...(kind === 'leads-to' ? { triggerIndex } : {}),
      cycle,
      cycleStartIndex,
    }
  }

  return undefined
}

export function checkModel<State>(spec: ModelSpec<State>): ModelReport<State> {
  const started = performance.now()
  const maxStates = spec.maxStates ?? 10_000
  const maxDepth = spec.maxDepth ?? Number.POSITIVE_INFINITY
  const detectMutation = spec.detectMutation ?? true
  const actionNames = Object.keys(spec.actions)
  const checkDeadlocks = spec.deadlockFree ?? spec.terminal !== undefined
  const violations: ModelViolation<State>[] = []
  const notes: string[] = []

  const finalize = (
    status: 'exhaustive' | 'bounded',
    stopReason: StopReason | undefined,
    states: number,
    expandedStates: number,
    transitions: number,
    maxDepthReached: number,
    unusedActions: readonly string[],
  ): ModelReport<State> => ({
    ok: violations.length === 0,
    status,
    ...(stopReason ? { stopReason } : {}),
    states,
    expandedStates,
    transitions,
    maxDepthReached,
    durationMs: Math.round(performance.now() - started),
    unusedActions,
    violations,
    notes,
    format(options?: FormatViolationOptions) {
      if (violations.length === 0) {
        const scope =
          status === 'exhaustive'
            ? `exhaustive (${states} states, ${transitions} transitions)`
            : `bounded at ${stopReason} (${states} states, ${transitions} transitions)`
        return `Model passed: ${scope}`
      }

      return violations
        .map((v) => formatViolation(v, { states, transitions, ...options }))
        .join('\n\n')
    },
  })

  if (spec.key && spec.view) {
    violations.push({
      kind: 'config-error',
      message: 'specify either `key` or `view`, not both',
      trace: [],
    })
    return finalize('exhaustive', undefined, 0, 0, 0, 0, [])
  }

  const keyOf = spec.key
    ? spec.key
    : spec.view
      ? (state: State) => canonicalKey(spec.view!(state))
      : (state: State) => canonicalKey(state)

  const mutationKeyOf = spec.key ? spec.key : (state: State) => canonicalKey(state)

  const resolveFairList = (
    optionName: 'fair' | 'strongFair',
    raw: 'all' | readonly string[] | undefined,
  ): string[] => {
    if (raw === 'all') return [...actionNames]
    if (!raw) return []

    for (const name of raw) {
      if (!Object.hasOwn(spec.actions, name)) {
        violations.push({
          kind: 'config-error',
          message: `${optionName} action "${name}" does not exist in actions`,
          trace: [],
        })
      }
    }

    return [...raw]
  }

  const weakFair = resolveFairList('fair', spec.fair)
  const strongFair = resolveFairList('strongFair', spec.strongFair)

  if (violations.length > 0) return finalize('exhaustive', undefined, 0, 0, 0, 0, [])

  let initialItems: readonly (State | LabeledStep<State>)[]

  try {
    const rawInit = spec.init()
    initialItems = isBranch<State>(rawInit) ? rawInit.items : [rawInit]
  } catch (error) {
    violations.push({
      kind: 'init-error',
      message: `init() threw: ${errorMessage(error)}`,
      trace: [],
    })
    return finalize('exhaustive', undefined, 0, 0, 0, 0, [])
  }

  if (initialItems.length === 0) {
    violations.push({
      kind: 'empty-init',
      message: 'init() returned no initial states',
      trace: [],
    })
    return finalize('exhaustive', undefined, 0, 0, 0, 0, [])
  }

  const nodes: Node<State>[] = []
  const outEdges: Edge[][] = []
  const seen = new Map<string, number>()
  const queue: number[] = []
  const brokenInvariants = new Set<string>()
  const brokenTransitions = new Set<string>()
  const reachedTargets = new Set<string>()
  const erroredReachables = new Set<string>()
  const firedActions = new Set<string>()
  const invariantEntries = Object.entries(spec.invariants ?? {})
  const transitionEntries = Object.entries(spec.transitions ?? {})
  const reachableEntries = Object.entries(spec.reachable ?? {})
  let transitions = 0
  let expandedStates = 0
  let maxDepthReached = 0
  const bounds: { stopReason?: StopReason } = {}

  const checkStateProperties = (node: Node<State>) => {
    for (const [name, pred] of invariantEntries) {
      if (brokenInvariants.has(name)) continue

      try {
        if (!pred(node.state)) {
          brokenInvariants.add(name)
          violations.push({
            kind: 'invariant',
            section: 'invariant',
            property: name,
            message: `invariant "${name}" violated`,
            trace: traceTo(nodes, node.id),
          })
        }
      } catch (error) {
        brokenInvariants.add(name)
        violations.push({
          kind: 'invariant-error',
          section: 'invariant',
          property: name,
          message: `invariant "${name}" threw: ${errorMessage(error)}`,
          trace: traceTo(nodes, node.id),
        })
      }
    }

    for (const [name, pred] of reachableEntries) {
      if (reachedTargets.has(name) || erroredReachables.has(name)) continue

      try {
        if (pred(node.state)) reachedTargets.add(name)
      } catch (error) {
        erroredReachables.add(name)
        violations.push({
          kind: 'reachable-error',
          section: 'reachable',
          property: name,
          message: `reachable "${name}" threw: ${errorMessage(error)}`,
          trace: traceTo(nodes, node.id),
        })
      }
    }
  }

  const checkTransitionProperties = (
    fromNode: Node<State>,
    toState: State,
    action: string,
    label: string,
  ) => {
    for (const [name, pred] of transitionEntries) {
      if (brokenTransitions.has(name)) continue

      try {
        if (!pred(fromNode.state, toState, action, label)) {
          brokenTransitions.add(name)
          violations.push({
            kind: 'transition',
            section: 'transition',
            property: name,
            message: `transition "${name}" violated`,
            trace: [...traceTo(nodes, fromNode.id), { action: label, state: toState }],
          })
        }
      } catch (error) {
        brokenTransitions.add(name)
        violations.push({
          kind: 'transition-error',
          section: 'transition',
          property: name,
          message: `transition "${name}" threw: ${errorMessage(error)}`,
          trace: [...traceTo(nodes, fromNode.id), { action: label, state: toState }],
        })
      }
    }
  }

  const addState = (
    state: State,
    depth: number,
    parent: number,
    parentAction?: string,
  ):
    | { kind: 'ok'; id: number }
    | { kind: 'pruned' }
    | { kind: 'maxStates' }
    | { kind: 'error' } => {
    if (spec.constraint) {
      try {
        if (!spec.constraint(state)) {
          bounds.stopReason = bounds.stopReason ?? 'constraint'
          return { kind: 'pruned' }
        }
      } catch (error) {
        violations.push({
          kind: 'action-error',
          ...(parentAction ? { property: parentAction } : {}),
          message: `constraint threw: ${errorMessage(error)}`,
          trace: parent === -1 ? [] : traceTo(nodes, parent),
        })
        return { kind: 'error' }
      }
    }

    let key: string

    try {
      key = keyOf(state)
    } catch (error) {
      violations.push({
        kind: 'action-error',
        ...(parentAction ? { property: parentAction } : {}),
        message: `failed to hash state: ${errorMessage(error)}`,
        trace: parent === -1 ? [] : traceTo(nodes, parent),
      })
      return { kind: 'error' }
    }

    const existing = seen.get(key)
    if (existing !== undefined) return { kind: 'ok', id: existing }

    if (nodes.length >= maxStates) {
      bounds.stopReason = 'maxStates'
      return { kind: 'maxStates' }
    }

    const id = nodes.length
    let mutationKey: string | undefined

    if (detectMutation) {
      mutationKey = spec.view ? mutationKeyOf(state) : key
    }

    const node: Node<State> = {
      id,
      state,
      key,
      ...(mutationKey !== undefined ? { mutationKey } : {}),
      depth,
      parent,
      ...(parentAction !== undefined ? { parentAction } : {}),
      expanded: false,
    }
    nodes.push(node)
    outEdges.push([])
    seen.set(key, id)
    if (depth > maxDepthReached) maxDepthReached = depth
    checkStateProperties(node)

    if (depth < maxDepth) {
      queue.push(id)
    } else {
      bounds.stopReason = bounds.stopReason ?? 'maxDepth'
    }

    return { kind: 'ok', id }
  }

  for (const item of initialItems) {
    const state = isLabeledStep<State>(item) ? item.state : item
    const label = isLabeledStep<State>(item) ? `[init:${item.label}]` : undefined
    const added = addState(state, 0, -1, label)
    if (added.kind === 'maxStates') break
  }

  if (nodes.length === 0 && violations.length === 0) {
    violations.push({
      kind: 'empty-init',
      message: 'init() produced no states satisfying constraint',
      trace: [],
    })
    return finalize('bounded', bounds.stopReason, 0, 0, 0, 0, [])
  }

  let head = 0
  let foundDeadlock = false
  const erroredActions = new Set<string>()
  const mutatedActions = new Set<string>()

  while (head < queue.length && bounds.stopReason !== 'maxStates') {
    const u = queue[head++]!
    const node = nodes[u]!
    let actionStopped = false
    let hadPrunedEdge = false

    for (const actionName of actionNames) {
      const handler = spec.actions[actionName]!
      let result: ActionResult<State>

      try {
        result = handler(node.state)
      } catch (error) {
        if (!erroredActions.has(actionName)) {
          erroredActions.add(actionName)
          violations.push({
            kind: 'action-error',
            property: actionName,
            message: `action "${actionName}" threw: ${errorMessage(error)}`,
            trace: traceTo(nodes, u),
          })
        }

        continue
      }

      if (detectMutation && !mutatedActions.has(actionName) && node.mutationKey !== undefined) {
        try {
          if (mutationKeyOf(node.state) !== node.mutationKey) {
            mutatedActions.add(actionName)
            violations.push({
              kind: 'state-mutated',
              property: actionName,
              message: `action "${actionName}" mutated its input state in place`,
              trace: traceTo(nodes, u),
            })
          }
        } catch {
          mutatedActions.add(actionName)
          violations.push({
            kind: 'state-mutated',
            property: actionName,
            message: `action "${actionName}" mutated its input state in place`,
            trace: traceTo(nodes, u),
          })
        }
      }

      if (result === undefined) continue

      const outputs = isBranch<State>(result) ? result.items : [result]

      for (const item of outputs) {
        const nextState = isLabeledStep<State>(item) ? item.state : item
        const label = isLabeledStep<State>(item) ? `${actionName}(${item.label})` : actionName
        const added = addState(nextState, node.depth + 1, u, label)

        if (added.kind === 'maxStates') {
          actionStopped = true
          break
        }

        if (added.kind === 'pruned') {
          firedActions.add(actionName)
          hadPrunedEdge = true
          continue
        }

        if (added.kind !== 'ok') continue

        firedActions.add(actionName)
        checkTransitionProperties(node, nextState, actionName, label)
        outEdges[u]!.push({ from: u, to: added.id, action: actionName, label })
        transitions++
      }

      if (actionStopped) break
    }

    if (!actionStopped) {
      node.expanded = true
      expandedStates++

      if (checkDeadlocks && !foundDeadlock && !hadPrunedEdge && outEdges[u]!.length === 0) {
        const isAllowedTerminal = spec.terminal ? spec.terminal(node.state) : false

        if (!isAllowedTerminal) {
          foundDeadlock = true
          violations.push({
            kind: 'deadlock',
            message: 'deadlock: reached a non-terminal state with no enabled actions',
            trace: traceTo(nodes, u),
          })
        }
      }
    }
  }

  const exhaustive = bounds.stopReason === undefined
  const unusedActions = exhaustive ? actionNames.filter((name) => !firedActions.has(name)) : []
  const hasTemporalOrRecovery =
    Object.keys(spec.eventually ?? {}).length > 0 ||
    Object.keys(spec.leadsTo ?? {}).length > 0 ||
    Object.keys(spec.canReach ?? {}).length > 0
  const unreachedCount = reachableEntries.filter(
    ([name]) => !reachedTargets.has(name) && !erroredReachables.has(name),
  ).length

  if (unusedActions.length > 0) {
    notes.push(`unused actions (never enabled): ${unusedActions.join(', ')}`)
  }

  if (!exhaustive) {
    notes.push(
      `bounded: stopped at ${bounds.stopReason} (${nodes.length} states, ${expandedStates} expanded)`,
    )

    if (hasTemporalOrRecovery || unreachedCount > 0) {
      notes.push(
        'liveness and unreached reachability checks skipped because state space was not exhaustively explored',
      )
    }
  } else {
    for (const [name] of reachableEntries) {
      if (reachedTargets.has(name) || erroredReachables.has(name)) continue
      violations.push({
        kind: 'reachable',
        section: 'reachable',
        property: name,
        message: `reachable "${name}" violated (no reachable state satisfied the predicate)`,
        trace: [],
      })
    }

    for (const [name, { from, to }] of Object.entries(spec.canReach ?? {})) {
      const violation = checkCanReachProperty(name, from, to, nodes, outEdges)
      if (violation) violations.push(violation)
    }

    for (const [name, pred] of Object.entries(spec.eventually ?? {})) {
      const violation = checkLivenessProperty(
        'eventually',
        name,
        () => true,
        pred,
        nodes,
        outEdges,
        weakFair,
        strongFair,
      )
      if (violation) violations.push(violation)
    }

    for (const [name, { from, to }] of Object.entries(spec.leadsTo ?? {})) {
      const violation = checkLivenessProperty(
        'leads-to',
        name,
        from,
        to,
        nodes,
        outEdges,
        weakFair,
        strongFair,
      )
      if (violation) violations.push(violation)
    }
  }

  return finalize(
    exhaustive ? 'exhaustive' : 'bounded',
    bounds.stopReason,
    nodes.length,
    expandedStates,
    transitions,
    maxDepthReached,
    unusedActions,
  )
}

export function assertModel<State>(
  spec: ModelSpec<State>,
  options?: AssertModelOptions,
): ModelReport<State> {
  const report = checkModel(spec)

  if (!report.ok) {
    throw new ModelViolationError(report.format(), report, report.violations[0])
  }

  if (options?.strict && report.status === 'bounded') {
    throw new ModelViolationError(
      `Model exploration was bounded (hit ${report.stopReason} at ${report.states} states); strict mode requires exhaustive exploration`,
      report,
    )
  }

  return report
}

const vitestMod =
  typeof process !== 'undefined' && process.env['VITEST'] !== undefined
    ? await import('vitest').catch(() => undefined)
    : undefined

type VitestModifier = 'run' | 'skip' | 'only'

export interface ModelFunction {
  <State>(name: string, spec: ModelSpec<State>, options?: AssertModelOptions): void
}

export interface Model extends ModelFunction {
  skip: ModelFunction
  only: ModelFunction
}

interface AnnotatableContext {
  annotate?: (message: string) => Promise<unknown>
}

function registerVitestModel(modifier: VitestModifier): ModelFunction {
  return <State>(name: string, spec: ModelSpec<State>, options?: AssertModelOptions): void => {
    if (!vitestMod) {
      throw new Error(
        `model("${name}", ...) requires Vitest; outside Vitest, call checkModel() or assertModel()`,
      )
    }

    const { describe, test } = vitestMod
    const defineSuite =
      modifier === 'skip' ? describe.skip : modifier === 'only' ? describe.only : describe

    defineSuite(name, () => {
      let cached: ModelReport<State> | undefined
      let warned = false

      const getReport = (): ModelReport<State> => {
        if (!cached) cached = checkModel(spec)
        return cached
      }

      const annotateSummary = async (context: AnnotatableContext, report: ModelReport<State>) => {
        const summary =
          report.status === 'exhaustive'
            ? `exhaustive: ${report.states} states, ${report.transitions} transitions (${report.durationMs} ms)`
            : `bounded at ${report.stopReason}: ${report.states} states, ${report.transitions} transitions (${report.durationMs} ms)`

        if (context.annotate) {
          await context.annotate(summary)
          for (const note of report.notes) await context.annotate(note)
        }

        if (!warned) {
          if (report.status === 'bounded') {
            warned = true
            console.warn(`[pudding/model] ~ ${name}: ${summary}`)
          } else if (report.unusedActions.length > 0) {
            warned = true
            console.warn(
              `[pudding/model] ~ ${name}: unused actions: ${report.unusedActions.join(', ')}`,
            )
          }
        }
      }

      const failMessage = (message: string): never => {
        const error = new Error(message)
        error.name = 'ModelViolation'
        throw error
      }

      const failWith = (report: ModelReport<State>, violation: ModelViolation<State>): never =>
        failMessage(
          formatViolation(violation, { states: report.states, transitions: report.transitions }),
        )

      test('transitions are valid', async (context) => {
        const report = getReport()
        await annotateSummary(context as unknown as AnnotatableContext, report)

        const runtimeViolation = report.violations.find(
          (v) =>
            v.kind === 'config-error' ||
            v.kind === 'init-error' ||
            v.kind === 'empty-init' ||
            v.kind === 'action-error' ||
            v.kind === 'state-mutated',
        )

        if (runtimeViolation) failWith(report, runtimeViolation)

        if (options?.strict && report.status === 'bounded') {
          failMessage(
            `Model exploration was bounded (hit ${report.stopReason} at ${report.states} states); strict mode requires exhaustive exploration`,
          )
        }
      })

      for (const invariantName of Object.keys(spec.invariants ?? {})) {
        test(`invariant: ${invariantName}`, () => {
          const report = getReport()
          const violation = report.violations.find(
            (v) => v.section === 'invariant' && v.property === invariantName,
          )
          if (violation) failWith(report, violation)
        })
      }

      for (const transitionName of Object.keys(spec.transitions ?? {})) {
        test(`transition: ${transitionName}`, () => {
          const report = getReport()
          const violation = report.violations.find(
            (v) => v.section === 'transition' && v.property === transitionName,
          )
          if (violation) failWith(report, violation)
        })
      }

      for (const reachableName of Object.keys(spec.reachable ?? {})) {
        test(`reachable: ${reachableName}`, async (context) => {
          const report = getReport()
          const violation = report.violations.find(
            (v) => v.section === 'reachable' && v.property === reachableName,
          )
          if (violation) failWith(report, violation)

          if (report.status === 'bounded') {
            const ctx = context as unknown as AnnotatableContext
            if (ctx.annotate) await ctx.annotate('bounded exploration')
          }
        })
      }

      for (const propName of Object.keys(spec.canReach ?? {})) {
        test(`can reach: ${propName}`, async (context) => {
          const report = getReport()

          if (report.status === 'bounded') {
            const ctx = context as unknown as AnnotatableContext
            if (ctx.annotate) await ctx.annotate('skipped: state space was bounded')

            if (options?.strict) {
              failMessage(
                `canReach "${propName}" could not be verified because exploration hit ${report.stopReason}`,
              )
            }

            return
          }

          const violation = report.violations.find(
            (v) => v.section === 'can-reach' && v.property === propName,
          )
          if (violation) failWith(report, violation)
        })
      }

      const checkDeadlocks = spec.deadlockFree ?? spec.terminal !== undefined

      if (checkDeadlocks) {
        test('no deadlocks', () => {
          const report = getReport()
          const violation = report.violations.find((v) => v.kind === 'deadlock')
          if (violation) failWith(report, violation)
        })
      }

      for (const propName of Object.keys(spec.eventually ?? {})) {
        test(`eventually: ${propName}`, async (context) => {
          const report = getReport()

          if (report.status === 'bounded') {
            const ctx = context as unknown as AnnotatableContext
            if (ctx.annotate) await ctx.annotate('skipped: state space was bounded')

            if (options?.strict) {
              failMessage(
                `eventually "${propName}" could not be verified because exploration hit ${report.stopReason}`,
              )
            }

            return
          }

          const violation = report.violations.find(
            (v) => v.section === 'eventually' && v.property === propName,
          )
          if (violation) failWith(report, violation)
        })
      }

      for (const propName of Object.keys(spec.leadsTo ?? {})) {
        test(`leads to: ${propName}`, async (context) => {
          const report = getReport()

          if (report.status === 'bounded') {
            const ctx = context as unknown as AnnotatableContext
            if (ctx.annotate) await ctx.annotate('skipped: state space was bounded')

            if (options?.strict) {
              failMessage(
                `leadsTo "${propName}" could not be verified because exploration hit ${report.stopReason}`,
              )
            }

            return
          }

          const violation = report.violations.find(
            (v) => v.section === 'leads-to' && v.property === propName,
          )
          if (violation) failWith(report, violation)
        })
      }
    })
  }
}

export const model: Model = Object.assign(registerVitestModel('run'), {
  skip: registerVitestModel('skip'),
  only: registerVitestModel('only'),
})
