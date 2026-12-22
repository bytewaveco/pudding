import { formatReplayFailureImpl, runCheckImplementation } from './replay.ts'

import type { ReplayInternals } from './replay.ts'

const BRANCH = Symbol.for('pudding.model.branch')
const STEP = Symbol.for('pudding.model.step')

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
  invariants?: Record<string, (state: State) => boolean> | undefined
  transitions?: Record<string, TransitionCheck<State>> | undefined
  reachable?: Record<string, (state: State) => boolean> | undefined
  canReach?: Record<string, LeadsTo<State>> | undefined
  terminal?: ((state: State) => boolean) | undefined
  deadlockFree?: boolean | undefined
  eventually?: Record<string, (state: State) => boolean> | undefined
  leadsTo?: Record<string, LeadsTo<State>> | undefined
  fair?: 'all' | readonly string[] | undefined
  strongFair?: 'all' | readonly string[] | undefined
  constraint?: ((state: State) => boolean) | undefined
  view?: ((state: State) => unknown) | undefined
  maxStates?: number | undefined
  maxDepth?: number | undefined
  key?: ((state: State) => string) | undefined
  detectMutation?: boolean | undefined
}

export type ViolationKind =
  | 'init-error'
  | 'empty-init'
  | 'config-error'
  | 'key-error'
  | 'constraint-error'
  | 'terminal-error'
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
  | 'deadlock'
  | 'eventually'
  | 'leads-to'

export type StopReason = 'maxStates' | 'maxDepth' | 'constraint' | 'error'

export interface SkippedProperty {
  section: PropertySection
  property: string
}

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
  status: 'exhaustive' | 'bounded' | 'incomplete'
  stopReason?: StopReason
  states: number
  expandedStates: number
  transitions: number
  maxDepthReached: number
  durationMs: number
  unusedActions: readonly string[]
  skipped: readonly SkippedProperty[]
  violations: readonly ModelViolation<State>[]
  notes: readonly string[]
  format(options?: FormatViolationOptions): string
}

export interface AssertModelOptions {
  strict?: boolean | undefined
}

export interface FormatViolationOptions {
  states?: number | undefined
  transitions?: number | undefined
  fullStates?: boolean | undefined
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
  const proto = Object.getPrototypeOf(value) as unknown
  return proto === Object.prototype || proto === null
}

function isScalar(value: unknown): boolean {
  return value === null || typeof value !== 'object'
}

function shouldCheckDeadlocks<State>(spec: ModelSpec<State>): boolean {
  return spec.deadlockFree ?? spec.terminal !== undefined
}

function strictStatusMessage<State>(report: ModelReport<State>, subject?: string): string {
  const detail =
    report.status === 'incomplete'
      ? 'exploration stopped due to an error'
      : `exploration hit ${report.stopReason} at ${report.states} states`
  return subject
    ? `${subject} could not be verified because ${detail}; strict mode requires exhaustive exploration`
    : `Model exploration was ${report.status} (${detail}); strict mode requires exhaustive exploration`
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
      if (Object.is(value, -0)) return 'num:-0'
      return `num:${String(value)}`
    case 'bigint':
      return `big:${value.toString()}`
    case 'string':
      return `str:${JSON.stringify(value)}`
    case 'symbol':
      throw new Error('model state cannot contain symbols without a custom `key` or `view`')
    case 'function':
      throw new Error('model state cannot contain functions without a custom `key` or `view`')
    case 'object': {
      if (seen.has(value)) throw new Error('model state cannot contain circular references')
      seen.add(value)

      try {
        const proto = Object.getPrototypeOf(value) as unknown

        if (proto === Date.prototype && value instanceof Date) {
          return `date:${String(value.getTime())}`
        }

        if (proto === Array.prototype && Array.isArray(value)) {
          let out = 'arr:['

          for (let i = 0; i < value.length; i++) {
            if (i > 0) out += ','
            out += i in value ? canonicalKeyInner(value[i], seen) : 'hole'
          }

          return `${out}]`
        }

        if (proto === Set.prototype && value instanceof Set) {
          let out = 'set:{'
          let first = true

          for (const item of value) {
            if (!first) out += ','
            first = false
            out += canonicalKeyInner(item, seen)
          }

          return `${out}}`
        }

        if (proto === Map.prototype && value instanceof Map) {
          let out = 'map:{'
          let first = true

          for (const [k, v] of value) {
            if (!first) out += ','
            first = false
            out += `${canonicalKeyInner(k, seen)}=>${canonicalKeyInner(v, seen)}`
          }

          return `${out}}`
        }

        if (proto !== Object.prototype && proto !== null) {
          const ctorName = (value as { constructor?: { name?: string } }).constructor?.name
          const label = ctorName && ctorName !== 'Object' ? ctorName : 'non-plain object'
          throw new Error(
            `model state contains unsupported ${label}; use plain data or provide a \`key\` or \`view\` function`,
          )
        }

        if (Object.getOwnPropertySymbols(value).length > 0) {
          throw new Error(
            'model state contains symbol keys; use string keys or provide a `key` or `view` function',
          )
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

function formatValueInner(value: unknown, seen: Set<object>): string {
  if (value === null) return 'null'

  switch (typeof value) {
    case 'undefined':
      return 'undefined'
    case 'boolean':
      return value ? 'true' : 'false'
    case 'number':
      return Object.is(value, -0) ? '-0' : String(value)
    case 'bigint':
      return `${value.toString()}n`
    case 'string':
      return JSON.stringify(value)
    case 'symbol':
    case 'function':
      return String(value)
    case 'object': {
      if (seen.has(value)) return '[Circular]'
      seen.add(value)

      try {
        if (value instanceof Date) {
          return Number.isNaN(value.getTime())
            ? 'Date(Invalid Date)'
            : `Date(${value.toISOString()})`
        }

        if (Array.isArray(value)) {
          const items: string[] = []

          for (let i = 0; i < value.length; i++) {
            if (!(i in value)) {
              items.push('<empty>')
              continue
            }

            try {
              items.push(formatValueInner(value[i], seen))
            } catch {
              items.push('[unreadable]')
            }
          }

          return `[${items.join(', ')}]`
        }

        if (value instanceof Set) {
          return `Set { ${[...value].map((item) => formatValueInner(item, seen)).join(', ')} }`
        }

        if (value instanceof Map) {
          const entries = [...value.entries()].map(
            ([k, v]) => `${formatValueInner(k, seen)} => ${formatValueInner(v, seen)}`,
          )
          return `Map { ${entries.join(', ')} }`
        }

        const record = value as Record<string, unknown>
        const keys = Object.keys(record)
        if (!keys.length) return '{}'
        return `{ ${keys
          .map((k) => {
            try {
              return `${k}: ${formatValueInner(record[k], seen)}`
            } catch {
              return `${k}: [unreadable]`
            }
          })
          .join(', ')} }`
      } catch {
        return '[unprintable object]'
      } finally {
        seen.delete(value)
      }
    }
    default:
      return '[unprintable value]'
  }
}

export function formatValue(value: unknown): string {
  try {
    return formatValueInner(value, new Set<object>())
  } catch {
    return '[unprintable value]'
  }
}

function collectDiffs(
  prev: unknown,
  next: unknown,
  prefix: string,
  out: string[],
  seenPrev: Set<object>,
  seenNext: Set<object>,
): void {
  if (sameValue(prev, next)) return

  if (typeof prev === 'object' && prev !== null && typeof next === 'object' && next !== null) {
    if (seenPrev.has(prev) || seenNext.has(next)) {
      out.push(prefix ? `${prefix}: ${formatValue(next)}` : formatValue(next))
      return
    }

    seenPrev.add(prev)
    seenNext.add(next)
  }

  try {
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
          collectDiffs(prev[key], next[key], path, out, seenPrev, seenNext)
        }
      }

      return
    }

    if (Array.isArray(prev) && Array.isArray(next)) {
      if (next.length >= prev.length) {
        for (let i = 0; i < prev.length; i++) {
          const path = prefix ? `${prefix}[${i}]` : `[${i}]`
          const inPrev = i in prev
          const inNext = i in next

          if (inPrev !== inNext) {
            out.push(
              `${path}: ${inPrev ? formatValue(prev[i]) : '<empty>'} -> ${inNext ? formatValue(next[i]) : '<empty>'}`,
            )
          } else if (inPrev) {
            collectDiffs(prev[i], next[i], path, out, seenPrev, seenNext)
          }
        }

        for (let i = prev.length; i < next.length; i++) {
          const path = prefix ? `${prefix}[+${i}]` : `[+${i}]`
          out.push(`${path}: ${i in next ? formatValue(next[i]) : '<empty>'}`)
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
          collectDiffs(existing[1], nextVal, path, out, seenPrev, seenNext)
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
  } finally {
    if (typeof prev === 'object' && prev !== null) seenPrev.delete(prev)
    if (typeof next === 'object' && next !== null) seenNext.delete(next)
  }
}

export function formatStateDiff(prev: unknown, next: unknown): string {
  if (sameValue(prev, next)) return '(no state change)'

  const diffs: string[] = []

  try {
    collectDiffs(prev, next, '', diffs, new Set<object>(), new Set<object>())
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

export class ModelViolationError<State = unknown> extends Error {
  declare readonly report: ModelReport<State>
  declare readonly violation: ModelViolation<State> | undefined

  constructor(message: string, report: ModelReport<State>, violation?: ModelViolation<State>) {
    super(message)
    this.name = 'ModelViolation'
    Object.defineProperty(this, 'report', { value: report, enumerable: false })
    Object.defineProperty(this, 'violation', { value: violation, enumerable: false })
  }
}

interface MutationBaseline {
  mode: 'raw' | 'key'
  key: string
}

interface Node<State> {
  id: number
  state: State
  key: string
  mutationBaseline?: MutationBaseline
  depth: number
  parent: number
  parentEdgeId: number
  initIndex: number
  initLabel?: string
  parentAction?: string
}

interface Edge<State = unknown> {
  id: number
  from: number
  to: number
  action: string
  stepLabel?: string
  label: string
  branchIndex: number
  concreteNext?: State
}

function errorMessage(error: unknown): string {
  if (error instanceof Error) {
    try {
      return typeof error.message === 'string' ? error.message : String(error.message)
    } catch {
      return error.name || 'Error'
    }
  }

  try {
    return String(error)
  } catch {
    return formatValue(error)
  }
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

function evaluateNodePredicates<State>(
  section: 'can-reach' | 'eventually' | 'leads-to',
  label: string,
  name: string,
  fromPred: (state: State) => boolean,
  toPred: (state: State) => boolean,
  nodes: readonly Node<State>[],
):
  | { ok: true; satisfiesFrom: boolean[]; satisfiesTo: boolean[] }
  | { ok: false; violation: ModelViolation<State> } {
  const satisfiesFrom: boolean[] = []
  const satisfiesTo: boolean[] = []

  for (const node of nodes) {
    try {
      satisfiesFrom.push(fromPred(node.state))
      satisfiesTo.push(toPred(node.state))
    } catch (error) {
      return {
        ok: false,
        violation: {
          kind: 'liveness-error',
          section,
          property: name,
          message: `${label} predicate threw: ${errorMessage(error)}`,
          trace: traceTo(nodes, node.id),
        },
      }
    }
  }

  return { ok: true, satisfiesFrom, satisfiesTo }
}

function checkCanReachProperty<State>(
  name: string,
  fromPred: (state: State) => boolean,
  toPred: (state: State) => boolean,
  nodes: readonly Node<State>[],
  outEdges: readonly (readonly Edge[])[],
): ModelViolation<State> | undefined {
  const label = `canReach "${name}"`
  const evaluated = evaluateNodePredicates('can-reach', label, name, fromPred, toPred, nodes)
  if (!evaluated.ok) return evaluated.violation

  const triggers: number[] = []
  const targets: number[] = []

  for (const node of nodes) {
    if (evaluated.satisfiesFrom[node.id]) triggers.push(node.id)
    if (evaluated.satisfiesTo[node.id]) targets.push(node.id)
  }

  if (triggers.length === 0) {
    return {
      kind: 'vacuous',
      section: 'can-reach',
      property: name,
      message: `${label} is vacuous (trigger predicate never matched any reachable state)`,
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
        message: `${label} violated (target is unreachable from this state)`,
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
  const label = kind === 'eventually' ? `eventually "${name}"` : `leadsTo "${name}"`
  const evaluated = evaluateNodePredicates(kind, label, name, fromPred, toPred, nodes)
  if (!evaluated.ok) return evaluated.violation

  const { satisfiesFrom, satisfiesTo } = evaluated

  if (kind === 'leads-to' && !satisfiesFrom.some(Boolean)) {
    return {
      kind: 'vacuous',
      section: 'leads-to',
      property: name,
      message: `${label} is vacuous (trigger predicate never matched any reachable state)`,
      trace: [],
    }
  }

  const reachableAvoid = new Set<number>()
  const avoidParent = new Map<number, Edge>()
  const avoidOrigin = new Map<number, number>()
  const avoidTraceLen = new Map<number, number>()
  const queue: number[] = []

  for (const node of nodes) {
    const isStart = kind === 'eventually' ? node.parent === -1 : Boolean(satisfiesFrom[node.id])

    if (!satisfiesTo[node.id] && isStart) {
      reachableAvoid.add(node.id)
      avoidOrigin.set(node.id, node.id)
      avoidTraceLen.set(node.id, node.depth + 1)
      queue.push(node.id)
    }
  }

  if (queue.length === 0) return undefined

  let head = 0
  let deadEndId: number | undefined

  while (head < queue.length) {
    const u = queue[head++]!
    const edges = outEdges[u] ?? []

    if (edges.length === 0 && deadEndId === undefined) {
      deadEndId = u
    }

    const nextLen = avoidTraceLen.get(u)! + 1

    for (const edge of edges) {
      if (satisfiesTo[edge.to] || reachableAvoid.has(edge.to)) continue
      reachableAvoid.add(edge.to)
      avoidParent.set(edge.to, edge)
      avoidOrigin.set(edge.to, avoidOrigin.get(u)!)
      avoidTraceLen.set(edge.to, nextLen)
      queue.push(edge.to)
    }
  }

  const buildAvoidTrace = (
    targetId: number,
  ): { trace: TraceStep<State>[]; triggerIndex: number } => {
    const originId = avoidOrigin.get(targetId)!
    const prefixIds: number[] = []
    let p = originId

    while (p !== -1) {
      prefixIds.push(p)
      p = nodes[p]!.parent
    }

    prefixIds.reverse()
    const prefix = traceTo(nodes, originId)
    const suffix: TraceStep<State>[] = []
    const suffixIds: number[] = []
    let cur = targetId

    while (cur !== originId) {
      const edge = avoidParent.get(cur)!
      suffix.push({ action: edge.label, state: nodes[edge.to]!.state })
      suffixIds.push(edge.to)
      cur = edge.from
    }

    suffix.reverse()
    suffixIds.reverse()
    const trace = [...prefix, ...suffix]
    const traceIds = [...prefixIds, ...suffixIds]

    let triggerIndex = prefix.length - 1
    let lastTo = -1

    for (let i = 0; i < traceIds.length; i++) {
      if (satisfiesTo[traceIds[i]!]) lastTo = i
    }

    for (let i = lastTo + 1; i < traceIds.length; i++) {
      if (satisfiesFrom[traceIds[i]!]) {
        triggerIndex = i
        break
      }
    }

    return { trace, triggerIndex }
  }

  if (deadEndId !== undefined) {
    const { trace, triggerIndex } = buildAvoidTrace(deadEndId)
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
  const enabledFull = new Map<number, Set<string>>()

  for (const u of reachableAvoid) {
    const fullEdges = outEdges[u] ?? []
    avoidAdj.set(
      u,
      fullEdges.filter((e) => reachableAvoid.has(e.to)),
    )
    const enabled = new Set<string>()

    for (const edge of fullEdges) {
      if (edge.to !== u) enabled.add(edge.action)
    }

    enabledFull.set(u, enabled)
  }

  const internalActionEdge = (
    u: number,
    action: string,
    sccSet: ReadonlySet<number>,
  ): Edge | undefined =>
    (avoidAdj.get(u) ?? []).find((e) => sccSet.has(e.to) && e.to !== u && e.action === action)

  const worklist: number[][] = tarjanScc([...reachableAvoid], avoidAdj)

  while (worklist.length > 0) {
    const scc = worklist.pop()!
    const sccSet = new Set(scc)
    const hasInternalEdge =
      scc.length > 1 || (avoidAdj.get(scc[0]!) ?? []).some((e) => sccSet.has(e.to))
    if (!hasInternalEdge) continue

    const isTakenInScc = (action: string) =>
      scc.some((u) => internalActionEdge(u, action, sccSet) !== undefined)

    const violatesWeakFair = weakFair.some(
      (action) => scc.every((u) => enabledFull.get(u)!.has(action)) && !isTakenInScc(action),
    )
    if (violatesWeakFair) continue

    const toRemove = new Set<number>()

    for (const action of strongFair) {
      if (isTakenInScc(action)) continue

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
    let bestLen = avoidTraceLen.get(entry)!

    for (let i = 1; i < scc.length; i++) {
      const candidate = scc[i]!
      const len = avoidTraceLen.get(candidate)!

      if (len < bestLen) {
        entry = candidate
        bestLen = len
      }
    }

    const { trace, triggerIndex } = buildAvoidTrace(entry)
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

    const pathToActionOrigin = (action: string) =>
      shortestPathInSet(
        current,
        (u) => internalActionEdge(u, action, sccSet) !== undefined,
        avoidAdj,
        sccSet,
      )

    const takeAction = (action: string, toOrigin: readonly Edge[]) => {
      appendEdges(toOrigin)
      const witness = internalActionEdge(current, action, sccSet)
      if (witness) appendEdges([witness])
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
      const toOrigin = pathToActionOrigin(action)

      if (toDisabled && (!toOrigin || toDisabled.length <= toOrigin.length + 1)) {
        appendEdges(toDisabled)
      } else if (toOrigin) {
        takeAction(action, toOrigin)
      }
    }

    for (const action of strongFair) {
      if (takenActions.has(action) || !scc.some((u) => enabledFull.get(u)!.has(action))) continue
      const toOrigin = pathToActionOrigin(action)
      if (toOrigin) takeAction(action, toOrigin)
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

interface ExploreHooks<State> {
  maxStatesOverride?: number | undefined
  maxDepthOverride?: number | undefined
  onState?: (node: Node<State>, nodes: readonly Node<State>[]) => void
  onTransition?: (
    fromNode: Node<State>,
    toState: State,
    action: string,
    label: string,
    nodes: readonly Node<State>[],
  ) => void
  onExpanded?: (
    node: Node<State>,
    hadPrunedOrErroredEdge: boolean,
    outEdgeCount: number,
    nodes: readonly Node<State>[],
    recordError: (violation: ModelViolation<State>) => void,
  ) => void
  onError?: (violation: ModelViolation<State>) => void
}

interface ExploreResult<State> {
  readonly nodes: readonly Node<State>[]
  readonly edges: readonly Edge<State>[]
  readonly outEdges: readonly (readonly Edge<State>[])[]
  readonly initNodeIds: readonly number[]
  readonly actionNames: readonly string[]
  readonly weakFair: readonly string[]
  readonly strongFair: readonly string[]
  readonly collapsed: boolean
  readonly keyOf: (state: State) => string
  readonly expandedStates: number
  readonly maxDepthReached: number
  readonly stopReason?: StopReason
  readonly unusedActions: readonly string[]
  readonly errors: readonly ModelViolation<State>[]
  readonly durationMs: number
}

function exploreStateGraph<State>(
  spec: ModelSpec<State>,
  hooks?: ExploreHooks<State>,
): ExploreResult<State> {
  const started = performance.now()
  const maxStates = hooks?.maxStatesOverride ?? spec.maxStates ?? 10_000
  const maxDepth = hooks?.maxDepthOverride ?? spec.maxDepth ?? Number.POSITIVE_INFINITY
  const detectMutation = spec.detectMutation ?? true
  const actionNames = Object.keys(spec.actions)
  const collapsed = spec.key !== undefined || spec.view !== undefined
  const nodes: Node<State>[] = []
  const edges: Edge<State>[] = []
  const outEdges: Edge<State>[][] = []
  const initNodeIds: number[] = []
  const errors: ModelViolation<State>[] = []
  let expandedStates = 0
  let maxDepthReached = 0
  let unusedActions: string[] = []
  const bounds: { stopReason?: StopReason } = {}

  const recordError = (violation: ModelViolation<State>) => {
    bounds.stopReason = 'error'
    errors.push(violation)
    hooks?.onError?.(violation)
  }

  const keyOf = spec.key
    ? spec.key
    : spec.view
      ? (state: State) => canonicalKey(spec.view!(state))
      : (state: State) => canonicalKey(state)

  let weakFair: string[] = []
  let strongFair: string[] = []

  const finalize = (): ExploreResult<State> => ({
    nodes,
    edges,
    outEdges,
    initNodeIds,
    actionNames,
    weakFair,
    strongFair,
    collapsed,
    keyOf,
    expandedStates,
    maxDepthReached,
    ...(bounds.stopReason !== undefined ? { stopReason: bounds.stopReason } : {}),
    unusedActions,
    errors,
    durationMs: Math.round(performance.now() - started),
  })

  if (!Number.isInteger(maxStates) || maxStates < 1) {
    recordError({
      kind: 'config-error',
      message: `maxStates must be a positive integer, got ${String(maxStates)}`,
      trace: [],
    })
  }

  if (maxDepth !== Number.POSITIVE_INFINITY && (!Number.isInteger(maxDepth) || maxDepth < 0)) {
    recordError({
      kind: 'config-error',
      message: `maxDepth must be Infinity or a non-negative integer, got ${String(maxDepth)}`,
      trace: [],
    })
  }

  if (spec.key && spec.view) {
    recordError({
      kind: 'config-error',
      message: 'specify either `key` or `view`, not both',
      trace: [],
    })
  }

  const resolveFairList = (
    optionName: 'fair' | 'strongFair',
    raw: 'all' | readonly string[] | undefined,
  ): string[] => {
    if (raw === 'all') return [...actionNames]
    if (!raw) return []

    for (const name of raw) {
      if (!Object.hasOwn(spec.actions, name)) {
        recordError({
          kind: 'config-error',
          message: `${optionName} action "${name}" does not exist in actions`,
          trace: [],
        })
      }
    }

    return [...raw]
  }

  weakFair = resolveFairList('fair', spec.fair)
  strongFair = resolveFairList('strongFair', spec.strongFair)

  if (errors.length > 0) return finalize()

  const computeMutationBaseline = (
    state: State,
    fallbackKey: string,
  ): MutationBaseline | undefined => {
    if (!detectMutation) return undefined
    if (spec.key) return { mode: 'key', key: fallbackKey }
    if (!spec.view) return { mode: 'raw', key: fallbackKey }

    try {
      return { mode: 'raw', key: canonicalKey(state) }
    } catch {
      return { mode: 'key', key: fallbackKey }
    }
  }

  const checkMutationMatches = (state: State, baseline: MutationBaseline): boolean =>
    baseline.mode === 'raw' ? canonicalKey(state) === baseline.key : keyOf(state) === baseline.key

  let initialItems: readonly (State | LabeledStep<State>)[]

  try {
    const rawInit = spec.init()
    initialItems = isBranch<State>(rawInit) ? rawInit.items : [rawInit]
  } catch (error) {
    recordError({
      kind: 'init-error',
      message: `init() threw: ${errorMessage(error)}`,
      trace: [],
    })
    return finalize()
  }

  if (initialItems.length === 0) {
    recordError({
      kind: 'empty-init',
      message: 'init() returned no initial states',
      trace: [],
    })
    return finalize()
  }

  const seen = new Map<string, number>()
  const queue: number[] = []
  const firedActions = new Set<string>()
  const erroredActions = new Set<string>()
  let hitMaxStates = false

  const unwrapOutcome = (
    item: State | LabeledStep<State>,
    parentId: number,
    property?: string,
  ): { ok: true; state: State; stepLabel?: string } | { ok: false } => {
    const stepLabel = isLabeledStep<State>(item) ? item.label : undefined
    const state = isLabeledStep<State>(item) ? item.state : item

    if (isBranch(state) || isLabeledStep(state)) {
      recordError({
        kind: 'action-error',
        ...(property ? { property } : {}),
        message: 'nested branch() or step() inside branch() is not allowed',
        trace: parentId === -1 ? [] : traceTo(nodes, parentId),
      })
      return { ok: false }
    }

    return { ok: true, state, ...(stepLabel !== undefined ? { stepLabel } : {}) }
  }

  const addState = (
    state: State,
    depth: number,
    parent: number,
    parentEdgeId: number,
    initIndex: number,
    initLabel: string | undefined,
    parentAction: string | undefined,
  ):
    | { kind: 'ok'; id: number; isNew: boolean }
    | { kind: 'pruned' }
    | { kind: 'maxStates' }
    | { kind: 'error' } => {
    if (spec.constraint) {
      try {
        if (!spec.constraint(state)) {
          bounds.stopReason ??= 'constraint'
          return { kind: 'pruned' }
        }
      } catch (error) {
        recordError({
          kind: 'constraint-error',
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
      recordError({
        kind: 'key-error',
        ...(parentAction ? { property: parentAction } : {}),
        message: `failed to hash state: ${errorMessage(error)}`,
        trace: parent === -1 ? [] : traceTo(nodes, parent),
      })
      return { kind: 'error' }
    }

    const existing = seen.get(key)
    if (existing !== undefined) return { kind: 'ok', id: existing, isNew: false }

    if (nodes.length >= maxStates) {
      hitMaxStates = true
      bounds.stopReason ??= 'maxStates'
      return { kind: 'maxStates' }
    }

    const id = nodes.length
    const mutationBaseline = computeMutationBaseline(state, key)
    const node: Node<State> = {
      id,
      state,
      key,
      ...(mutationBaseline !== undefined ? { mutationBaseline } : {}),
      depth,
      parent,
      parentEdgeId,
      initIndex,
      ...(initLabel !== undefined ? { initLabel } : {}),
      ...(parentAction !== undefined ? { parentAction } : {}),
    }
    nodes.push(node)
    outEdges.push([])
    seen.set(key, id)
    if (depth > maxDepthReached) maxDepthReached = depth
    hooks?.onState?.(node, nodes)

    if (depth < maxDepth) {
      queue.push(id)
    } else {
      bounds.stopReason ??= 'maxDepth'
    }

    return { kind: 'ok', id, isNew: true }
  }

  let initPruned = false

  for (let i = 0; i < initialItems.length; i++) {
    const item = initialItems[i]!
    const unwrapped = unwrapOutcome(item, -1)
    if (!unwrapped.ok) continue
    const label = unwrapped.stepLabel !== undefined ? `[init:${unwrapped.stepLabel}]` : undefined
    const added = addState(unwrapped.state, 0, -1, -1, i, unwrapped.stepLabel, label)

    if (added.kind === 'ok' && added.isNew) initNodeIds.push(added.id)
    else if (added.kind === 'pruned') initPruned = true
    else if (added.kind === 'maxStates') break
  }

  if (nodes.length === 0 && errors.length === 0 && initPruned) {
    recordError({
      kind: 'empty-init',
      message: 'init() produced no states satisfying constraint',
      trace: [],
    })
    return finalize()
  }

  const checkInputMutated = (node: Node<State>, actionName: string): boolean => {
    if (!detectMutation || node.mutationBaseline === undefined) return false
    let mutated: boolean

    try {
      mutated = !checkMutationMatches(node.state, node.mutationBaseline)
    } catch {
      mutated = true
    }

    if (!mutated) return false

    recordError({
      kind: 'state-mutated',
      property: actionName,
      message: `action "${actionName}" mutated its input state in place`,
      trace: traceTo(nodes, node.id),
    })
    return true
  }

  let head = 0

  while (head < queue.length && !hitMaxStates) {
    const u = queue[head++]!
    const node = nodes[u]!
    let actionStopped = false
    let hadPrunedOrErroredEdge = false

    for (const actionName of actionNames) {
      const handler = spec.actions[actionName]!
      let result: ActionResult<State>

      try {
        result = handler(node.state)
      } catch (error) {
        hadPrunedOrErroredEdge = true

        if (!erroredActions.has(actionName)) {
          erroredActions.add(actionName)
          recordError({
            kind: 'action-error',
            property: actionName,
            message: `action "${actionName}" threw: ${errorMessage(error)}`,
            trace: traceTo(nodes, u),
          })
        }

        if (checkInputMutated(node, actionName)) return finalize()
        continue
      }

      if (checkInputMutated(node, actionName)) return finalize()
      if (result === undefined) continue

      const outputs = isBranch<State>(result) ? result.items : [result]

      for (let branchIndex = 0; branchIndex < outputs.length; branchIndex++) {
        const item = outputs[branchIndex]!
        const unwrapped = unwrapOutcome(item, u, actionName)

        if (!unwrapped.ok) {
          hadPrunedOrErroredEdge = true
          continue
        }

        const label =
          unwrapped.stepLabel !== undefined ? `${actionName}(${unwrapped.stepLabel})` : actionName
        const nextEdgeId = edges.length
        const added = addState(unwrapped.state, node.depth + 1, u, nextEdgeId, -1, undefined, label)

        if (added.kind === 'maxStates') {
          actionStopped = true
          break
        }

        if (added.kind === 'pruned') {
          firedActions.add(actionName)
          hadPrunedOrErroredEdge = true
          continue
        }

        if (added.kind !== 'ok') {
          hadPrunedOrErroredEdge = true
          continue
        }

        firedActions.add(actionName)
        hooks?.onTransition?.(node, unwrapped.state, actionName, label, nodes)
        const edge: Edge<State> = {
          id: nextEdgeId,
          from: u,
          to: added.id,
          action: actionName,
          ...(unwrapped.stepLabel !== undefined ? { stepLabel: unwrapped.stepLabel } : {}),
          label,
          branchIndex,
          ...(collapsed && !added.isNew ? { concreteNext: unwrapped.state } : {}),
        }
        edges.push(edge)
        outEdges[u]!.push(edge)
      }

      if (actionStopped) break
    }

    if (!actionStopped) {
      expandedStates++
      hooks?.onExpanded?.(node, hadPrunedOrErroredEdge, outEdges[u]!.length, nodes, recordError)
    }
  }

  if (bounds.stopReason === undefined) {
    unusedActions = actionNames.filter((name) => !firedActions.has(name))
  }

  return finalize()
}

export function checkModel<State>(spec: ModelSpec<State>): ModelReport<State> {
  const started = performance.now()
  const checkDeadlocks = shouldCheckDeadlocks(spec)
  const violations: ModelViolation<State>[] = []
  const notes: string[] = []
  const skipped: SkippedProperty[] = []
  const brokenInvariants = new Set<string>()
  const reachedTargets = new Set<string>()
  const erroredReachables = new Set<string>()
  const brokenTransitions = new Set<string>()
  const invariantEntries = Object.entries(spec.invariants ?? {})
  const transitionEntries = Object.entries(spec.transitions ?? {})
  const reachableEntries = Object.entries(spec.reachable ?? {})
  let foundDeadlock = false
  let terminalErrored = false

  const explored = exploreStateGraph(spec, {
    onError: (violation) => {
      violations.push(violation)
    },
    onState: (node, nodes) => {
      for (const [name, pred] of invariantEntries) {
        if (brokenInvariants.has(name)) continue
        let passed = false
        let threw: unknown

        try {
          passed = pred(node.state)
        } catch (error) {
          threw = error
        }

        if (threw !== undefined || !passed) {
          brokenInvariants.add(name)
          violations.push({
            kind: threw !== undefined ? 'invariant-error' : 'invariant',
            section: 'invariant',
            property: name,
            message:
              threw !== undefined
                ? `invariant "${name}" threw: ${errorMessage(threw)}`
                : `invariant "${name}" violated`,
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
    },
    onTransition: (fromNode, toState, action, label, nodes) => {
      for (const [name, pred] of transitionEntries) {
        if (brokenTransitions.has(name)) continue
        let passed = false
        let threw: unknown

        try {
          passed = pred(fromNode.state, toState, action, label)
        } catch (error) {
          threw = error
        }

        if (threw !== undefined || !passed) {
          brokenTransitions.add(name)
          violations.push({
            kind: threw !== undefined ? 'transition-error' : 'transition',
            section: 'transition',
            property: name,
            message:
              threw !== undefined
                ? `transition "${name}" threw: ${errorMessage(threw)}`
                : `transition "${name}" violated`,
            trace: [...traceTo(nodes, fromNode.id), { action: label, state: toState }],
          })
        }
      }
    },
    onExpanded: (node, hadPrunedOrErroredEdge, outEdgeCount, nodes, recordError) => {
      if (
        !checkDeadlocks ||
        foundDeadlock ||
        terminalErrored ||
        hadPrunedOrErroredEdge ||
        outEdgeCount !== 0
      ) {
        return
      }

      let isAllowedTerminal = false

      if (spec.terminal) {
        try {
          isAllowedTerminal = spec.terminal(node.state)
        } catch (error) {
          terminalErrored = true
          recordError({
            kind: 'terminal-error',
            message: `terminal() threw: ${errorMessage(error)}`,
            trace: traceTo(nodes, node.id),
          })
          return
        }
      }

      if (!isAllowedTerminal) {
        foundDeadlock = true
        violations.push({
          kind: 'deadlock',
          message: 'deadlock: reached a non-terminal state with no enabled actions',
          trace: traceTo(nodes, node.id),
        })
      }
    },
  })

  const { nodes, edges, outEdges, expandedStates, maxDepthReached, weakFair, strongFair } = explored
  const transitions = edges.length
  const stopReason = explored.stopReason
  const exhaustive = stopReason === undefined

  if (exhaustive) {
    if (explored.unusedActions.length > 0) {
      notes.push(`unused actions (never enabled): ${explored.unusedActions.join(', ')}`)
    }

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
  } else {
    if (transitions === 0) {
      for (const [name] of transitionEntries) {
        if (!brokenTransitions.has(name)) {
          skipped.push({ section: 'transition', property: name })
        }
      }
    }

    if (checkDeadlocks && expandedStates === 0) {
      skipped.push({ section: 'deadlock', property: 'no deadlocks' })
    }

    for (const [name] of reachableEntries) {
      if (!reachedTargets.has(name) && !erroredReachables.has(name)) {
        skipped.push({ section: 'reachable', property: name })
      }
    }

    for (const name of Object.keys(spec.canReach ?? {})) {
      skipped.push({ section: 'can-reach', property: name })
    }

    for (const name of Object.keys(spec.eventually ?? {})) {
      skipped.push({ section: 'eventually', property: name })
    }

    for (const name of Object.keys(spec.leadsTo ?? {})) {
      skipped.push({ section: 'leads-to', property: name })
    }

    notes.push(
      stopReason === 'error'
        ? `incomplete: exploration stopped due to an error (${nodes.length} states, ${expandedStates} expanded)`
        : `bounded: stopped at ${stopReason} (${nodes.length} states, ${expandedStates} expanded)`,
    )

    if (skipped.length > 0) {
      notes.push(
        `skipped ${skipped.length} property ${skipped.length === 1 ? 'check' : 'checks'} requiring exhaustive exploration`,
      )
    }
  }

  const status: ModelReport<State>['status'] =
    stopReason === undefined ? 'exhaustive' : stopReason === 'error' ? 'incomplete' : 'bounded'
  const states = nodes.length

  return {
    ok: violations.length === 0,
    status,
    ...(stopReason ? { stopReason } : {}),
    states,
    expandedStates,
    transitions,
    maxDepthReached,
    durationMs: Math.round(performance.now() - started),
    unusedActions: explored.unusedActions,
    skipped,
    violations,
    notes,
    format(options?: FormatViolationOptions) {
      if (violations.length === 0) {
        const scope =
          status === 'exhaustive'
            ? `exhaustive (${states} states, ${transitions} transitions)`
            : `${status} at ${stopReason} (${states} states, ${transitions} transitions)`
        return `Model passed: ${scope}`
      }

      return violations
        .map((v) => formatViolation(v, { states, transitions, ...options }))
        .join('\n\n')
    },
  }
}

export function assertModel<State>(
  spec: ModelSpec<State>,
  options?: AssertModelOptions,
): ModelReport<State> {
  const report = checkModel(spec)

  if (!report.ok) {
    throw new ModelViolationError(report.format(), report, report.violations[0])
  }

  if (options?.strict && report.status !== 'exhaustive') {
    throw new ModelViolationError(strictStatusMessage(report), report)
  }

  return report
}

const isVitest =
  (typeof process !== 'undefined' && process.env['VITEST'] !== undefined) ||
  '__vitest_worker__' in globalThis

const vitestMod = isVitest ? await import('vitest').catch(() => undefined) : undefined

type VitestModifier = 'run' | 'skip' | 'only'

export interface ModelFunction {
  <State>(name: string, spec: ModelSpec<State>, options?: AssertModelOptions): void
}

export interface Model extends ModelFunction {
  skip: ModelFunction
  only: ModelFunction
}

interface VitestTaskContext {
  annotate?: (message: string) => Promise<unknown>
  skip?: (note?: string) => void
}

const EXPLORATION_ERROR_KINDS = new Set<ViolationKind>([
  'config-error',
  'init-error',
  'empty-init',
  'key-error',
  'constraint-error',
  'terminal-error',
  'action-error',
  'state-mutated',
])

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

      const getReport = (): ModelReport<State> => {
        if (!cached) cached = checkModel(spec)
        return cached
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

      test('explores without errors', async (context) => {
        const report = getReport()
        const ctx = context as unknown as VitestTaskContext
        const summary =
          report.status === 'exhaustive'
            ? `exhaustive: ${report.states} states, ${report.transitions} transitions (${report.durationMs} ms)`
            : `${report.status} at ${report.stopReason}: ${report.states} states, ${report.transitions} transitions (${report.durationMs} ms)`

        if (ctx.annotate) {
          await ctx.annotate(summary)
          for (const note of report.notes) await ctx.annotate(note)
        }

        if (report.status === 'bounded') {
          console.warn(`[pudding/model] ~ ${name}: ${summary}`)
        } else if (report.unusedActions.length > 0) {
          console.warn(
            `[pudding/model] ~ ${name}: unused actions: ${report.unusedActions.join(', ')}`,
          )
        }

        const runtimeViolation = report.violations.find((v) => EXPLORATION_ERROR_KINDS.has(v.kind))
        if (runtimeViolation) failWith(report, runtimeViolation)

        if (options?.strict && report.status !== 'exhaustive') {
          failMessage(strictStatusMessage(report))
        }
      })

      const sectionSpecs: readonly {
        section: PropertySection
        prefix: string
        entries: Record<string, unknown> | undefined
      }[] = [
        { section: 'invariant', prefix: 'invariant', entries: spec.invariants },
        { section: 'transition', prefix: 'transition', entries: spec.transitions },
        { section: 'reachable', prefix: 'reachable', entries: spec.reachable },
        { section: 'can-reach', prefix: 'can reach', entries: spec.canReach },
        { section: 'eventually', prefix: 'eventually', entries: spec.eventually },
        { section: 'leads-to', prefix: 'leads to', entries: spec.leadsTo },
      ]

      const handleIncompleteOrSkipped = async (
        context: VitestTaskContext,
        report: ModelReport<State>,
        subject: string,
        wasSkipped: boolean,
      ): Promise<void> => {
        if (options?.strict && report.status !== 'exhaustive') {
          failMessage(strictStatusMessage(report, subject))
        }

        if (!wasSkipped && report.status !== 'incomplete') return

        const reason =
          report.status === 'incomplete'
            ? 'skipped: exploration stopped due to an error'
            : `skipped: state space was bounded (${report.stopReason})`

        if (context.skip) {
          context.skip(reason)
          return
        }

        if (context.annotate) await context.annotate(reason)
      }

      for (const { section, prefix, entries } of sectionSpecs) {
        for (const propName of Object.keys(entries ?? {})) {
          test(`${prefix}: ${propName}`, async (context) => {
            const report = getReport()
            const violation = report.violations.find(
              (v) => v.section === section && v.property === propName,
            )
            if (violation) failWith(report, violation)

            const wasSkipped = report.skipped.some(
              (s) => s.section === section && s.property === propName,
            )
            await handleIncompleteOrSkipped(
              context as unknown as VitestTaskContext,
              report,
              `${prefix} "${propName}"`,
              wasSkipped,
            )
          })
        }
      }

      if (shouldCheckDeadlocks(spec)) {
        test('no deadlocks', async (context) => {
          const report = getReport()
          const violation = report.violations.find((v) => v.kind === 'deadlock')
          if (violation) failWith(report, violation)
          const wasSkipped = report.skipped.some((s) => s.section === 'deadlock')
          await handleIncompleteOrSkipped(
            context as unknown as VitestTaskContext,
            report,
            'deadlock check',
            wasSkipped,
          )
        })
      }
    })
  }
}

export const model: Model = Object.assign(registerVitestModel('run'), {
  skip: registerVitestModel('skip'),
  only: registerVitestModel('only'),
})

export interface ReplayInitContext<State> {
  readonly initIndex: number
  readonly initLabel?: string
  readonly label?: string
  readonly state: State
}

export interface ReplayStepContext<State> {
  readonly stepIndex: number
  readonly action: string
  readonly stepLabel?: string
  readonly label: string
  readonly branchIndex: number
  readonly prev: State
  readonly next: State
}

export interface ReplayObserveContext<State> {
  readonly stepIndex: number
  readonly expected: State
  readonly action?: string
  readonly stepLabel?: string
  readonly label?: string
}

export interface DirectImplementationAdapter<State, Impl> {
  create: (initialState: State, context: ReplayInitContext<State>) => Impl | Promise<Impl>
  execute: (impl: Impl, step: ReplayStepContext<State>) => void | Promise<void>
  observe: (impl: Impl, context: ReplayObserveContext<State>) => State | Promise<State>
  project?: undefined
  equals?: ((expected: State, observed: State) => boolean) | undefined
  dispose?: ((impl: Impl) => void | Promise<void>) | undefined
}

export interface ProjectedImplementationAdapter<State, Impl, Observed> {
  create: (initialState: State, context: ReplayInitContext<State>) => Impl | Promise<Impl>
  execute: (impl: Impl, step: ReplayStepContext<State>) => void | Promise<void>
  observe: (impl: Impl, context: ReplayObserveContext<State>) => Observed | Promise<Observed>
  project: (state: State) => Observed
  equals?: ((expected: Observed, observed: Observed) => boolean) | undefined
  dispose?: ((impl: Impl) => void | Promise<void>) | undefined
}

export type ImplementationAdapter<State, Impl, Observed = State> =
  | DirectImplementationAdapter<State, Impl>
  | ProjectedImplementationAdapter<State, Impl, Observed>

export interface CheckImplementationOptions {
  maxHistories?: number | undefined
  maxSteps?: number | undefined
  maxHistoryLength?: number | undefined
  maxStates?: number | undefined
  maxDepth?: number | undefined
  extraHistories?: number | undefined
  seed?: number | undefined
  shrink?: boolean | undefined
  maxShrinkAttempts?: number | undefined
  stopOnFailure?: boolean | undefined
}

export interface AssertImplementationOptions extends CheckImplementationOptions {
  strict?: boolean | undefined
}

export type ReplayFailureKind =
  | 'create-error'
  | 'execute-error'
  | 'observe-error'
  | 'project-error'
  | 'equals-error'
  | 'dispose-error'
  | 'state-mismatch'

export type ReplayStopReason =
  | 'maxHistories'
  | 'maxSteps'
  | 'maxHistoryLength'
  | 'failure'
  | 'model-incomplete'
  | 'config-error'

export interface ReplayTraceStep<State, Observed = State> {
  readonly stepIndex: number
  readonly action?: string
  readonly stepLabel?: string
  readonly label?: string
  readonly branchIndex?: number
  readonly modelState: State
  readonly expected?: Observed
  readonly observed?: Observed
}

export interface ReplayShrinkInfo {
  readonly attempted: boolean
  readonly shrunk: boolean
  readonly originalLength: number
  readonly shrunkLength: number
  readonly attempts: number
  readonly hitLimit: boolean
}

export interface ReplayFailure<State, Observed = State> {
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
  readonly history: readonly ReplayTraceStep<State, Observed>[]
  readonly shrink: ReplayShrinkInfo
}

export interface ReplayModelSummary {
  readonly status: 'exhaustive' | 'bounded' | 'incomplete'
  readonly stopReason?: StopReason
  readonly states: number
  readonly expandedStates: number
  readonly transitions: number
  readonly initStates: number
  readonly maxDepthReached: number
  readonly durationMs: number
  readonly collapsed: boolean
  readonly unusedActions: readonly string[]
}

export interface ReplayCoverage {
  readonly histories: number
  readonly shortestHistories: number
  readonly extraHistories: number
  readonly steps: number
  readonly maxHistoryLengthReached: number
  readonly initStates: number
  readonly totalModelInitStates: number
  readonly states: number
  readonly totalModelStates: number
  readonly transitions: number
  readonly totalModelTransitions: number
  readonly actions: readonly string[]
  readonly uncoveredActions: readonly string[]
  readonly totalActions: number
}

export interface ReplayStatusSummary {
  readonly status: 'complete' | 'bounded' | 'stopped' | 'incomplete'
  readonly stopReason?: ReplayStopReason
  readonly durationMs: number
}

export interface FormatReplayOptions {
  fullStates?: boolean | undefined
}

export interface ImplementationReport<State, Observed = State> {
  readonly ok: boolean
  readonly model: ReplayModelSummary
  readonly replay: ReplayStatusSummary
  readonly coverage: ReplayCoverage
  readonly modelErrors: readonly ModelViolation<State>[]
  readonly failures: readonly ReplayFailure<State, Observed>[]
  readonly notes: readonly string[]
  format(options?: FormatReplayOptions): string
}

export class ImplementationViolationError<State = unknown, Observed = State> extends Error {
  declare readonly report: ImplementationReport<State, Observed>
  declare readonly failure: ReplayFailure<State, Observed> | undefined

  constructor(
    message: string,
    report: ImplementationReport<State, Observed>,
    failure?: ReplayFailure<State, Observed>,
  ) {
    super(message)
    this.name = 'ImplementationViolation'
    Object.defineProperty(this, 'report', { value: report, enumerable: false })
    Object.defineProperty(this, 'failure', { value: failure, enumerable: false })
  }
}

const replayInternals: ReplayInternals = {
  isBranch,
  isLabeledStep,
  isPlainObject,
  canonicalKey,
  sameValue,
  formatValue,
  formatStateDiff,
  errorMessage,
  exploreStateGraph: (spec, maxStatesOverride, maxDepthOverride) =>
    exploreStateGraph(spec, { maxStatesOverride, maxDepthOverride }),
}

export function formatReplayFailure<State, Observed = State>(
  failure: ReplayFailure<State, Observed>,
  options?: FormatReplayOptions,
): string {
  return formatReplayFailureImpl(failure, replayInternals, options)
}

export function checkImplementation<State, Impl>(
  spec: ModelSpec<State>,
  adapter: DirectImplementationAdapter<State, Impl>,
  options?: CheckImplementationOptions,
): Promise<ImplementationReport<State, State>>
export function checkImplementation<State, Impl, Observed>(
  spec: ModelSpec<State>,
  adapter: ProjectedImplementationAdapter<State, Impl, Observed>,
  options?: CheckImplementationOptions,
): Promise<ImplementationReport<State, Observed>>
export function checkImplementation<State, Impl, Observed = State>(
  spec: ModelSpec<State>,
  adapter: ImplementationAdapter<State, Impl, Observed>,
  options?: CheckImplementationOptions,
): Promise<ImplementationReport<State, Observed>> {
  return runCheckImplementation(spec, adapter, options, replayInternals)
}

function strictImplementationMessage<State, Observed>(
  report: ImplementationReport<State, Observed>,
): string {
  const parts: string[] = []

  if (report.model.status !== 'exhaustive') {
    const detail =
      report.model.status === 'incomplete'
        ? 'model exploration stopped due to an error'
        : `model exploration hit ${report.model.stopReason} at ${report.model.states} states`
    parts.push(detail)
  }

  if (report.replay.status !== 'complete') {
    parts.push(
      `concrete replay was ${report.replay.status} (${report.replay.stopReason}) covering ${report.coverage.states}/${report.coverage.totalModelStates} states and ${report.coverage.transitions}/${report.coverage.totalModelTransitions} transitions`,
    )
  }

  return `Implementation check did not achieve full coverage (${parts.join('; ')}); strict mode requires both exhaustive model exploration and complete replay coverage`
}

export async function assertImplementation<State, Impl>(
  spec: ModelSpec<State>,
  adapter: DirectImplementationAdapter<State, Impl>,
  options?: AssertImplementationOptions,
): Promise<ImplementationReport<State, State>>
export async function assertImplementation<State, Impl, Observed>(
  spec: ModelSpec<State>,
  adapter: ProjectedImplementationAdapter<State, Impl, Observed>,
  options?: AssertImplementationOptions,
): Promise<ImplementationReport<State, Observed>>
export async function assertImplementation<State, Impl, Observed = State>(
  spec: ModelSpec<State>,
  adapter: ImplementationAdapter<State, Impl, Observed>,
  options?: AssertImplementationOptions,
): Promise<ImplementationReport<State, Observed>> {
  const report = await runCheckImplementation(spec, adapter, options, replayInternals)

  if (!report.ok) {
    throw new ImplementationViolationError(report.format(), report, report.failures[0])
  }

  if (
    options?.strict &&
    (report.model.status !== 'exhaustive' || report.replay.status !== 'complete')
  ) {
    throw new ImplementationViolationError(strictImplementationMessage(report), report)
  }

  return report
}
