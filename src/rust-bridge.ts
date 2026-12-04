import { spawn } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, join } from 'node:path'
import { createInterface } from 'node:readline'
import { fileURLToPath } from 'node:url'

import { TooLarge } from './lean.ts'

import type { Binder, Expr, FnDef, Scalar } from './ir.ts'
import type { Check, LeanOutcome } from './lean.ts'
import type { ChildProcessWithoutNullStreams } from 'node:child_process'

export function useRustBackend(): boolean {
  return process.env['PUDDING_BACKEND'] === 'rust'
}

interface NapiAddon {
  callRpcSync(requestJson: string): string
  callRpcAsync(requestJson: string): Promise<string>
}

let cachedAddon: NapiAddon | null | undefined

function loadNapiAddon(): NapiAddon | undefined {
  if (cachedAddon !== undefined) return cachedAddon ?? undefined

  if (process.env['PUDDING_RUST_TRANSPORT'] === 'rpc') {
    cachedAddon = null
    return undefined
  }

  const explicit = process.env['PUDDING_NAPI_ADDON']

  if (explicit) {
    if (!existsSync(explicit)) {
      throw new Error(`PUDDING_NAPI_ADDON not found at ${explicit}`)
    }

    const mod = { exports: {} as NapiAddon }
    process.dlopen(mod, explicit)

    if (
      typeof mod.exports.callRpcSync !== 'function' ||
      typeof mod.exports.callRpcAsync !== 'function'
    ) {
      throw new Error(
        `PUDDING_NAPI_ADDON at ${explicit} does not export callRpcSync and callRpcAsync`,
      )
    }

    cachedAddon = mod.exports
    return cachedAddon
  }

  const here = dirname(fileURLToPath(import.meta.url))
  const repoRoot = dirname(here)
  const libName =
    process.platform === 'darwin'
      ? 'libpudding_napi.dylib'
      : process.platform === 'win32'
        ? 'pudding_napi.dll'
        : 'libpudding_napi.so'
  const candidates: string[] = []

  try {
    const pkg = JSON.parse(readFileSync(join(repoRoot, 'package.json'), 'utf8')) as {
      name?: string
    }

    if (pkg.name) {
      const resolved = createRequire(import.meta.url).resolve(
        `${pkg.name}-core-${process.platform}-${process.arch}/pudding_napi.node`,
      )
      candidates.push(resolved)
    }
  } catch {}

  candidates.push(
    join(repoRoot, 'target', 'release', 'pudding_napi.node'),
    join(repoRoot, 'target', 'release', libName),
    join(repoRoot, 'target', 'debug', 'pudding_napi.node'),
    join(repoRoot, 'target', 'debug', libName),
  )

  for (const path of candidates) {
    if (!existsSync(path)) continue

    try {
      const mod = { exports: {} as NapiAddon }
      process.dlopen(mod, path)

      if (
        typeof mod.exports.callRpcSync === 'function' &&
        typeof mod.exports.callRpcAsync === 'function'
      ) {
        cachedAddon = mod.exports
        return cachedAddon
      }
    } catch {
      continue
    }
  }

  cachedAddon = null
  return undefined
}

export function rustTransport(): 'napi' | 'rpc' {
  return loadNapiAddon() ? 'napi' : 'rpc'
}

interface WireScalar {
  k: 'bool' | 'int' | 'str' | 'list'
  v: boolean | string | WireScalar[]
}

interface WireNodeVar {
  t: 'var'
  ty: string
  name: string
}

interface WireNodeLit {
  t: 'lit'
  ty: string
  value: WireScalar
}

interface WireNodeOp {
  t: 'op'
  ty: string
  op: string
  args: number[]
  param?: string
  acc?: string
  fn?: string
}

type WireNode = WireNodeVar | WireNodeLit | WireNodeOp

interface WireFnDef {
  name: string
  params: { name: string; ty: string; num: boolean }[]
  ret_ty: string
  ret_num: boolean
  body: number
  measure: string
}

interface WireBinder {
  name: string
  label: string
  ty: string
  domain?: WireScalar[]
  num: boolean
  range?: [string, string]
}

function encodeScalar(value: Scalar): WireScalar {
  if (typeof value === 'boolean') return { k: 'bool', v: value }
  if (typeof value === 'bigint') return { k: 'int', v: value.toString() }
  if (typeof value === 'string') return { k: 'str', v: value }
  return { k: 'list', v: value.map(encodeScalar) }
}

function decodeScalar(value: WireScalar): Scalar {
  if (value.k === 'bool') return value.v as boolean
  if (value.k === 'int') return BigInt(value.v as string)
  if (value.k === 'str') return value.v as string
  return (value.v as WireScalar[]).map(decodeScalar)
}

function encodeBinder(b: Binder): WireBinder {
  return {
    name: b.name,
    label: b.label,
    ty: b.ty,
    ...(b.domain ? { domain: b.domain.map(encodeScalar) } : {}),
    num: Boolean(b.num),
    ...(b.range ? { range: [b.range[0].toString(), b.range[1].toString()] } : {}),
  }
}

class GraphBuilder {
  nodes: WireNode[] = []
  private idOf = new Map<Expr, number>()

  add(root: Expr): number {
    const existing = this.idOf.get(root)
    if (existing !== undefined) return existing
    const stack: [Expr, boolean][] = [[root, false]]

    while (stack.length) {
      const [e, expanded] = stack.pop()!
      if (this.idOf.has(e)) continue

      if (e.t === 'var') {
        const id = this.nodes.length
        this.nodes.push({ t: 'var', ty: e.ty, name: e.name })
        this.idOf.set(e, id)
        continue
      }

      if (e.t === 'lit') {
        const id = this.nodes.length
        this.nodes.push({ t: 'lit', ty: e.ty, value: encodeScalar(e.value) })
        this.idOf.set(e, id)
        continue
      }

      if (expanded) {
        const id = this.nodes.length
        this.nodes.push({
          t: 'op',
          ty: e.ty,
          op: e.op,
          args: e.args.map((a) => this.idOf.get(a)!),
          ...(e.param !== undefined ? { param: e.param } : {}),
          ...(e.acc !== undefined ? { acc: e.acc } : {}),
          ...(e.fn !== undefined ? { fn: e.fn } : {}),
        })
        this.idOf.set(e, id)
      } else {
        stack.push([e, true])

        for (let i = e.args.length - 1; i >= 0; i--) {
          const arg = e.args[i]!
          if (!this.idOf.has(arg)) stack.push([arg, false])
        }
      }
    }

    return this.idOf.get(root)!
  }

  addDefs(defs?: readonly FnDef[]): WireFnDef[] {
    if (!defs?.length) return []
    return defs.map((d) => ({
      name: d.name,
      params: d.params.map((p) => ({ name: p.name, ty: p.ty, num: Boolean(p.num) })),
      ret_ty: d.retTy,
      ret_num: Boolean(d.retNum),
      body: this.add(d.body),
      measure: d.measure,
    }))
  }
}

function locateRustCore(): string {
  const explicit = process.env['PUDDING_RUST_CORE']
  if (explicit && existsSync(explicit)) return explicit
  const here = dirname(fileURLToPath(import.meta.url))
  const repoRoot = dirname(here)
  const exe = process.platform === 'win32' ? 'cargo-pudding.exe' : 'cargo-pudding'

  for (const profile of ['release', 'debug']) {
    const candidate = join(repoRoot, 'target', profile, exe)
    if (existsSync(candidate)) return candidate
  }

  return exe
}

interface PendingRpc {
  resolve: (value: unknown) => void
  reject: (err: Error) => void
}

class RpcWorker {
  private child: ChildProcessWithoutNullStreams
  private queue: PendingRpc[] = []
  private closed = false

  private setRef(active: boolean) {
    if (active) this.child.ref()
    else this.child.unref()

    for (const stream of [this.child.stdout, this.child.stderr, this.child.stdin]) {
      const handle = stream as unknown as { ref?: () => void; unref?: () => void }

      if (active) handle.ref?.()
      else handle.unref?.()
    }
  }

  constructor(bin: string) {
    this.child = spawn(bin, ['--rpc'], { stdio: ['pipe', 'pipe', 'pipe'] })
    this.setRef(false)
    let stderrTail = ''
    this.child.stderr.on('data', (chunk: Buffer) => {
      stderrTail += chunk.toString('utf8')
      if (stderrTail.length > 2000) stderrTail = stderrTail.slice(-2000)
    })
    this.child.stdin.on('error', () => {})

    const onExit = () => {
      if (!this.closed) this.child.kill()
    }

    process.once('exit', onExit)

    const rl = createInterface({ input: this.child.stdout })
    rl.on('line', (line) => {
      const next = this.queue.shift()
      if (this.queue.length === 0) this.setRef(false)
      if (!next) return

      try {
        next.resolve(JSON.parse(line))
      } catch (err) {
        next.reject(err instanceof Error ? err : new Error(String(err)))
      }
    })

    const failAll = (reason: string) => {
      if (this.closed) return
      this.closed = true
      process.off('exit', onExit)
      rl.close()
      const detail = stderrTail.trim()
      const err = new Error(detail ? `${reason}\n${detail}` : reason)
      while (this.queue.length) this.queue.shift()!.reject(err)
    }

    this.child.on('error', (err) => failAll(`pudding-core RPC failed: ${err.message}`))
    this.child.on('exit', (code) => failAll(`pudding-core RPC exited with code ${code}`))
  }

  isAlive(): boolean {
    return !this.closed
  }

  call<T>(payload: unknown): Promise<T> {
    if (this.closed) return Promise.reject(new Error('pudding-core RPC worker closed'))
    return new Promise<T>((resolve, reject) => {
      if (this.queue.length === 0) this.setRef(true)
      this.queue.push({ resolve: resolve as (v: unknown) => void, reject })
      this.child.stdin.write(JSON.stringify(payload) + '\n')
    })
  }
}

let sharedWorker: RpcWorker | undefined

function getWorker(): RpcWorker {
  if (!sharedWorker || !sharedWorker.isAlive()) sharedWorker = new RpcWorker(locateRustCore())
  return sharedWorker
}

function callFast<T>(payload: unknown): Promise<T> {
  const addon = loadNapiAddon()
  if (addon) return Promise.resolve(JSON.parse(addon.callRpcSync(JSON.stringify(payload))) as T)
  return getWorker().call<T>(payload)
}

async function callAsync<T>(payload: unknown): Promise<T> {
  const addon = loadNapiAddon()
  if (addon) return JSON.parse(await addon.callRpcAsync(JSON.stringify(payload))) as T
  return getWorker().call<T>(payload)
}

interface RpcResponse {
  kind: string
  outcomes?: LeanOutcome[]
  checks?: Check[]
  found?: Record<string, WireScalar> | null
  exhaustive?: boolean
  problem?: string | null
  message?: string
}

export async function rustScriptProblem(script: string): Promise<string | undefined> {
  const res = await callFast<RpcResponse>({ method: 'script_problem', script })
  if (res.kind === 'error') throw new Error(res.message ?? 'pudding-core error')
  return res.problem ?? undefined
}

export async function rustChecksFor(
  binders: readonly Binder[],
  guard: Expr,
  claim: Expr,
  tactic: string | undefined,
  defs?: readonly FnDef[],
): Promise<Check[]> {
  const gb = new GraphBuilder()
  const guardId = gb.add(guard)
  const claimId = gb.add(claim)
  const wireDefs = gb.addDefs(defs)
  const res = await callFast<RpcResponse>({
    method: 'checks_for',
    graph: { nodes: gb.nodes },
    binders: binders.map(encodeBinder),
    guard: guardId,
    claim: claimId,
    ...(tactic !== undefined ? { tactic } : {}),
    defs: wireDefs,
  })
  if (res.kind === 'too_large') throw new TooLarge(res.message ?? 'expression too large')
  if (res.kind === 'error') throw new Error(res.message ?? 'pudding-core error')
  return res.checks ?? []
}

export async function rustFindInput(
  binders: readonly Binder[],
  condition: Expr,
  defs?: ReadonlyMap<string, FnDef>,
): Promise<{ found: Map<string, Scalar> | undefined; exhaustive: boolean }> {
  const gb = new GraphBuilder()
  const condId = gb.add(condition)
  const wireDefs = gb.addDefs(defs ? [...defs.values()] : undefined)
  const res = await callFast<RpcResponse>({
    method: 'find_input',
    graph: { nodes: gb.nodes },
    binders: binders.map(encodeBinder),
    condition: condId,
    defs: wireDefs,
  })
  if (res.kind === 'error') throw new Error(res.message ?? 'pudding-core error')

  let found: Map<string, Scalar> | undefined

  if (res.found) {
    found = new Map()
    for (const [k, v] of Object.entries(res.found)) found.set(k, decodeScalar(v))
  }

  return { found, exhaustive: Boolean(res.exhaustive) }
}

export async function rustProve(
  lean: string,
  header: string,
  statements: string[],
  alone = false,
  defs?: string,
): Promise<LeanOutcome[]> {
  if (!statements.length) return []
  const res = await callAsync<RpcResponse>({
    method: 'prove',
    lean,
    header,
    statements,
    alone,
    ...(defs !== undefined ? { defs } : {}),
  })
  if (res.kind === 'error') throw new Error(res.message ?? 'pudding-core error')
  return res.outcomes ?? []
}
