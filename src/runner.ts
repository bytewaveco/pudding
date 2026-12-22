import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import {
  appendFileSync,
  existsSync,
  globSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from 'node:fs'
import { createRequire } from 'node:module'
import { homedir } from 'node:os'
import { basename, dirname, isAbsolute, join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { Worker } from 'node:worker_threads'

import {
  API,
  compiler,
  compilerProblem,
  DiagnosticCategory,
  ensureCompiler,
  SymbolFlags,
  SyntaxKind as K,
  type Checker,
  type Program,
} from './compiler.ts'
import { cacheDirectory, toolchainName } from './install.ts'
import * as ir from './ir.ts'
import {
  checksFor,
  describeNonLinearOps,
  FALLBACK_HEADER,
  FAST_HEADER,
  FULL_HEADER,
  proofKind,
  prove,
  render,
  scriptProblem,
  TooLarge,
  withFallback,
  withNonLinear,
  type Check,
} from './lean.ts'
import {
  collectDependencies,
  discoverLaws,
  loadConfig,
  openProject,
  replaceFile,
  writeProject,
} from './project.ts'
import {
  rustChecksFor,
  rustFindInput,
  rustProve,
  rustScriptProblem,
  useRustBackend,
} from './rust-bridge.ts'
import { findInput, showInputs, showValue } from './search.ts'
import { Translator, type Law, type LawInstance, type ArgShape } from './translate.ts'

import type { FileOutcome, Job, RuntimeMap } from './crosscheck.ts'
import type { Config } from './index.ts'
import type { Obligation } from './ir.ts'

export const MINIMUM_LEAN = [4, 36, 0] as const
const CACHE_VERSION = 3
const PROVED_RUNTIME_BUDGET = 1_000
const FALLBACK_RUNTIME_BUDGET = 4_000
const RUNTIME_TIMEOUT_MS = 30_000

export interface WatchSession {
  close(): void
  affected(changedFile: string): string[] | undefined
}

interface SessionState {
  dependencies: Map<string, Set<string>>
  api?: InstanceType<typeof API>
  apiCwd?: string
}

const sessionStates = new WeakMap<WatchSession, SessionState>()

export function createWatchSession(): WatchSession {
  const state: SessionState = { dependencies: new Map() }
  const session: WatchSession = {
    close() {
      state.dependencies.clear()
      state.api?.close()
      delete state.api
      delete state.apiCwd
    },
    affected(changedFile: string) {
      if (!state.dependencies.size) return undefined
      const target = resolve(changedFile)
      const hit: string[] = []

      for (const [lawFile, reached] of state.dependencies) {
        if (lawFile === target || reached.has(target)) hit.push(lawFile)
      }

      return hit
    },
  }
  sessionStates.set(session, state)
  return session
}

export interface RunOptions extends Config {
  cwd?: string
  files?: string[]
  lawFiles?: string[]
  name?: string
  emit?: string
  receipt?: string
  regressions?: boolean
  session?: WatchSession
  changedFiles?: string[]
}

export type ReceiptVerdict = 'proved' | 'tainted' | 'failed'

export type ReceiptProofMode =
  | 'finite'
  | 'automatic'
  | 'authored'
  | 'executed'
  | 'skipped'
  | 'failed'

export interface ReceiptTaint {
  code: string
  message: string
}

export interface ReceiptInput {
  path: string
  role: 'law' | 'source' | 'config'
  sha256: string
}

export interface ReceiptAuthoredProof {
  law: string
  file: string
  line: number
  proof_sha256: string
}

export interface ReceiptLaw {
  name: string
  file: string
  line: number
  status: Status
  proof_mode: ReceiptProofMode
  obligations: number
  cases: number
  proof_sha256?: string
}

export interface Receipt {
  schema_version: 1
  verdict: ReceiptVerdict
  ok: boolean
  pudding_version: string
  language: 'typescript' | 'rust'
  backend: 'ts' | 'rust'
  compiler: string
  lean_version: string
  lean_trust_level: number
  options: {
    strict: boolean
    cross_check: boolean
    cache: boolean
    filters: string[]
    name_filter: string | null
  }
  taints: ReceiptTaint[]
  counts: Record<Status, number>
  obligations: number
  cached_obligations: number
  cases: number
  authored_proofs: ReceiptAuthoredProof[]
  inputs: ReceiptInput[]
  laws: ReceiptLaw[]
}

export type Status = 'proved' | 'checked' | 'sampled' | 'failed' | 'skipped' | 'todo'

export interface Finding {
  values?: { actual: string; expected: string }
  regression?: string
  obligation?: string
  goal?: string
  kind:
    | 'counterexample'
    | 'unproved'
    | 'vacuous'
    | 'throws'
    | 'inexact'
    | 'mismatch'
    | 'unsupported'
    | 'invalid'
  message: string
  file: string
  line: number
  column: number
  text?: string
  inputs?: Record<string, string>
  detail?: string
}

export interface LawReport {
  name: string
  file: string
  line: number
  column: number
  status: Status
  findings: Finding[]
  notes: string[]
  obligations: number
  cases: number
}

export interface Report {
  ok: boolean
  laws: LawReport[]
  errors: string[]
  warnings: string[]
  counts: Record<Status, number>
  obligations: number
  cachedObligations: number
  cases: number
  durationMs: number
  retried: number
  timings: { typescript: number; prove: number; retry: number; crossCheck: number }
  reporter?: Config['reporter']
  lean: string
  compiler: string
}

interface Cache {
  version: number
  lean: Record<string, string>
}

export function displayPath(cwd: string, file: string): string {
  const path = relative(cwd, file)
  return path === '' || path.startsWith('..') ? file : path
}

const packageRoot = dirname(dirname(fileURLToPath(import.meta.url)))
const packageManifest = JSON.parse(readFileSync(join(packageRoot, 'package.json'), 'utf8')) as {
  name: string
  version: string
}
export const packageName = packageManifest.name
const packageVersion = packageManifest.version

const hash = (text: string) => createHash('sha256').update(text).digest('hex').slice(0, 32)
const sha256 = (content: string | Buffer) => createHash('sha256').update(content).digest('hex')

export class LeanMissing extends Error {}

export function locateLean(config: Config, cwd: string): string {
  const explicit = config.lean ?? process.env['PUDDING_LEAN']
  if (explicit) return isAbsolute(explicit) ? explicit : resolve(cwd, explicit)
  const suffix = process.platform === 'win32' ? '.exe' : ''
  const name = toolchainName()
  const installed = [
    ...[cwd, packageRoot].flatMap((root) =>
      existsSync(join(root, '.toolchain'))
        ? globSync('.toolchain/lean-*/bin/lean' + suffix, { cwd: root })
            .sort()
            .slice(-1)
            .map((found) => join(root, found))
        : [],
    ),
    ...(name ? [join(cacheDirectory(), name, 'bin', 'lean' + suffix)] : []),
  ].filter((candidate) => existsSync(candidate))
  const whole = installed.find((candidate) =>
    existsSync(join(dirname(dirname(candidate)), 'lib', 'lean', 'Lean.olean')),
  )
  if (whole) return whole

  try {
    const manifest = createRequire(import.meta.url).resolve(
      `${packageName}-lean-${process.platform}-${process.arch}/package.json`,
    )
    const bundled = join(dirname(manifest), 'bin', 'lean' + suffix)
    if (existsSync(bundled)) return bundled
  } catch {}

  const elan = join(homedir(), '.elan', 'bin', 'lean' + suffix)
  return installed[0] ?? (existsSync(elan) ? elan : 'lean')
}

const leanVersionCache = new Map<string, string>()

function leanVersion(lean: string, cache: Cache): string {
  let key = lean

  try {
    const stat = statSync(lean)
    key = `${lean}:${stat.mtimeMs}:${stat.size}`
  } catch {}

  let version = key === lean ? undefined : (cache.lean[key] ?? leanVersionCache.get(key))

  if (!version) {
    try {
      version = execFileSync(lean, ['--version'], { encoding: 'utf8' }).trim()
    } catch {
      throw new LeanMissing(
        lean === 'lean'
          ? `Lean is not installed. Run \`npx pudding install-lean\`, or set PUDDING_LEAN to a Lean ${MINIMUM_LEAN.join('.')} binary.`
          : `Lean could not be run at \`${lean}\`. Run \`npx pudding install-lean\`, or set PUDDING_LEAN to a Lean ${MINIMUM_LEAN.join('.')} binary.`,
      )
    }

    if (key !== lean) leanVersionCache.set(key, version)
    cache.lean = { [key]: version }
  }

  const match = /version (\d+)\.(\d+)\.(\d+)/.exec(version)
  const found = match ? match.slice(1, 4).map(Number) : [0, 0, 0]
  const tooOld = MINIMUM_LEAN.findIndex((part, i) => found[i]! !== part)

  if (tooOld >= 0 && found[tooOld]! < MINIMUM_LEAN[tooOld]!) {
    throw new Error(
      `Pudding needs Lean ${MINIMUM_LEAN.join('.')} or newer, but \`${lean}\` is ${found.join('.')}.`,
    )
  }

  return version
}

const CACHE_LIMIT = 50_000

function cachePath(cwd: string): string {
  return existsSync(join(cwd, 'node_modules'))
    ? join(cwd, 'node_modules', '.cache', 'pudding', 'cache.json')
    : join(cwd, '.pudding', 'cache.json')
}

function loadCache(file: string): Cache {
  try {
    const cache = JSON.parse(readFileSync(file, 'utf8')) as Cache
    if (cache.version === CACHE_VERSION) return cache
  } catch {}

  return { version: CACHE_VERSION, lean: {} }
}

const proofLog = () => join(cacheDirectory(), 'proved')
const KEY = /^[0-9a-f]{32}$/

let cachedBuildDigest: string | undefined

function buildDigest(): string {
  if (cachedBuildDigest !== undefined) return cachedBuildDigest
  const directory = dirname(fileURLToPath(import.meta.url))
  const digest = createHash('sha256')

  for (const file of readdirSync(directory).sort()) {
    if (/\.(js|ts)$/.test(file) && !file.endsWith('.d.ts'))
      digest.update(file + '\0').update(readFileSync(join(directory, file)))
  }

  return (cachedBuildDigest = digest.digest('hex'))
}

function loadProofs(): { keys: Set<string>; lines: number } {
  try {
    const lines = readFileSync(proofLog(), 'utf8').split('\n')
    return { keys: new Set(lines.filter((line) => KEY.test(line))), lines: lines.length }
  } catch {
    return { keys: new Set(), lines: 0 }
  }
}

function saveProofs(known: { keys: Set<string>; lines: number }, added: string[]): void {
  if (!added.length) return

  try {
    mkdirSync(dirname(proofLog()), { recursive: true })

    if (known.lines + added.length > 2 * CACHE_LIMIT)
      replaceFile(proofLog(), [...known.keys, ...added].slice(-CACHE_LIMIT).join('\n') + '\n')
    else appendFileSync(proofLog(), added.map((key) => key + '\n').join(''))
  } catch {}
}

function runtimeMap(
  program: Program,
  checker: Checker,
  ambiguous: (message: string) => void,
): RuntimeMap {
  const map: RuntimeMap = { resolutions: new Map(), edits: new Map() }
  type N = any

  for (const name of program.getSourceFileNames()) {
    if (!isAbsolute(name) || name.replaceAll('\\', '/').includes('/node_modules/')) continue
    const source = program.getSourceFile(name)
    if (!source || source.isDeclarationFile) continue
    const text = source.text
    const resolutions = new Map<string, string>()
    const edits: [number, number, string][] = []

    const withComma = (node: N): [number, number, string] => {
      let start = node.getStart(source) as number
      let end = node.end as number
      const after = /^(?:\s|\/\/[^\n]*|\/\*[\s\S]*?\*\/)*,/.exec(text.slice(end))

      if (after) end += after[0].length
      else {
        const before = /,(?:\s|\/\*[\s\S]*?\*\/)*$/.exec(text.slice(0, start))
        if (before) start -= before[0].length
      }

      return [start, end, '']
    }

    const seenEnums = new Set<string>()

    for (const statement of source.statements as readonly N[]) {
      if (statement.kind === K.EnumDeclaration && statement.name?.kind === K.Identifier) {
        if (statement.modifiers?.some((m: N) => m.kind === K.DeclareKeyword)) continue
        const isConst = statement.modifiers?.some((m: N) => m.kind === K.ConstKeyword) === true
        const isExport = statement.modifiers?.some((m: N) => m.kind === K.ExportKeyword) === true
        const entries: string[] = []
        let ok = true

        for (const member of statement.members as readonly N[]) {
          if (member.name.kind !== K.Identifier && member.name.kind !== K.StringLiteral) {
            ok = false
            break
          }

          const val = checker.getConstantValue(member)

          if (typeof val !== 'string' && (typeof val !== 'number' || !Number.isSafeInteger(val))) {
            ok = false
            break
          }

          const key = member.name.text as string

          if (key === '__proto__') {
            ok = false
            break
          }

          entries.push(`${JSON.stringify(key)}:${JSON.stringify(val)}`)

          if (!isConst && typeof val === 'number')
            entries.push(`${JSON.stringify(String(val))}:${JSON.stringify(key)}`)
        }

        if (ok) {
          const enumName = statement.name.text as string
          const emitted = seenEnums.has(enumName)
            ? `Object.assign(${enumName}, {${entries.join(',')}});`
            : `${isExport ? 'export ' : ''}const ${enumName} = {${entries.join(',')}};`
          seenEnums.add(enumName)
          edits.push([statement.getStart(source), statement.end, emitted])
        }

        continue
      }

      const isImport = statement.kind === K.ImportDeclaration
      if (!isImport && statement.kind !== K.ExportDeclaration) continue
      const specifier = statement.moduleSpecifier

      if (specifier?.kind === K.StringLiteral) {
        const symbol = checker.getSymbolAtLocation(specifier)
        const target = (symbol?.valueDeclaration ?? symbol?.declarations[0])
          ?.resolve()
          ?.getSourceFile()

        if (
          target &&
          !target.isDeclarationFile &&
          !program.isSourceFileFromExternalLibrary(target)
        ) {
          const literal = /^\.{1,2}\//.test(specifier.text)
            ? resolve(dirname(name), specifier.text)
            : undefined

          if (
            literal &&
            literal !== target.fileName &&
            existsSync(literal) &&
            statSync(literal).isFile()
          ) {
            ambiguous(
              `${name} imports \`${specifier.text}\`, and both that file and ${target.fileName} exist: TypeScript reads one and Node runs the other, so a proof about the first says nothing certain about the second. Remove one of them or import the TypeScript file by its own name`,
            )
          } else resolutions.set(specifier.text, target.fileName)
        }
      }

      if (isImport ? statement.importClause?.phaseModifier === K.TypeKeyword : statement.isTypeOnly)
        continue

      const isTypeSymbol = (nameNode: N): boolean => {
        let symbol = checker.getSymbolAtLocation(nameNode)
        if (symbol && symbol.flags & SymbolFlags.Alias) symbol = checker.getAliasedSymbol(symbol)
        return (
          !!symbol && !checker.isUnknownSymbol(symbol) && (symbol.flags & SymbolFlags.Value) === 0
        )
      }

      const defaultName = isImport ? statement.importClause?.name : undefined
      const defaultIsType = !!defaultName && isTypeSymbol(defaultName)
      const bindings: N[] = isImport
        ? statement.importClause?.namedBindings?.kind === K.NamedImports
          ? [...statement.importClause.namedBindings.elements]
          : []
        : statement.exportClause?.kind === K.NamedExports
          ? [...statement.exportClause.elements]
          : []
      const hasNamespace =
        isImport && statement.importClause?.namedBindings?.kind === K.NamespaceImport
      const typeOnly = bindings.filter(
        (binding) => !binding.isTypeOnly && isTypeSymbol(binding.name),
      )
      const typeOnlySet = new Set(typeOnly)
      const allNamedType = bindings.every(
        (binding) => binding.isTypeOnly || typeOnlySet.has(binding),
      )
      const whole =
        isImport &&
        !hasNamespace &&
        (typeOnly.length > 0 || defaultIsType) &&
        allNamedType &&
        (!defaultName || defaultIsType)

      if (whole) edits.push([statement.getStart(source), statement.end, ''])
      else {
        if (defaultIsType) edits.push(withComma(defaultName))
        for (const binding of typeOnly) edits.push(withComma(binding))
      }
    }

    if (resolutions.size) map.resolutions.set(name, resolutions)
    if (edits.length) map.edits.set(name, edits)
  }

  return map
}

export async function replayLaw(file: URL, name: string, input: unknown): Promise<void> {
  const path = fileURLToPath(file)
  const cwd = process.cwd()
  await ensureCompiler(cwd)
  if (compilerProblem) throw new Error(compilerProblem)
  const { config } = await loadConfig(cwd)
  const base = resolve(cwd, config.tsconfig ?? 'tsconfig.json')
  const tsconfig = writeProject(
    dirname(cachePath(cwd)),
    existsSync(base) ? base : undefined,
    [path],
    true,
  )
  const api = new API({ cwd })
  let map: RuntimeMap

  try {
    const project = openProject(api, tsconfig)
    if (!project) throw new Error('Cannot open the regression project')
    map = runtimeMap(project.program, project.checker, (message) => {
      throw new Error(message)
    })
  } finally {
    api.close()
  }

  const entry = new URL(import.meta.url.replace(/runner\.(ts|js)$/, 'crosscheck.$1'))
  const worker = new Worker(entry, {
    workerData: { map, replay: { file: path, name, input } },
  })

  try {
    await new Promise<void>((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error('Regression timed out')), RUNTIME_TIMEOUT_MS)
      worker.on('message', (message) => {
        if (message === 'done') resolve()
      })
      worker.once('error', reject)
      worker.once('exit', () => {
        clearTimeout(timer)
        reject(new Error('Regression worker exited early'))
      })
    })
  } finally {
    await worker.terminate()
  }
}

function regressionTest(
  law: Law,
  instance: LawInstance,
  env: Map<string, ir.Scalar>,
): string | undefined {
  const arg = instance.arg
  if (!arg || instance.binders.some((b) => !env.has(b.name))) return

  const literal = (s: ArgShape): string => {
    switch (s.k) {
      case 'undefined':
      case 'null':
        return s.k
      case 'const':
        return ir.showScalar(s.value, s.num)
      case 'binder':
        return ir.showScalar(env.get(s.name)!, instance.binders.find((b) => b.name === s.name)?.num)
      case 'array':
        return '[' + s.items.map(literal).join(', ') + ']'
      case 'record':
        return (
          '{' +
          s.fields.map(([k, v]) => '[' + JSON.stringify(k) + ']: ' + literal(v)).join(', ') +
          '}'
        )
    }
  }

  const name = JSON.stringify(law.name)
  const file = JSON.stringify('./' + encodeURIComponent(basename(law.file)))
  return `import { test } from 'node:test'
import { replayLaw } from '@bytewaveco/pudding/runner'

test(${name}, () => replayLaw(new URL(${file}, import.meta.url), ${name}, ${literal(arg)}))`
}

function executeLaws(
  job: Job,
): Promise<{ outcomes: Map<string, FileOutcome>; timedOut: boolean; workerError?: string }> {
  return new Promise((resolve) => {
    const outcomes = new Map<string, FileOutcome>()
    const entry = new URL(import.meta.url.replace(/runner\.(ts|js)$/, 'crosscheck.$1'))
    const worker = new Worker(entry, { workerData: job, stdout: true, stderr: true })
    let settled = false
    let workerError: string | undefined

    const finish = (timedOut: boolean) => {
      if (settled) return
      settled = true
      clearTimeout(timer)
      void worker.terminate()
      resolve({ outcomes, timedOut, ...(workerError ? { workerError } : {}) })
    }

    const timer = setTimeout(() => finish(true), RUNTIME_TIMEOUT_MS)
    worker.on('message', (message: FileOutcome | 'done') => {
      if (message === 'done') finish(false)
      else outcomes.set(message.file, message)
    })
    worker.on('error', (error) => {
      workerError = error instanceof Error ? `${error.name}: ${error.message}` : String(error)
      finish(false)
    })
    worker.on('exit', () => finish(false))
  })
}

function failedGoal(statement: string) {
  for (const match of statement.matchAll(/"(?:[^"\\]|\\.)*"| := by /g)) {
    if (match[0][0] !== '"') return statement.slice(0, match.index).trim().replace(/^: /, '')
  }

  return statement
}

interface Pending {
  law: Law
  instance: LawInstance
  obligation: Obligation
  goal: Obligation
  checks: Check[]
}

function emptyReport(lean: string): Report {
  return {
    ok: false,
    laws: [],
    errors: [],
    warnings: [],
    counts: { proved: 0, checked: 0, sampled: 0, failed: 0, skipped: 0, todo: 0 },
    obligations: 0,
    cachedObligations: 0,
    cases: 0,
    durationMs: 0,
    lean,
    compiler,
    retried: 0,
    timings: { typescript: 0, prove: 0, retry: 0, crossCheck: 0 },
  }
}

export async function run(options: RunOptions = {}): Promise<Report> {
  const started = performance.now()
  const cwd = resolve(options.cwd ?? process.cwd())

  if (options.receipt) {
    try {
      rmSync(resolve(cwd, options.receipt), { force: true })
    } catch {}
  }

  await ensureCompiler(cwd)
  const loaded = await loadConfig(cwd)
  const given = Object.fromEntries(
    Object.entries(options).filter(([, value]) => value !== undefined),
  ) as RunOptions
  const config: RunOptions = { ...loaded.config, ...given }
  const receiptTarget = config.receipt ? resolve(cwd, config.receipt) : undefined

  if (receiptTarget) {
    try {
      rmSync(receiptTarget, { force: true })
    } catch {}
  }

  const filters = config.files ?? []
  const lawFiles =
    config.lawFiles?.map((file) => resolve(cwd, file)) ??
    discoverLaws(cwd, config).filter(
      (file) =>
        !filters.length || filters.some((filter) => displayPath(cwd, file).includes(filter)),
    )
  const base = resolve(cwd, config.tsconfig ?? 'tsconfig.json')
  const cacheFile = cachePath(cwd)
  const cache = config.cache === false ? loadCache('') : loadCache(cacheFile)
  const reachedSources = new Set<string>()
  const inputHashes = new Map<string, string>()
  const unhashedInputs = new Set<string>()
  const lawMeta = new Map<
    LawReport,
    { proof?: string; usedAuthoredProof: boolean; allFinite: boolean }
  >()

  const snapshotDiskFile = (file: string) => {
    const full = resolve(file)
    if (inputHashes.has(full)) return

    try {
      inputHashes.set(full, sha256(readFileSync(full)))
    } catch {
      unhashedInputs.add(full)
    }
  }

  if (receiptTarget) {
    if (loaded.file) snapshotDiskFile(loaded.file)
    if (existsSync(base)) snapshotDiskFile(base)
  }

  let report = emptyReport('none')
  if (config.reporter) report.reporter = config.reporter

  const buildReceipt = (): Receipt => {
    const taints: ReceiptTaint[] = []

    if (config.crossCheck === false) {
      taints.push({
        code: 'cross_check_disabled',
        message: 'laws were not executed against the real code (--no-cross-check)',
      })
    }

    if (config.lawFiles !== undefined || filters.length > 0 || config.name !== undefined) {
      taints.push({
        code: 'filtered_run',
        message: 'only a filtered subset of laws ran',
      })
    }

    const unprovedCount = report.counts.checked + report.counts.sampled

    if (unprovedCount > 0) {
      taints.push({
        code: 'unproved_laws',
        message: `${unprovedCount} ${unprovedCount === 1 ? 'law was' : 'laws were'} only executed, not proved`,
      })
    }

    const skippedCount = report.counts.skipped + report.counts.todo

    if (skippedCount > 0) {
      taints.push({
        code: 'skipped_laws',
        message: `${skippedCount} ${skippedCount === 1 ? 'law was' : 'laws were'} skipped or marked todo`,
      })
    }

    if (report.warnings.length > 0) {
      taints.push({
        code: 'runtime_warnings',
        message: `${report.warnings.length} ${report.warnings.length === 1 ? 'warning was' : 'warnings were'} emitted during the run`,
      })
    }

    if (unhashedInputs.size > 0) {
      taints.push({
        code: 'unhashed_inputs',
        message: `${unhashedInputs.size} ${unhashedInputs.size === 1 ? 'input file' : 'input files'} could not be hashed`,
      })
    }

    if (report.ok && report.counts.proved === 0) {
      taints.push({
        code: 'no_laws_proved',
        message: 'no laws were proved in this run',
      })
    }

    const norm = (file: string) => displayPath(cwd, file).replaceAll('\\', '/')
    const lawFileSet = new Set(lawFiles.map((file) => resolve(file)))
    const inputEntries = new Map<string, ReceiptInput>()

    const addInput = (file: string, role: ReceiptInput['role']) => {
      const full = resolve(file)
      const path = norm(full)
      if (inputEntries.has(path)) return
      let digest = inputHashes.get(full)

      if (!digest) {
        try {
          digest = sha256(readFileSync(full))
          inputHashes.set(full, digest)
        } catch {
          unhashedInputs.add(full)
          return
        }
      }

      inputEntries.set(path, { path, role, sha256: digest })
    }

    for (const file of lawFiles) addInput(file, 'law')
    for (const file of reachedSources) if (!lawFileSet.has(resolve(file))) addInput(file, 'source')
    if (loaded.file) addInput(loaded.file, 'config')
    if (existsSync(base)) addInput(base, 'config')

    if (unhashedInputs.size > 0 && !taints.some((t) => t.code === 'unhashed_inputs')) {
      taints.push({
        code: 'unhashed_inputs',
        message: `${unhashedInputs.size} ${unhashedInputs.size === 1 ? 'input file' : 'input files'} could not be hashed`,
      })
    }

    const authoredProofs: ReceiptAuthoredProof[] = []
    const receiptLaws: ReceiptLaw[] = report.laws.map((entry) => {
      const meta = lawMeta.get(entry)
      const proofDigest =
        meta?.usedAuthoredProof && meta.proof !== undefined ? sha256(meta.proof) : undefined
      const file = norm(entry.file)

      if (proofDigest && entry.status === 'proved') {
        authoredProofs.push({
          law: entry.name,
          file,
          line: entry.line,
          proof_sha256: proofDigest,
        })
      }

      const proofMode: ReceiptProofMode =
        entry.status === 'failed'
          ? 'failed'
          : entry.status === 'skipped' || entry.status === 'todo'
            ? 'skipped'
            : entry.status === 'checked' || entry.status === 'sampled'
              ? 'executed'
              : proofDigest !== undefined
                ? 'authored'
                : meta?.allFinite
                  ? 'finite'
                  : 'automatic'

      return {
        name: entry.name,
        file,
        line: entry.line,
        status: entry.status,
        proof_mode: proofMode,
        obligations: entry.obligations,
        cases: entry.cases,
        ...(proofDigest !== undefined ? { proof_sha256: proofDigest } : {}),
      }
    })

    const verdict: ReceiptVerdict = !report.ok ? 'failed' : taints.length > 0 ? 'tainted' : 'proved'

    return {
      schema_version: 1,
      verdict,
      ok: report.ok,
      pudding_version: packageVersion,
      language: 'typescript',
      backend: useRustBackend() ? 'rust' : 'ts',
      compiler: report.compiler,
      lean_version: /version ([\d.]+[^\s,]*)/.exec(report.lean)?.[1] ?? report.lean,
      lean_trust_level: 0,
      options: {
        strict: !!config.strict,
        cross_check: config.crossCheck !== false,
        cache: config.cache !== false,
        filters: [...filters],
        name_filter: config.name ?? null,
      },
      taints,
      counts: { ...report.counts },
      obligations: report.obligations,
      cached_obligations: report.cachedObligations,
      cases: report.cases,
      authored_proofs: authoredProofs,
      inputs: [...inputEntries.values()].sort((a, b) =>
        a.path < b.path ? -1 : a.path > b.path ? 1 : 0,
      ),
      laws: receiptLaws,
    }
  }

  let receiptWritten = false

  const writeReceiptNow = () => {
    if (!receiptTarget) return
    mkdirSync(dirname(receiptTarget), { recursive: true })
    replaceFile(receiptTarget, JSON.stringify(buildReceipt(), null, 2) + '\n')
    receiptWritten = true
  }

  const finish = () => {
    report.durationMs = Math.round(performance.now() - started)
    writeReceiptNow()
    return report
  }

  try {
    const lean = locateLean(config, cwd)
    const version = leanVersion(lean, cache)
    report = emptyReport(version)
    if (config.reporter) report.reporter = config.reporter

    if (compilerProblem) {
      report.errors.push(compilerProblem)
      return finish()
    }

    if (!lawFiles.length) {
      if (options.session && config.lawFiles === undefined && !filters.length && !config.name)
        sessionStates.get(options.session)?.dependencies.clear()

      report.errors.push(
        filters.length
          ? `no law file matches ${filters.map((f) => `\`${f}\``).join(' or ')}`
          : 'no law files were found',
      )
      return finish()
    }

    if (config.tsconfig && !existsSync(base)) {
      report.errors.push(
        `the tsconfig \`${config.tsconfig}\` named in the configuration was not found`,
      )
      return finish()
    }

    let selected: (name: string) => boolean = () => true

    if (config.name) {
      try {
        const pattern = new RegExp(config.name)
        selected = (name) => pattern.test(name)
      } catch {
        report.errors.push(`\`${config.name}\` is not a valid regular expression`)
        return finish()
      }
    }

    const partial = config.lawFiles !== undefined || filters.length > 0 || config.name !== undefined
    const tsconfig = writeProject(
      dirname(cacheFile),
      existsSync(base) ? base : undefined,
      lawFiles,
      partial,
    )

    const reading = performance.now()
    const session = options.session ? sessionStates.get(options.session) : undefined
    const changed = config.changedFiles?.map((file) => resolve(cwd, file))
    const reuseApi = !!(session && changed?.length && session.api && session.apiCwd === cwd)
    let api: InstanceType<typeof API>

    if (reuseApi) {
      api = session!.api!
      api.clearSourceFileCache?.()
    } else {
      session?.api?.close()
      api = new API({ cwd })

      if (session) {
        session.api = api
        session.apiCwd = cwd
      }
    }

    let laws: Law[] = []
    let executable: RuntimeMap | undefined

    try {
      const project = openProject(api, tsconfig, reuseApi ? changed : undefined)

      if (!project) {
        report.errors.push(
          'TypeScript could not open the project Pudding generated for the law files',
        )
        return finish()
      }

      const { program, checker } = project

      const diagnose = (file: string) => {
        const source = program.getSourceFile(file)

        for (const diagnostic of [
          ...program.getSyntacticDiagnostics(file),
          ...program.getSemanticDiagnostics(file),
        ]) {
          if (diagnostic.category !== DiagnosticCategory.Error) continue
          const at = source?.getLineAndCharacterOfPosition(diagnostic.pos)
          report.errors.push(
            `${displayPath(cwd, file)}:${at ? `${at.line + 1}:${at.character + 1}` : '?'} TS${diagnostic.code}: ${diagnostic.text}`,
          )
        }
      }

      const readable = lawFiles.filter((file) => {
        if (program.getSourceFile(file)) return true
        report.errors.push(`${displayPath(cwd, file)} could not be read by TypeScript`)
        return false
      })
      readable.forEach(diagnose)

      if (report.errors.length) {
        session?.dependencies.clear()
        return finish()
      }

      const translator = new Translator(program, checker, packageName)
      if (session && !partial) session.dependencies.clear()

      for (const file of readable) {
        laws.push(...translator.translateFile(program.getSourceFile(file)!, selected))

        if (session || config.receipt) {
          const deps = collectDependencies(program, checker, file)
          for (const reached of translator.fileReached.get(file) ?? []) deps.add(resolve(reached))
          if (session) session.dependencies.set(resolve(file), deps)
          if (config.receipt) for (const dep of deps) reachedSources.add(dep)
        }
      }

      for (const file of translator.reached) {
        reachedSources.add(resolve(file))
        if (!readable.includes(file)) diagnose(file)
      }

      if (receiptTarget) {
        const snapshotSource = (file: string) => {
          const full = resolve(file)
          if (inputHashes.has(full)) return
          const sf = program.getSourceFile(file) ?? program.getSourceFile(full)

          if (sf) inputHashes.set(full, sha256(sf.text))
          else snapshotDiskFile(full)
        }

        for (const file of readable) snapshotSource(file)
        for (const file of reachedSources) snapshotSource(file)
      }

      if (report.errors.length) {
        session?.dependencies.clear()
        return finish()
      }

      const map = runtimeMap(program, checker, (message) =>
        report.errors.push(message.replaceAll(cwd + '/', '').replaceAll(cwd + '\\', '')),
      )

      if (report.errors.length) {
        session?.dependencies.clear()
        return finish()
      }

      if (config.crossCheck !== false) executable = map
    } finally {
      if (!session) api.close()
      report.timings.typescript = Math.round(performance.now() - reading)
    }

    const rustBackend = useRustBackend()
    const lawReports = new Map<Law, LawReport>()
    const pending: Pending[] = []

    for (const law of laws) {
      const entry: LawReport = {
        name: law.name,
        file: law.file,
        line: law.line,
        column: law.column,
        status: 'proved',
        findings: [],
        notes: [],
        obligations: 0,
        cases: 0,
      }
      lawReports.set(law, entry)
      if (law.problem || law.mode !== 'run') continue
      const unusable =
        law.proof === undefined
          ? undefined
          : rustBackend
            ? await rustScriptProblem(law.proof)
            : scriptProblem(law.proof)

      if (unusable) {
        law.problem = {
          kind: 'invalid',
          message: unusable,
          file: law.file,
          line: law.line,
          column: law.column,
        }
        continue
      }

      try {
        const batch: Pending[] = []

        for (const instance of law.instances) {
          for (const [i, obligation] of instance.obligations.entries()) {
            const goal = instance.composed?.abstract[i] ?? obligation
            const inputs = instance.composed?.binders ?? instance.binders
            const binders = obligation.extraBinders
              ? [...obligation.extraBinders, ...inputs]
              : inputs
            const proof = obligation.extraBinders ? undefined : law.proof
            const checks = rustBackend
              ? await rustChecksFor(binders, goal.guard, goal.claim, proof, instance.defs)
              : checksFor(binders, goal.guard, goal.claim, proof, instance.defs)
            batch.push({
              law,
              instance,
              obligation,
              goal,
              checks,
            })
          }
        }

        pending.push(...batch)
        lawMeta.set(entry, {
          ...(law.proof !== undefined ? { proof: law.proof } : {}),
          usedAuthoredProof:
            law.proof !== undefined &&
            batch.some((p) => p.checks.some((c) => proofKind(c.statement) === 'authored')),
          allFinite:
            batch.length > 0 &&
            batch.every((p) => p.checks.every((c) => proofKind(c.statement) === 'finite')),
        })
      } catch (error) {
        if (!(error instanceof TooLarge)) throw error
        law.problem = {
          kind: 'unsupported',
          message: error.message,
          file: law.file,
          line: law.line,
          column: law.column,
        }
        for (const instance of law.instances) instance.obligations = []
      }
    }

    const executing = performance.now()
    const candidates = laws.filter((law) => law.index >= 0)
    const job: Job | undefined = executable && {
      map: executable,
      budget: FALLBACK_RUNTIME_BUDGET,
      files: lawFiles.map((file) => ({
        file,
        registered: candidates.filter((law) => law.file === file).length,
        laws: candidates
          .filter(
            (law) => law.file === file && law.mode === 'run' && law.problem?.kind !== 'invalid',
          )
          .map((law) => ({
            index: law.index,
            unproved: law.problem !== undefined,
            budget: law.problem ? FALLBACK_RUNTIME_BUDGET : PROVED_RUNTIME_BUDGET,
            mentioned: law.mentioned,
            instances: law.instances.map((instance) => ({
              binders: instance.binders,
              arg: instance.arg,
              ...(instance.defs ? { defs: instance.defs } : {}),
              obligations: instance.obligations
                .filter((o) => !o.extraBinders)
                .map((o) => ({
                  guard: o.guard,
                  claim: o.claim,
                  inexact:
                    o.kind === 'requires' ||
                    o.kind === 'overflow' ||
                    o.kind === 'nan' ||
                    o.kind === 'round' ||
                    o.kind === 'inherited',
                })),
            })),
          })),
      })),
    }
    const execution =
      job &&
      executeLaws(job).then((result) => {
        report.timings.crossCheck = Math.round(performance.now() - executing)
        return result
      })

    const known = config.cache === false ? { keys: new Set<string>(), lines: 0 } : loadProofs()
    const proved = known.keys
    const build = buildDigest()

    const checkKey = (statement: string, defs?: string) =>
      defs ? `${defs}\0${statement}` : statement

    const keyOf = (id: string) => hash(build + '\0' + version + '\0' + id)
    const uniqueChecks = new Map<string, { statement: string; defs?: string }>()

    for (const p of pending) {
      for (const c of p.checks) {
        const id = checkKey(c.statement, c.defs)

        if (!uniqueChecks.has(id))
          uniqueChecks.set(id, { statement: c.statement, ...(c.defs ? { defs: c.defs } : {}) })
      }
    }

    const ids = [...uniqueChecks.keys()]
    const outcomes = new Map<string, { ok: boolean; message: string }>()
    const fresh: string[] = []

    for (const id of ids) {
      if (proved.has(keyOf(id))) outcomes.set(id, { ok: true, message: '' })
      else fresh.push(id)
    }

    report.obligations = ids.length
    report.cachedObligations = ids.length - fresh.length

    if (config.emit) {
      const comments = new Map<string, string>()

      for (const { law, instance, obligation, checks } of pending) {
        const mapping = instance.binders
          .filter((b) => b.label !== b.name)
          .map((b) => `${b.name} = ${b.label}`)
          .join(', ')
        const note = `${displayPath(cwd, obligation.file)}:${obligation.line} "${law.name.replace(/\r?\n/g, '\\n')}"${mapping ? ` (${mapping})` : ''}`

        for (const check of checks) {
          const id = checkKey(check.statement, check.defs)
          if (!comments.has(id)) comments.set(id, note)
        }
      }

      mkdirSync(dirname(resolve(cwd, config.emit)), { recursive: true })
      writeFileSync(
        resolve(cwd, config.emit),
        render(
          FAST_HEADER,
          ids.map((id) => uniqueChecks.get(id)!.statement),
          comments,
          ids.map((id) => uniqueChecks.get(id)!.defs),
        ),
      )
    }

    const proving = performance.now()

    const proveGrouped = async (
      header: string,
      targetIds: string[],
      transform: (s: string) => string,
      alone: boolean,
    ) => {
      const groups = new Map<string, string[]>()

      for (const id of targetIds) {
        const defs = uniqueChecks.get(id)!.defs ?? ''
        let list = groups.get(defs)
        if (!list) groups.set(defs, (list = []))
        list.push(id)
      }

      await Promise.all(
        [...groups].map(async ([defs, groupIds]) => {
          const statements = groupIds.map((id) => transform(uniqueChecks.get(id)!.statement))
          const res = rustBackend
            ? await rustProve(lean, header, statements, alone, defs || undefined)
            : await prove(lean, header, statements, undefined, alone, defs || undefined)
          groupIds.forEach((id, i) => outcomes.set(id, res[i]!))
        }),
      )
    }

    const generated = fresh.filter(
      (id) => proofKind(uniqueChecks.get(id)!.statement) !== 'authored',
    )
    const scripted = fresh.filter((id) => proofKind(uniqueChecks.get(id)!.statement) === 'authored')
    await Promise.all([
      proveGrouped(FAST_HEADER, generated, (s) => s, false),
      proveGrouped(FAST_HEADER, scripted, (s) => s, true),
    ])
    const authored = scripted.filter((id) => !outcomes.get(id)!.ok)

    if (authored.length) {
      try {
        await proveGrouped(FULL_HEADER, authored, (s) => s, true)
      } catch {
        for (const id of authored) {
          const outcome = outcomes.get(id)!
          outcome.message +=
            '\n(This Lean installation holds only the part of the library Pudding itself uses. A proof that needs more of it needs a full Lean: run `pudding install-lean --full`, or set PUDDING_LEAN.)'
        }
      }
    }

    report.timings.prove = Math.round(performance.now() - proving)
    const retrying = performance.now()
    const counterexamples = new Map<Obligation, ReturnType<typeof findInput>['found']>()
    const unexplained = new Set<string>()

    for (const { instance, obligation, checks } of pending) {
      const rejected = checks.filter((c) => !outcomes.get(checkKey(c.statement, c.defs))!.ok)
      if (!rejected.length) continue

      if (
        rejected.some((c) =>
          outcomes.get(checkKey(c.statement, c.defs))!.message.startsWith('termination:'),
        )
      )
        continue

      const binders = obligation.extraBinders
        ? [...obligation.extraBinders, ...instance.binders]
        : instance.binders
      const defsMap = instance.defs?.length
        ? new Map(instance.defs.map((d) => [d.name, d]))
        : undefined
      const { found } = rustBackend
        ? await rustFindInput(binders, ir.and(obligation.guard, ir.not(obligation.claim)), defsMap)
        : findInput(binders, ir.and(obligation.guard, ir.not(obligation.claim)), defsMap)
      counterexamples.set(obligation, found)

      if (!found)
        for (const check of rejected) unexplained.add(checkKey(check.statement, check.defs))
    }

    const retry = generated.filter(
      (id) =>
        !outcomes.get(id)!.ok &&
        proofKind(uniqueChecks.get(id)!.statement) === 'automatic' &&
        unexplained.has(id),
    )

    if (retry.length) {
      const firstMessages = new Map(retry.map((id) => [id, outcomes.get(id)!]))
      await proveGrouped(FALLBACK_HEADER, retry, withFallback, false)
      for (const id of retry) if (!outcomes.get(id)!.ok) outcomes.set(id, firstMessages.get(id)!)
    }

    const obligationById = new Map<string, Obligation>()

    if (retry.length)
      for (const { goal, checks } of pending) {
        for (const check of checks) {
          const id = checkKey(check.statement, check.defs)
          if (!obligationById.has(id)) obligationById.set(id, goal)
        }
      }

    const nonLinear: { id: string; attempt: string; defs?: string }[] = []

    for (const id of retry) {
      if (outcomes.get(id)!.ok) continue
      const obligation = obligationById.get(id)
      const entry = uniqueChecks.get(id)!
      const attempt = obligation
        ? withNonLinear(entry.statement, obligation.guard, obligation.claim)
        : undefined
      if (attempt) nonLinear.push({ id, attempt, ...(entry.defs ? { defs: entry.defs } : {}) })
    }

    if (nonLinear.length) {
      const groups = new Map<string, typeof nonLinear>()

      for (const item of nonLinear) {
        const d = item.defs ?? ''
        let list = groups.get(d)
        if (!list) groups.set(d, (list = []))
        list.push(item)
      }

      await Promise.all(
        [...groups].map(async ([defs, group]) => {
          const attempts = group.map((entry) => entry.attempt)
          const third = rustBackend
            ? await rustProve(lean, FALLBACK_HEADER, attempts, false, defs || undefined)
            : await prove(lean, FALLBACK_HEADER, attempts, undefined, false, defs || undefined)
          group.forEach(({ id }, i) => {
            if (third[i]!.ok) outcomes.set(id, third[i]!)
          })
        }),
      )
    }

    report.timings.retry = Math.round(performance.now() - retrying)
    report.retried = retry.length
    const used = new Set<string>()
    for (const id of ids) if (outcomes.get(id)!.ok) used.add(keyOf(id))

    for (const { law, instance, obligation, goal, checks } of pending) {
      const entry = lawReports.get(law)!
      entry.obligations += checks.length
      entry.cases += checks.reduce((n, c) => n + c.cases, 0)
      const failed = checks.find((c) => !outcomes.get(checkKey(c.statement, c.defs))!.ok)
      if (!failed) continue
      const rejected = outcomes.get(checkKey(failed.statement, failed.defs))!
      const at = {
        file: obligation.file,
        line: obligation.line,
        column: obligation.column,
        text: obligation.text,
        obligation: obligation.kind,
        goal: failedGoal(failed.statement),
      }

      if (rejected.message.startsWith('termination:')) {
        law.problem ??= {
          kind: 'unsupported',
          message: 'Lean could not prove that this recursive function terminates',
          ...at,
        }
        continue
      }

      const found = counterexamples.get(obligation)

      if (found) {
        const assignment = new Map(found)

        for (const [name, value] of instance.fixed)
          if (!assignment.has(name) && value.t === 'lit') assignment.set(name, value.value)

        const binders = obligation.extraBinders
          ? [...obligation.extraBinders, ...instance.binders]
          : instance.binders
        const inputs = showInputs(binders, assignment)
        const regression =
          options.regressions &&
          !obligation.extraBinders?.length &&
          ['expect', 'nothrow', 'tdz', 'null', 'undefined', 'unreachable'].includes(obligation.kind)
            ? regressionTest(law, instance, assignment)
            : undefined
        const defsMap = instance.defs?.length
          ? new Map(instance.defs.map((d) => [d.name, d]))
          : undefined

        if (obligation.kind === 'expect' || obligation.kind === 'requires') {
          const sides = obligation.sides
          const flip: Record<string, string> = { '>': '<=', '>=': '<', '<': '>=', '<=': '>' }
          const prefix = sides?.relation
            ? `${sides.negated ? flip[sides.relation]! : sides.relation} `
            : sides?.negated
              ? 'anything but '
              : ''
          const values = sides
            ? {
                actual: showValue(sides.actual, found, sides.num, defsMap),
                expected: showValue(sides.expected, found, sides.num, defsMap),
              }
            : undefined
          entry.findings.push({
            kind: 'counterexample',
            message:
              obligation.precondition !== undefined
                ? `call does not satisfy the precondition of "${obligation.precondition}"`
                : 'the expectation does not hold',
            ...at,
            ...(regression ? { regression } : {}),
            inputs,
            ...(values
              ? {
                  values,
                  detail: `actual:   ${values.actual}\nexpected: ${prefix}${values.expected}`,
                }
              : {}),
          })
        } else {
          entry.findings.push(
            obligation.kind === 'overflow' ||
              obligation.kind === 'nan' ||
              obligation.kind === 'round' ||
              obligation.kind === 'inherited'
              ? {
                  kind: 'inexact',
                  ...at,
                  inputs,
                  message:
                    obligation.kind === 'nan'
                      ? 'this divides a number by zero, which does not give a whole number'
                      : obligation.kind === 'inherited'
                        ? 'this reads a property that every object inherits, which is not modeled'
                        : obligation.kind === 'round'
                          ? 'this number is too large for Math.round to round its quotient exactly (2^52 or beyond)'
                          : 'this result is too large for a number to hold exactly (beyond 2^53 - 1)',
                }
              : {
                  kind: 'throws',
                  ...at,
                  ...(regression ? { regression } : {}),
                  inputs,
                  message:
                    obligation.kind === 'nothrow'
                      ? 'this divides by zero'
                      : obligation.kind === 'falloff'
                        ? 'this function reaches its end without returning a value'
                        : obligation.kind === 'missing'
                          ? 'this reads a property the object does not have'
                          : obligation.kind === 'null'
                            ? 'this reads a property of null, or calls it'
                            : obligation.kind === 'undefined'
                              ? 'this reads a property of undefined, or calls it'
                              : obligation.kind === 'tdz'
                                ? `\`${obligation.text}\` is read before its declaration has run, which throws`
                                : 'this throw is reached',
                },
          )
        }
      } else if (rejected.message.includes('(kernel) deep recursion detected')) {
        law.problem ??= {
          kind: 'unsupported',
          message: 'the values here are too large to check: Lean ran out of depth on them',
          ...at,
        }
      } else {
        const message =
          obligation.kind === 'expect' || obligation.kind === 'requires'
            ? obligation.kind === 'requires'
              ? `Lean could not establish the precondition of "${obligation.precondition}"`
              : instance.composed
                ? 'Lean could not prove this using the declared contracts. Check whether their guarantees are sufficient.'
                : 'Lean could not prove this, and no counterexample was found'
            : obligation.kind === 'nothrow' || obligation.kind === 'nan'
              ? 'Lean could not prove that the divisor is never zero'
              : obligation.kind === 'overflow'
                ? 'Lean could not prove that this result stays small enough for a number to hold exactly'
                : obligation.kind === 'round'
                  ? 'Lean could not prove that this number stays small enough for Math.round to round its quotient exactly'
                  : obligation.kind === 'null'
                    ? 'Lean could not prove that this value is never null'
                    : obligation.kind === 'undefined'
                      ? 'Lean could not prove that this value is never undefined'
                      : obligation.kind === 'tdz'
                        ? `Lean could not prove that \`${obligation.text}\` is initialized before it is read`
                        : obligation.kind === 'falloff'
                          ? 'Lean could not prove that this function always returns a value'
                          : obligation.kind === 'missing'
                            ? 'Lean could not prove that this key is always a property of the object'
                            : obligation.kind === 'inherited'
                              ? 'Lean could not prove that this key never names a property every object inherits'
                              : 'Lean could not prove that this throw is never reached'
        const mapping = instance.binders
          .filter((b) => b.label !== b.name)
          .map((b) => `${b.name} = ${b.label}`)
          .join(', ')
        const stopped = describeNonLinearOps(
          goal.guard,
          goal.claim,
          instance.composed?.binders ?? instance.binders,
        )
        const leanDetail = rejected.message.split('\n').slice(0, 8).join('\n')
        const hints = [
          mapping ? `where ${mapping}` : '',
          stopped
            ? `stopped by: ${stopped} (bound an input with Integer<Min, Max> or pass { proof })`
            : '',
        ]
          .filter(Boolean)
          .join('\n')
        entry.findings.push({
          kind: 'unproved',
          message,
          ...at,
          detail: hints ? `${hints}\n${leanDetail}` : leanDetail,
        })
      }
    }

    const vacuityChecks: {
      entry: LawReport
      site: { file: string; line: number; column: number; text: string }
      law: Law
      checks: Check[]
    }[] = []

    for (const law of laws) {
      if (law.problem || law.mode !== 'run') continue
      const entry = lawReports.get(law)!

      for (const [key, site] of law.expectSites) {
        const reaching = law.instances.flatMap((instance) =>
          instance.obligations
            .filter((o) => o.kind === 'expect' && `${o.file}:${o.line}:${o.column}` === key)
            .map((obligation) => ({ instance, obligation })),
        )

        const vacuous = () =>
          entry.findings.push({
            kind: 'vacuous',
            message: 'this expectation is never reached, so it proves nothing',
            ...site,
          })

        if (!reaching.length) {
          vacuous()
          continue
        }

        const searches = await Promise.all(
          reaching.map(async ({ instance, obligation }) => {
            const defsMap = instance.defs?.length
              ? new Map(instance.defs.map((d) => [d.name, d]))
              : undefined
            return rustBackend
              ? await rustFindInput(instance.binders, obligation.guard, defsMap)
              : findInput(instance.binders, obligation.guard, defsMap)
          }),
        )
        if (searches.some((s) => s.found)) continue

        if (searches.every((s) => s.exhaustive)) vacuous()
        else {
          try {
            const checks = (
              await Promise.all(
                reaching.map(async ({ instance, obligation }) =>
                  rustBackend
                    ? await rustChecksFor(
                        instance.binders,
                        obligation.guard,
                        ir.FALSE,
                        undefined,
                        instance.defs,
                      )
                    : checksFor(
                        instance.binders,
                        obligation.guard,
                        ir.FALSE,
                        undefined,
                        instance.defs,
                      ),
                ),
              )
            ).flat()
            vacuityChecks.push({ entry, site, law, checks })
          } catch (error) {
            if (!(error instanceof TooLarge)) throw error
            entry.notes.push(
              `line ${site.line}: no input satisfying the condition was found by sampling`,
            )
          }
        }
      }
    }

    if (vacuityChecks.length) {
      const uniqueVacuity = new Map<string, { statement: string; defs?: string }>()

      for (const v of vacuityChecks) {
        for (const c of v.checks) {
          const id = checkKey(c.statement, c.defs)

          if (!uniqueVacuity.has(id))
            uniqueVacuity.set(id, { statement: c.statement, ...(c.defs ? { defs: c.defs } : {}) })
        }
      }

      const neverTrue = new Set<string>()
      const freshVacuity: { id: string; statement: string; defs?: string }[] = []

      for (const [id, item] of uniqueVacuity) {
        if (proved.has(keyOf(id))) neverTrue.add(id)
        else freshVacuity.push({ id, ...item })
      }

      if (freshVacuity.length) {
        const vacuityStart = performance.now()
        const groups = new Map<string, typeof freshVacuity>()

        for (const item of freshVacuity) {
          const d = item.defs ?? ''
          let list = groups.get(d)
          if (!list) groups.set(d, (list = []))
          list.push(item)
        }

        await Promise.all(
          [...groups].map(async ([defs, group]) => {
            const stmts = group.map((item) => item.statement)
            const results = rustBackend
              ? await rustProve(lean, FAST_HEADER, stmts, false, defs || undefined)
              : await prove(lean, FAST_HEADER, stmts, undefined, false, defs || undefined)
            group.forEach(({ id }, i) => {
              if (results[i]!.ok) {
                neverTrue.add(id)
                used.add(keyOf(id))
              }
            })
          }),
        )
        report.timings.prove += Math.round(performance.now() - vacuityStart)
      }

      for (const { entry, site, checks } of vacuityChecks) {
        if (checks.every((c) => neverTrue.has(checkKey(c.statement, c.defs)))) {
          entry.findings.push({
            kind: 'vacuous',
            message: 'the condition guarding this expectation is never true, so it proves nothing',
            ...site,
          })
        } else
          entry.notes.push(
            `line ${site.line}: no input satisfying the condition was found by sampling`,
          )
      }
    }

    const executedOnly = new Map<Law, boolean>()

    if (job && execution) {
      const { outcomes, timedOut, workerError } = await execution

      for (const { file } of job.files) {
        const outcome = outcomes.get(file)

        for (const note of outcome?.rerouted ?? []) {
          report.warnings.push(
            `the laws ran against the files TypeScript read, which are not the ones Node would load: ${note.replaceAll(cwd + '/', '').replaceAll(cwd + '\\', '')}`,
          )
        }

        const reason =
          outcome?.error ??
          (outcome
            ? undefined
            : timedOut
              ? `executing the laws took longer than ${RUNTIME_TIMEOUT_MS / 1000} s`
              : (workerError ?? 'the worker that executes laws stopped unexpectedly'))

        if (outcome?.throws) {
          for (const law of candidates.filter(
            (candidate) => candidate.file === file && candidate.mode === 'run',
          )) {
            lawReports.get(law)!.findings.push({
              kind: 'throws',
              message: `the law file throws when it is loaded (${reason})`,
              file: law.file,
              line: law.line,
              column: law.column,
            })
          }
        } else if (outcome?.miscounted) {
          report.errors.push(
            `${displayPath(cwd, file)} registers ${outcome.miscounted.ran} ${outcome.miscounted.ran === 1 ? 'law' : 'laws'} when it runs, but Pudding read ${outcome.miscounted.read} from it; write each law as a plain law() or describe() call`,
          )
        } else if (reason)
          report.warnings.push(
            `${displayPath(cwd, file)} was not compared with the running code: ${reason}`,
          )

        for (const result of outcome?.laws ?? []) {
          const law = candidates.find(
            (candidate) => candidate.file === file && candidate.index === result.index,
          )!
          const entry = lawReports.get(law)!

          if (result.failure) {
            const { kind, inputs, actual, expected, assignment, instanceIndex } = result.failure
            const instance = law.instances[instanceIndex]
            const regression =
              options.regressions && kind === 'counterexample' && instance
                ? regressionTest(law, instance, assignment)
                : undefined
            entry.findings.push({
              kind,
              inputs,
              ...(regression ? { regression } : {}),
              file: law.file,
              line: law.line,
              column: law.column,
              message:
                kind === 'counterexample'
                  ? 'the law fails when executed'
                  : `the running code ${actual ? 'satisfies' : 'violates'} the law for this input, but the model Pudding proved things about ${expected ? 'satisfies' : 'violates'} it; the proof cannot be trusted`,
            })
          }

          if (law.problem && result.executed)
            executedOnly.set(law, result.exhaustive && !law.narrowed)

          if (law.problem && !result.failure && result.modelFails) {
            entry.findings.push({
              kind: 'counterexample',
              inputs: result.modelFails,
              file: law.file,
              line: law.line,
              column: law.column,
              message: 'the law fails when executed',
            })
          }

          if (!law.problem && !entry.findings.length && result.modelFails) {
            entry.findings.push({
              kind: 'mismatch',
              inputs: result.modelFails,
              file: law.file,
              line: law.line,
              column: law.column,
              message:
                'Lean accepted the proof, but evaluating the same model on this input says the law fails; the proof cannot be trusted',
            })
          }
        }
      }
    }

    for (const law of laws) {
      const entry = lawReports.get(law)!
      if (law.mode !== 'run') entry.status = law.mode === 'todo' ? 'todo' : 'skipped'

      if (law.problem) {
        const { kind, message, file, line, column } = law.problem

        if (kind === 'invalid') entry.findings.push({ kind, message, file, line, column })
        else if (!executedOnly.has(law)) {
          entry.findings.push({
            kind,
            message: `${message}; the law could not be executed instead, so nothing was checked`,
            file,
            line,
            column,
          })
        } else {
          entry.status = executedOnly.get(law) ? 'checked' : 'sampled'
          entry.notes.unshift(
            `not proved: ${message} (${displayPath(cwd, file)}:${line}:${column})`,
          )
        }
      }

      if (law.mode === 'run' && !law.problem && law.dependencies) {
        for (const dependency of law.dependencies) {
          const status = lawReports.get(dependency)!.status

          if (status !== 'proved')
            entry.findings.push({
              kind: 'unproved',
              file: law.file,
              line: law.line,
              column: law.column,
              message: `required contract "${dependency.name}" was ${status}`,
            })
        }
      }

      if (entry.findings.length) entry.status = 'failed'

      if (config.strict && (entry.status === 'checked' || entry.status === 'sampled')) {
        entry.status = 'failed'
        entry.findings.push({
          kind: 'unsupported',
          message: 'strict mode requires a proof, and this law was only executed',
          file: law.file,
          line: law.line,
          column: law.column,
        })
      }

      report.counts[entry.status]++
      report.cases += entry.cases
      report.laws.push(entry)
    }

    report.ok = report.counts.failed === 0 && report.errors.length === 0

    if (config.cache !== false) {
      saveProofs(
        known,
        [...used].filter((key) => !proved.has(key)),
      )
      const saved: Cache = { version: CACHE_VERSION, lean: cache.lean }

      if (JSON.stringify(saved) !== JSON.stringify(loadCache(cacheFile))) {
        mkdirSync(dirname(cacheFile), { recursive: true })
        replaceFile(cacheFile, JSON.stringify(saved))
      }
    }

    return finish()
  } catch (error) {
    if (receiptTarget && !receiptWritten) {
      report.ok = false
      report.errors.push(error instanceof Error ? error.message : String(error))

      try {
        writeReceiptNow()
      } catch {}
    }

    throw error
  }
}
