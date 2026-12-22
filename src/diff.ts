import { execFileSync } from 'node:child_process'
import {
  existsSync,
  globSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  writeFileSync,
} from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, isAbsolute, join, matchesGlob, relative, resolve } from 'node:path'

import {
  API,
  compiler,
  compilerProblem,
  ensureCompiler,
  NodeFlags,
  SyntaxKind as K,
  type SourceFile,
} from './compiler.ts'
import { openProject, stripJsonc, type AstNode } from './project.ts'

export type SpecKind = 'law' | 'reference' | 'contract'
export type SpecModifier = 'active' | 'skip' | 'only' | 'todo'
export type EffectiveMode = 'active' | 'skip' | 'todo'

export type ChangeKind =
  | 'kind'
  | 'skip'
  | 'domain'
  | 'guards'
  | 'assertions'
  | 'body'
  | 'actual'
  | 'oracle'
  | 'target'
  | 'ensures'
  | 'proof'
  | 'options'

export interface ChangeDetail {
  kind: ChangeKind
  summary: string
  before?: string | null
  after?: string | null
}

export interface SpecChange {
  status: 'added' | 'removed' | 'modified'
  kind: SpecKind
  name: string
  file: string
  baseLine?: number
  headLine?: number
  baseMode?: EffectiveMode
  headMode?: EffectiveMode
  changes: ChangeDetail[]
}

export interface DependencyChange {
  path: string
  gitStatus: 'modified' | 'added' | 'deleted' | 'renamed' | 'untracked'
  direct: boolean
  via?: string[]
  importedValues: string[]
  importedTypes: string[]
  affectedSpecs: string[]
}

export interface FileDiff {
  file: string
  renamedFrom?: string
  status: 'added' | 'removed' | 'modified' | 'unchanged'
  specs: SpecChange[]
  changedDependencies: DependencyChange[]
  caveats: string[]
}

export interface DiffReport {
  schemaVersion: 1
  base: string
  baseSha: string
  compiler: string
  files: FileDiff[]
  caveats: string[]
  summary: {
    added: number
    removed: number
    modified: number
    filesWithChangedDependencies: number
    totalBaseSpecs: number
    totalHeadSpecs: number
  }
  durationMs: number
}

interface GitChange {
  status: DependencyChange['gitStatus']
  renamedFrom?: string
}

interface GitContext {
  cwd: string
  repoRoot: string
  prefix: string
  baseSha: string
}

interface StaticConfig {
  include: string[]
  exclude: string[]
  tsconfig: string | undefined
  dynamic: boolean
}

interface TsconfigPaths {
  baseDir: string
  baseUrl?: string
  paths: Map<string, string[]>
}

interface ParsedFile {
  sourceFile: SourceFile
  syntaxErrors: string[]
}

interface ImportEntry {
  specifier: string
  isTypeOnly: boolean
  isDynamic: boolean
  isReference: boolean
  values: string[]
  types: string[]
  namespace?: string
  defaultName?: string
  bindings: { local: string; imported: string; isType: boolean }[]
}

interface LocalDecl {
  name: string
  isType: boolean
  canonical: string
  display: string
  refs: Set<string>
  node: AstNode
  sf: SourceFile
}

type ExactDomainShape =
  | { kind: 'intRange'; min: bigint; max: bigint }
  | { kind: 'literalUnion'; members: string[] }
  | { kind: 'tuple'; items: ExactDomainShape[] }

interface ExtractedDomain {
  canonical: string
  display: string
  localTypes: Map<string, { canonical: string; display: string }>
  importedRefs: Set<string>
  exactShape?: ExactDomainShape
}

interface ExtractedGuard {
  kind: 'return' | 'if' | 'else' | 'requires'
  canonical: string
  display: string
}

interface ExtractedAssertion {
  canonical: string
  display: string
  guardPath: string[]
}

interface ExtractedExpr {
  canonical: string
  display: string
}

interface ExtractedSpec {
  kind: SpecKind
  name: string
  key: string
  line: number
  rawModifier: SpecModifier
  inheritedModifier: 'active' | 'skip' | 'only'
  effectiveMode: EffectiveMode
  skippedByOnly: boolean
  domain: ExtractedDomain | null
  guards: ExtractedGuard[]
  assertions: ExtractedAssertion[]
  bodySkeleton?: string
  actual?: ExtractedExpr
  oracle?: ExtractedExpr
  target?: ExtractedExpr
  ensures?: ExtractedExpr | null
  rawContractSpec?: ExtractedExpr
  proof: string | null
  extraOptions: Map<string, ExtractedExpr>
  localHelpers: Map<string, { canonical: string; display: string }>
  referencedImports: Set<string>
  extraArgs?: string[]
}

interface ExtractedFile {
  specs: ExtractedSpec[]
  imports: ImportEntry[]
  caveats: string[]
  hasDynamicImport: boolean
}

const DEFAULT_INCLUDE = ['**/*.law.ts']
const DEFAULT_EXCLUDE = [
  '**/node_modules/**',
  '**/.toolchain/**',
  '**/.git/**',
  '**/dist/**',
  '**/.pudding/**',
  '**/.lab/**',
]
const CONFIG_NAMES = [
  'pudding.config.ts',
  'pudding.config.mts',
  'pudding.config.js',
  'pudding.config.mjs',
]
const PUDDING_SPECIFIERS = new Set(['@bytewaveco/pudding'])
const PUDDING_EXPORTS = new Set(['law', 'reference', 'contract', 'describe', 'domain', 'expect'])
const MAX_GIT_BUFFER = 64 * 1024 * 1024
const CODE_EXTENSIONS = ['.ts', '.tsx', '.mts', '.cts', '.d.ts', '.js', '.jsx', '.mjs', '.cjs']
const TS_EXT_MAP: Record<string, string[]> = {
  '.js': ['.ts', '.tsx', '.d.ts', '.js'],
  '.jsx': ['.tsx', '.jsx'],
  '.mjs': ['.mts', '.d.mts', '.mjs'],
  '.cjs': ['.cts', '.d.cts', '.cjs'],
}
const MANIFEST_FILES = new Set([
  'package.json',
  'package-lock.json',
  'pnpm-lock.yaml',
  'yarn.lock',
  'bun.lock',
  'bun.lockb',
])

const toPosix = (p: string) => p.replaceAll('\\', '/')

function realPathOrResolve(p: string): string {
  try {
    return realpathSync(p)
  } catch {
    return resolve(p)
  }
}

function runGit(cwd: string, args: string[], input?: string): Buffer {
  try {
    return execFileSync('git', args, {
      cwd,
      maxBuffer: MAX_GIT_BUFFER,
      stdio: ['pipe', 'pipe', 'pipe'],
      ...(input !== undefined ? { input } : {}),
    })
  } catch (error) {
    const err = error as { stderr?: Buffer | string; message?: string }
    const detail =
      err.stderr !== undefined
        ? (typeof err.stderr === 'string' ? err.stderr : err.stderr.toString('utf8')).trim()
        : (err.message ?? String(error))
    throw new Error(detail || `git ${args[0] ?? ''} failed`)
  }
}

function resolveGitContext(cwdInput: string, base: string): GitContext {
  if (!base || base.trim() === '') throw new Error('missing base git revision')
  if (base.startsWith('-')) throw new Error(`invalid git revision \`${base}\``)
  const cwd = realPathOrResolve(cwdInput)

  let repoRoot: string
  let prefix: string

  try {
    repoRoot = realPathOrResolve(
      runGit(cwd, ['rev-parse', '--show-toplevel']).toString('utf8').trim(),
    )
    const rel = toPosix(relative(repoRoot, cwd))
    prefix = rel ? rel + '/' : ''
  } catch {
    throw new Error(`not a git repository: ${cwdInput}`)
  }

  let baseSha: string

  try {
    baseSha = runGit(cwd, ['rev-parse', '--verify', '--end-of-options', `${base}^{commit}`])
      .toString('utf8')
      .trim()
  } catch {
    throw new Error(`unknown git revision \`${base}\``)
  }

  return { cwd, repoRoot, prefix, baseSha }
}

function toRepoRel(ctx: GitContext, cwdRel: string): string {
  const clean = toPosix(cwdRel).replace(/^\.\//, '')
  return ctx.prefix ? `${ctx.prefix}${clean}` : clean
}

function fromRepoRel(ctx: GitContext, repoRel: string): string | undefined {
  const normalized = toPosix(repoRel)
  if (!ctx.prefix) return normalized
  if (normalized.startsWith(ctx.prefix)) return normalized.slice(ctx.prefix.length)
  return undefined
}

function displayFromRepoRel(ctx: GitContext, repoRel: string): string {
  const abs = resolve(ctx.repoRoot, repoRel)
  const rel = toPosix(relative(ctx.cwd, abs))
  return rel || '.'
}

function listBaseRepoFiles(ctx: GitContext): Set<string> {
  const out = runGit(ctx.repoRoot, ['ls-tree', '-r', '--name-only', '-z', ctx.baseSha])
  const entries = out.toString('utf8').split('\0').filter(Boolean)
  return new Set(entries.map(toPosix))
}

function readBaseBlobs(
  repoRoot: string,
  baseSha: string,
  repoRelPaths: readonly string[],
): Map<string, string> {
  const result = new Map<string, string>()
  if (!repoRelPaths.length) return result
  const unique = [...new Set(repoRelPaths)]
  const input = unique.map((p) => `${baseSha}:${p}\0`).join('')
  const buf = runGit(repoRoot, ['cat-file', '--batch', '-z'], input)
  let offset = 0

  for (const repoRel of unique) {
    const nl = buf.indexOf(0x0a, offset)
    if (nl < 0) throw new Error(`missing Git object for ${repoRel}`)
    const header = buf.subarray(offset, nl).toString('utf8')
    offset = nl + 1
    const parts = header.split(' ')
    const size = Number(parts[2])

    if (
      parts[1] !== 'blob' ||
      !Number.isSafeInteger(size) ||
      size < 0 ||
      offset + size >= buf.length
    )
      throw new Error(`cannot read Git blob for ${repoRel}`)

    result.set(repoRel, buf.subarray(offset, offset + size).toString('utf8'))
    offset += size + 1
  }

  return result
}

function collectGitChanges(ctx: GitContext): {
  changes: Map<string, GitChange>
  renames: Map<string, string>
  renamedOld: Set<string>
} {
  const changes = new Map<string, GitChange>()
  const renames = new Map<string, string>()
  const renamedOld = new Set<string>()
  const rawDiff = runGit(ctx.repoRoot, ['diff', '--name-status', '-z', '-M', ctx.baseSha]).toString(
    'utf8',
  )
  const tokens = rawDiff.split('\0')

  for (let i = 0; i < tokens.length; i++) {
    const code = tokens[i]
    if (!code) continue
    const lead = code[0]

    if (lead === 'R' || lead === 'C') {
      const oldPath = tokens[++i]
      const newPath = tokens[++i]

      if (oldPath && newPath) {
        const oldNorm = toPosix(oldPath)
        const newNorm = toPosix(newPath)

        if (lead === 'R') {
          changes.set(newNorm, { status: 'renamed', renamedFrom: oldNorm })
          renames.set(newNorm, oldNorm)
          renamedOld.add(oldNorm)
        } else {
          changes.set(newNorm, { status: 'added' })
        }
      }
    } else {
      const filePath = tokens[++i]
      if (!filePath) continue
      const norm = toPosix(filePath)
      const status: GitChange['status'] =
        lead === 'A' ? 'added' : lead === 'D' ? 'deleted' : 'modified'
      changes.set(norm, { status })
    }
  }

  const rawUntracked = runGit(ctx.repoRoot, [
    'ls-files',
    '--others',
    '--exclude-standard',
    '-z',
  ]).toString('utf8')

  for (const entry of rawUntracked.split('\0')) {
    if (!entry) continue
    const norm = toPosix(entry)
    if (!changes.has(norm)) changes.set(norm, { status: 'untracked' })
  }

  return { changes, renames, renamedOld }
}

function matchesConfig(file: string, config: StaticConfig): boolean {
  const posix = toPosix(file)
  const excluded = [...DEFAULT_EXCLUDE, ...config.exclude]
  if (excluded.some((pattern) => matchesGlob(posix, pattern))) return false
  return config.include.some((pattern) => matchesGlob(posix, pattern))
}

function withParsedFiles<T>(
  entries: ReadonlyMap<string, string>,
  fn: (parsed: Map<string, ParsedFile>) => T,
): T {
  if (!entries.size) return fn(new Map())
  const dir = mkdtempSync(join(tmpdir(), 'pudding-diff-'))
  const fileByKey = new Map<string, string>()
  const files: string[] = []
  let seq = 0

  try {
    for (const [key, content] of entries) {
      const ext = key.endsWith('.tsx')
        ? '.tsx'
        : key.endsWith('.mts')
          ? '.mts'
          : key.endsWith('.cts')
            ? '.cts'
            : key.endsWith('.mjs')
              ? '.mjs'
              : key.endsWith('.cjs')
                ? '.cjs'
                : key.endsWith('.jsx')
                  ? '.jsx'
                  : key.endsWith('.js')
                    ? '.js'
                    : '.ts'
      const tempPath = join(dir, `f${seq++}${ext}`)
      writeFileSync(tempPath, content)
      fileByKey.set(key, tempPath)
      files.push(tempPath)
    }

    const tsconfig = join(dir, 'tsconfig.json')
    writeFileSync(
      tsconfig,
      JSON.stringify({
        compilerOptions: {
          target: 'ESNext',
          module: 'Preserve',
          noLib: true,
          types: [],
          noResolve: true,
          skipLibCheck: true,
          noEmit: true,
          allowJs: true,
        },
        files,
      }),
    )

    const api = new API({ cwd: dir })

    try {
      const project = openProject(api, tsconfig)
      if (!project) throw new Error('TypeScript could not parse files for diff')
      const { program } = project
      const parsed = new Map<string, ParsedFile>()

      for (const [key, tempPath] of fileByKey) {
        const sourceFile = program.getSourceFile(tempPath)
        if (!sourceFile) throw new Error(`cannot parse ${key}`)
        const syntaxErrors: string[] = []

        for (const diag of program.getSyntacticDiagnostics(tempPath)) {
          const pos = sourceFile.getLineAndCharacterOfPosition(diag.pos)
          syntaxErrors.push(`line ${pos.line + 1}:${pos.character + 1}: ${diag.text}`)
        }

        parsed.set(key, { sourceFile, syntaxErrors })
      }

      return fn(parsed)
    } finally {
      api.close()
    }
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

function stringLiteralText(node: AstNode | undefined): string | undefined {
  if (!node) return undefined

  if (node.kind === K.StringLiteral || node.kind === K.NoSubstitutionTemplateLiteral)
    return node.text

  return undefined
}

function propertyNameText(node: AstNode | undefined): string | undefined {
  if (!node) return undefined

  if (
    node.kind === K.Identifier ||
    node.kind === K.StringLiteral ||
    node.kind === K.NoSubstitutionTemplateLiteral ||
    node.kind === K.NumericLiteral
  )
    return node.text

  return undefined
}

function extractStaticConfig(sf: SourceFile): StaticConfig {
  const result: StaticConfig = {
    include: [...DEFAULT_INCLUDE],
    exclude: [],
    tsconfig: undefined,
    dynamic: false,
  }
  const statements = sf.statements as readonly AstNode[]

  const readStringArray = (expr: AstNode | undefined): string[] | undefined => {
    if (!expr || expr.kind !== K.ArrayLiteralExpression) return undefined
    const items: string[] = []

    for (const el of expr.elements ?? []) {
      const text = stringLiteralText(el)
      if (text === undefined) return undefined
      items.push(text)
    }

    return items
  }

  for (const stmt of statements) {
    if (stmt.kind !== K.ExportAssignment) continue
    let target = stmt.expression

    if (
      target?.kind === K.CallExpression &&
      target.arguments?.length === 1 &&
      target.arguments[0]?.kind === K.ObjectLiteralExpression
    ) {
      target = target.arguments[0]
    }

    if (target?.kind !== K.ObjectLiteralExpression) {
      result.dynamic = true
      continue
    }

    for (const prop of target.properties ?? []) {
      if (prop.kind !== K.PropertyAssignment) {
        result.dynamic = true
        continue
      }

      const key = propertyNameText(prop.name)

      if (key === 'include') {
        const arr = readStringArray(prop.initializer)

        if (arr) result.include = arr
        else result.dynamic = true
      } else if (key === 'exclude') {
        const arr = readStringArray(prop.initializer)

        if (arr) result.exclude = arr
        else result.dynamic = true
      } else if (key === 'tsconfig') {
        const str = stringLiteralText(prop.initializer)

        if (str !== undefined) result.tsconfig = str
        else result.dynamic = true
      }
    }
  }

  return result
}

function loadTsconfigPaths(tsconfigPath: string): TsconfigPaths | undefined {
  const visited = new Set<string>()
  const paths = new Map<string, string[]>()
  let baseDir = dirname(tsconfigPath)
  let baseUrl: string | undefined

  const visit = (file: string, depth: number) => {
    if (depth > 8 || visited.has(file) || !existsSync(file)) return
    visited.add(file)
    let raw: Record<string, unknown>

    try {
      raw = JSON.parse(stripJsonc(readFileSync(file, 'utf8'))) as Record<string, unknown>
    } catch {
      return
    }

    const dir = dirname(file)
    const ext = raw['extends']
    const extList =
      typeof ext === 'string'
        ? [ext]
        : Array.isArray(ext)
          ? ext.filter((x) => typeof x === 'string')
          : []

    for (const parent of extList) {
      if (parent.startsWith('.') || isAbsolute(parent)) {
        const candidate = resolve(dir, parent.endsWith('.json') ? parent : `${parent}.json`)
        visit(candidate, depth + 1)
      }
    }

    const opts = raw['compilerOptions']

    if (opts && typeof opts === 'object') {
      const co = opts as Record<string, unknown>

      if (typeof co['baseUrl'] === 'string') {
        baseUrl = resolve(dir, co['baseUrl'])
        baseDir = dir
      }

      if (co['paths'] && typeof co['paths'] === 'object') {
        baseDir = dir

        for (const [pattern, targets] of Object.entries(co['paths'] as Record<string, unknown>)) {
          if (Array.isArray(targets)) {
            const strTargets = targets.filter((t): t is string => typeof t === 'string')
            paths.set(pattern, strTargets)
          }
        }
      }
    }
  }

  visit(tsconfigPath, 0)
  if (!paths.size && !baseUrl) return undefined
  return { baseDir, ...(baseUrl ? { baseUrl } : {}), paths }
}

function unwrapParens(node: AstNode): AstNode {
  let cur = node

  while (
    (cur.kind === K.ParenthesizedExpression && cur.expression) ||
    (cur.kind === K.ParenthesizedType && cur.type)
  ) {
    cur = (cur.kind === K.ParenthesizedExpression ? cur.expression : cur.type)!
  }

  return cur
}

function canonicalAst(input: AstNode, replace?: (node: AstNode) => string | undefined): string {
  const node = unwrapParens(input)
  const overridden = replace?.(node)
  if (overridden !== undefined) return overridden

  if (node.kind === K.StringLiteral || node.kind === K.NoSubstitutionTemplateLiteral)
    return `S:${JSON.stringify(node.text ?? '')}`

  if (node.kind === K.NumericLiteral || node.kind === K.BigIntLiteral)
    return `N:${(node.text ?? '').replaceAll('_', '')}`

  if (node.kind === K.Identifier || node.kind === K.PrivateIdentifier) return `I:${node.text ?? ''}`

  if (node.kind === K.RegularExpressionLiteral) return `R:${node.text ?? ''}`

  if (
    node.kind === K.TemplateHead ||
    node.kind === K.TemplateMiddle ||
    node.kind === K.TemplateTail
  )
    return `T${node.kind}:${JSON.stringify(node.rawText ?? node.text ?? '')}`

  const meta: string[] = [String(node.kind)]
  if (node.operator !== undefined) meta.push(`op=${node.operator}`)

  if (node.kind === K.VariableDeclarationList) {
    const declKind =
      node.flags & NodeFlags.Const ? 'const' : node.flags & NodeFlags.Let ? 'let' : 'var'
    meta.push(declKind)
  }

  if (node.isTypeOnly) meta.push('typeOnly')

  if (node.phaseModifier !== undefined && node.phaseModifier !== 0)
    meta.push(`phase=${node.phaseModifier}`)

  const children: string[] = []
  node.forEachChild((child) => {
    children.push(canonicalAst(child as AstNode, replace))
  })

  if (!children.length) return `K(${meta.join(',')})`
  return `(${meta.join(',')}[${children.join(',')}])`
}

function formatNode(node: AstNode, sf: SourceFile): string {
  const start = node.getStart(sf)
  const end = node.end
  const spans: [number, number][] = []

  const collectLiterals = (cur: AstNode) => {
    if (
      cur.kind === K.StringLiteral ||
      cur.kind === K.NoSubstitutionTemplateLiteral ||
      cur.kind === K.TemplateHead ||
      cur.kind === K.TemplateMiddle ||
      cur.kind === K.TemplateTail ||
      cur.kind === K.RegularExpressionLiteral
    ) {
      spans.push([cur.getStart(sf), cur.end])
      return
    }

    cur.forEachChild((child) => {
      collectLiterals(child as AstNode)
    })
  }

  collectLiterals(node)
  spans.sort((a, b) => a[0] - b[0])

  const cleanGap = (segment: string) =>
    segment
      .replace(/\/\*[\s\S]*?\*\//g, ' ')
      .replace(/\/\/[^\n]*/g, ' ')
      .replace(/\s+/g, ' ')

  let out = ''
  let cursor = start

  for (const [litStart, litEnd] of spans) {
    if (litStart > cursor) out += cleanGap(sf.text.slice(cursor, litStart))
    out += sf.text.slice(Math.max(litStart, cursor), litEnd)
    cursor = Math.max(cursor, litEnd)
  }

  if (cursor < end) out += cleanGap(sf.text.slice(cursor, end))
  return out.trim()
}

function truncate(text: string, max = 88): string {
  const single = text.replace(/\s+/g, ' ').trim()
  return single.length <= max ? single : `${single.slice(0, max - 1)}…`
}

function collectIdentifierNames(node: AstNode, into = new Set<string>()): Set<string> {
  const visit = (cur: AstNode) => {
    if (cur.kind === K.Identifier && cur.text) into.add(cur.text)

    cur.forEachChild((child) => {
      visit(child as AstNode)
    })
  }

  visit(node)
  return into
}

function parseIntegerLiteralNode(node: AstNode): bigint | undefined {
  const cur = unwrapParens(node)

  if (cur.kind === K.LiteralType && cur.literal) return parseIntegerLiteralNode(cur.literal)

  if (cur.kind === K.NumericLiteral && cur.text) {
    const raw = cur.text.replaceAll('_', '')
    if (/^\d+$/.test(raw)) return BigInt(raw)
    return undefined
  }

  if (cur.kind === K.PrefixUnaryExpression && cur.operand) {
    const inner = parseIntegerLiteralNode(cur.operand)
    if (inner === undefined) return undefined
    if (cur.operator === K.MinusToken) return -inner
    if (cur.operator === K.PlusToken) return inner
  }

  return undefined
}

function parseExactDomainShape(
  node: AstNode,
  localTypes: ReadonlyMap<string, LocalDecl>,
  seen = new Set<string>(),
): ExactDomainShape | undefined {
  const cur = unwrapParens(node)

  if (cur.kind === K.TypeReference && cur.typeName?.kind === K.Identifier && cur.typeName.text) {
    const name = cur.typeName.text

    if (name === 'Integer' && cur.typeArguments?.length === 2) {
      const min = parseIntegerLiteralNode(cur.typeArguments[0]!)
      const max = parseIntegerLiteralNode(cur.typeArguments[1]!)
      if (min !== undefined && max !== undefined) return { kind: 'intRange', min, max }
      return undefined
    }

    if (!cur.typeArguments?.length && !seen.has(name)) {
      const decl = localTypes.get(name)

      if (decl && decl.node.kind === K.TypeAliasDeclaration && decl.node.type) {
        const nextSeen = new Set(seen)
        nextSeen.add(name)
        return parseExactDomainShape(decl.node.type, localTypes, nextSeen)
      }
    }

    return undefined
  }

  if (cur.kind === K.TupleType && cur.elements?.length) {
    const items: ExactDomainShape[] = []

    for (const el of cur.elements) {
      const parsed = parseExactDomainShape(el, localTypes, seen)
      if (!parsed) return undefined
      items.push(parsed)
    }

    return { kind: 'tuple', items }
  }

  if (cur.kind === K.UnionType && cur.types?.length) {
    const members: string[] = []

    for (const part of cur.types) {
      const member = parsePrimitiveLiteralType(part, localTypes, seen)
      if (!member) return undefined
      members.push(...member)
    }

    return { kind: 'literalUnion', members: [...new Set(members)].sort() }
  }

  const single = parsePrimitiveLiteralType(cur, localTypes, seen)
  if (single) return { kind: 'literalUnion', members: [...new Set(single)].sort() }
  return undefined
}

function parsePrimitiveLiteralType(
  node: AstNode,
  localTypes: ReadonlyMap<string, LocalDecl>,
  seen: Set<string>,
): string[] | undefined {
  const cur = unwrapParens(node)

  if (cur.kind === K.LiteralType && cur.literal) {
    const lit = cur.literal

    if (lit.kind === K.StringLiteral || lit.kind === K.NoSubstitutionTemplateLiteral)
      return [JSON.stringify(lit.text ?? '')]

    if (lit.kind === K.NumericLiteral || lit.kind === K.BigIntLiteral)
      return [(lit.text ?? '').replaceAll('_', '')]

    if (lit.kind === K.TrueKeyword) return ['true']
    if (lit.kind === K.FalseKeyword) return ['false']
    if (lit.kind === K.NullKeyword) return ['null']

    if (lit.kind === K.PrefixUnaryExpression) {
      const num = parseIntegerLiteralNode(lit)
      if (num !== undefined) return [String(num)]
    }

    return undefined
  }

  if (cur.kind === K.UndefinedKeyword) return ['undefined']
  if (cur.kind === K.NullKeyword) return ['null']
  if (cur.kind === K.BooleanKeyword) return ['false', 'true']

  if (cur.kind === K.TypeReference && cur.typeName?.kind === K.Identifier && cur.typeName.text) {
    const name = cur.typeName.text

    if (!cur.typeArguments?.length && !seen.has(name)) {
      const decl = localTypes.get(name)

      if (decl && decl.node.kind === K.TypeAliasDeclaration && decl.node.type) {
        const nextSeen = new Set(seen)
        nextSeen.add(name)
        const nested = parseExactDomainShape(decl.node.type, localTypes, nextSeen)
        if (nested?.kind === 'literalUnion') return nested.members
      }
    }
  }

  return undefined
}

function compareExactDomainShapes(
  before: ExactDomainShape | undefined,
  after: ExactDomainShape | undefined,
): string | undefined {
  if (!before || !after) return undefined

  if (before.kind === 'intRange' && after.kind === 'intRange') {
    if (before.min === after.min && before.max === after.max) return undefined

    if (after.min >= before.min && after.max <= before.max)
      return `integer bounds narrowed (${before.min}..${before.max} -> ${after.min}..${after.max})`

    if (after.min <= before.min && after.max >= before.max)
      return `integer bounds widened (${before.min}..${before.max} -> ${after.min}..${after.max})`

    return `integer bounds shifted (${before.min}..${before.max} -> ${after.min}..${after.max})`
  }

  if (before.kind === 'literalUnion' && after.kind === 'literalUnion') {
    const beforeSet = new Set(before.members)
    const afterSet = new Set(after.members)
    const added = after.members.filter((m) => !beforeSet.has(m))
    const removed = before.members.filter((m) => !afterSet.has(m))
    const parts: string[] = []
    if (added.length) parts.push(`added ${added.join(', ')}`)
    if (removed.length) parts.push(`removed ${removed.join(', ')}`)
    return parts.length ? `literal union members changed (${parts.join('; ')})` : undefined
  }

  if (
    before.kind === 'tuple' &&
    after.kind === 'tuple' &&
    before.items.length === after.items.length
  ) {
    const notes: string[] = []

    for (let i = 0; i < before.items.length; i++) {
      const detail = compareExactDomainShapes(before.items[i], after.items[i])
      if (detail) notes.push(`element ${i}: ${detail}`)
    }

    return notes.length ? notes.join('; ') : undefined
  }

  return undefined
}

function extractImports(sf: SourceFile): {
  imports: ImportEntry[]
  puddingBindings: Map<string, string>
  puddingNamespaces: Set<string>
  hasPuddingImport: boolean
  importedByLocal: Map<string, { specifier: string; isType: boolean }>
  hasDynamicImport: boolean
} {
  const imports: ImportEntry[] = []
  const puddingBindings = new Map<string, string>()
  const puddingNamespaces = new Set<string>()
  const importedByLocal = new Map<string, { specifier: string; isType: boolean }>()
  let hasPuddingImport = false
  let hasDynamicImport = false

  const isPuddingSpec = (spec: string) =>
    PUDDING_SPECIFIERS.has(spec) || spec.startsWith('@bytewaveco/pudding/')

  for (const stmt of sf.statements as readonly AstNode[]) {
    if (stmt.kind === K.ImportDeclaration) {
      const specifier = stringLiteralText(stmt.moduleSpecifier)
      if (!specifier) continue
      const clause = stmt.importClause
      const clauseTypeOnly = clause?.phaseModifier === K.TypeKeyword || clause?.isTypeOnly === true
      const values: string[] = []
      const types: string[] = []
      const bindings: ImportEntry['bindings'] = []
      let defaultName: string | undefined
      let namespace: string | undefined

      if (clause?.name?.text) {
        defaultName = clause.name.text

        if (clauseTypeOnly) types.push(defaultName)
        else values.push(defaultName)

        bindings.push({ local: defaultName, imported: 'default', isType: clauseTypeOnly })
      }

      const named = clause?.namedBindings

      if (named?.kind === K.NamespaceImport && named.name?.text) {
        namespace = named.name.text

        if (clauseTypeOnly) types.push(`* as ${namespace}`)
        else values.push(`* as ${namespace}`)

        bindings.push({ local: namespace, imported: '*', isType: clauseTypeOnly })

        if (isPuddingSpec(specifier)) {
          hasPuddingImport = true
          puddingNamespaces.add(namespace)
        }
      } else if (named?.kind === K.NamedImports) {
        for (const el of named.elements ?? []) {
          const local = el.name?.text
          if (!local) continue
          const imported = el.propertyName?.text ?? local
          const isType = clauseTypeOnly || el.isTypeOnly === true

          if (isType) types.push(local)
          else values.push(local)

          bindings.push({ local, imported, isType })

          if (isPuddingSpec(specifier)) {
            hasPuddingImport = true
            if (PUDDING_EXPORTS.has(imported)) puddingBindings.set(local, imported)
          }
        }
      }

      if (isPuddingSpec(specifier)) hasPuddingImport = true

      for (const b of bindings) {
        importedByLocal.set(b.local, { specifier, isType: b.isType })
      }

      imports.push({
        specifier,
        isTypeOnly: clauseTypeOnly || (values.length === 0 && types.length > 0),
        isDynamic: false,
        isReference: false,
        values,
        types,
        ...(namespace ? { namespace } : {}),
        ...(defaultName ? { defaultName } : {}),
        bindings,
      })
    } else if (stmt.kind === K.ExportDeclaration && stmt.moduleSpecifier) {
      const specifier = stringLiteralText(stmt.moduleSpecifier)
      if (!specifier) continue
      const values: string[] = []
      const types: string[] = []
      const isTypeOnly = stmt.isTypeOnly === true

      if (stmt.exportClause?.kind === K.NamedExports) {
        for (const el of stmt.exportClause.elements ?? []) {
          const name = el.name?.text
          if (!name) continue

          if (isTypeOnly || el.isTypeOnly) types.push(name)
          else values.push(name)
        }
      }

      imports.push({
        specifier,
        isTypeOnly: isTypeOnly || (values.length === 0 && types.length > 0),
        isDynamic: false,
        isReference: false,
        values,
        types,
        bindings: [],
      })
    } else if (
      K.ImportEqualsDeclaration !== undefined &&
      stmt.kind === K.ImportEqualsDeclaration &&
      stmt.moduleReference?.kind === K.ExternalModuleReference
    ) {
      const specifier = stringLiteralText(stmt.moduleReference.expression)
      if (!specifier) continue
      const local = stmt.name?.text
      const bindings = local ? [{ local, imported: '*', isType: false }] : []
      if (local) importedByLocal.set(local, { specifier, isType: false })
      imports.push({
        specifier,
        isTypeOnly: false,
        isDynamic: false,
        isReference: false,
        values: local ? [local] : [],
        types: [],
        bindings,
      })
    }
  }

  const visitNested = (node: AstNode) => {
    if (
      K.ImportType !== undefined &&
      node.kind === K.ImportType &&
      node.argument?.kind === K.LiteralType
    ) {
      const specifier = stringLiteralText(node.argument.literal)

      if (specifier) {
        imports.push({
          specifier,
          isTypeOnly: true,
          isDynamic: false,
          isReference: false,
          values: [],
          types: [],
          bindings: [],
        })
      }
    } else if (node.kind === K.CallExpression && node.expression?.kind === K.ImportKeyword) {
      const specifier = stringLiteralText(node.arguments?.[0])

      if (specifier) {
        imports.push({
          specifier,
          isTypeOnly: false,
          isDynamic: true,
          isReference: false,
          values: [],
          types: [],
          bindings: [],
        })
      } else {
        hasDynamicImport = true
      }
    }

    node.forEachChild((child) => {
      visitNested(child as AstNode)
    })
  }

  visitNested(sf as AstNode)

  for (const match of sf.text.matchAll(
    /^[ \t]*\/\/\/[ \t]*<reference[ \t]+path[ \t]*=[ \t]*["']([^"']+)["']/gm,
  )) {
    const refPath = match[1]

    if (refPath) {
      imports.push({
        specifier: refPath,
        isTypeOnly: false,
        isDynamic: false,
        isReference: true,
        values: [],
        types: [],
        bindings: [],
      })
    }
  }

  return {
    imports,
    puddingBindings,
    puddingNamespaces,
    hasPuddingImport,
    importedByLocal,
    hasDynamicImport,
  }
}

function collectScopeDecls(
  statements: readonly AstNode[],
  sf: SourceFile,
  parentTypes: ReadonlyMap<string, LocalDecl>,
  parentValues: ReadonlyMap<string, LocalDecl>,
): { localTypes: Map<string, LocalDecl>; localValues: Map<string, LocalDecl> } {
  const localTypes = new Map(parentTypes)
  const localValues = new Map(parentValues)

  for (const stmt of statements) {
    if (
      (stmt.kind === K.TypeAliasDeclaration ||
        stmt.kind === K.InterfaceDeclaration ||
        stmt.kind === K.EnumDeclaration) &&
      stmt.name?.text
    ) {
      const name = stmt.name.text
      const refs = collectIdentifierNames(stmt)
      refs.delete(name)
      const decl: LocalDecl = {
        name,
        isType: true,
        canonical: canonicalAst(stmt),
        display: formatNode(stmt, sf),
        refs,
        node: stmt,
        sf,
      }
      localTypes.set(name, decl)
      if (stmt.kind === K.EnumDeclaration) localValues.set(name, { ...decl, isType: false })
    } else if (stmt.kind === K.FunctionDeclaration && stmt.name?.text) {
      const name = stmt.name.text
      const refs = collectIdentifierNames(stmt)
      refs.delete(name)
      localValues.set(name, {
        name,
        isType: false,
        canonical: canonicalAst(stmt),
        display: formatNode(stmt, sf),
        refs,
        node: stmt,
        sf,
      })
    } else if (stmt.kind === K.VariableStatement && stmt.declarationList?.declarations) {
      for (const declNode of stmt.declarationList.declarations) {
        if (declNode.name?.kind === K.Identifier && declNode.name.text) {
          const name = declNode.name.text
          const refs = declNode.initializer
            ? collectIdentifierNames(declNode.initializer)
            : new Set<string>()
          refs.delete(name)
          localValues.set(name, {
            name,
            isType: false,
            canonical: canonicalAst(declNode),
            display: formatNode(declNode, sf),
            refs,
            node: declNode,
            sf,
          })
        }
      }
    }
  }

  return { localTypes, localValues }
}

function closeLocalDecls(
  seeds: ReadonlySet<string>,
  table: ReadonlyMap<string, LocalDecl>,
  importedByLocal: ReadonlyMap<string, { specifier: string; isType: boolean }>,
): { locals: Map<string, { canonical: string; display: string }>; imports: Set<string> } {
  const locals = new Map<string, { canonical: string; display: string }>()
  const imports = new Set<string>()
  const queue = [...seeds]
  const seen = new Set<string>()

  while (queue.length) {
    const name = queue.pop()!
    if (seen.has(name)) continue
    seen.add(name)
    const decl = table.get(name)

    if (decl) {
      locals.set(name, { canonical: decl.canonical, display: decl.display })
      for (const ref of decl.refs) if (!seen.has(ref)) queue.push(ref)
    } else if (importedByLocal.has(name)) {
      imports.add(name)
    }
  }

  return { locals, imports }
}

function resolvePuddingTarget(
  expr: AstNode | undefined,
  bindings: ReadonlyMap<string, string>,
  namespaces: ReadonlySet<string>,
  hasPuddingImport: boolean,
): { target: string; modifier?: string } | undefined {
  if (!expr) return undefined

  const lookup = (ident: string): string | undefined => {
    if (hasPuddingImport) return bindings.get(ident)
    return PUDDING_EXPORTS.has(ident) ? ident : undefined
  }

  if (expr.kind === K.Identifier && expr.text) {
    const target = lookup(expr.text)
    return target ? { target } : undefined
  }

  if (expr.kind === K.PropertyAccessExpression && expr.name?.text) {
    const prop = expr.name.text
    const inner = expr.expression

    if (inner?.kind === K.Identifier && inner.text) {
      if (namespaces.has(inner.text) && PUDDING_EXPORTS.has(prop)) return { target: prop }
      const target = lookup(inner.text)
      if (target) return { target, modifier: prop }
    } else if (
      inner?.kind === K.PropertyAccessExpression &&
      inner.expression?.kind === K.Identifier &&
      inner.expression.text &&
      namespaces.has(inner.expression.text) &&
      inner.name?.text &&
      PUDDING_EXPORTS.has(inner.name.text)
    ) {
      return { target: inner.name.text, modifier: prop }
    }
  }

  return undefined
}

function isFunctionLike(node: AstNode | undefined): boolean {
  return node?.kind === K.ArrowFunction || node?.kind === K.FunctionExpression
}

function isPureEarlyReturn(stmt: AstNode | undefined): boolean {
  if (!stmt) return false
  if (stmt.kind === K.ReturnStatement) return true

  if (stmt.kind === K.Block) {
    const list = stmt.statements ?? []
    return list.length === 1 && list[0]?.kind === K.ReturnStatement
  }

  return false
}

function extractOptionsObject(
  node: AstNode | undefined,
  sf: SourceFile,
  skipKeys = new Set<string>(),
): { proof: string | null; extraOptions: Map<string, ExtractedExpr>; refs: Set<string> } {
  let proof: string | null = null
  const extraOptions = new Map<string, ExtractedExpr>()
  const refs = new Set<string>()
  if (!node) return { proof, extraOptions, refs }

  if (node.kind !== K.ObjectLiteralExpression) {
    extraOptions.set('$options', { canonical: canonicalAst(node), display: formatNode(node, sf) })
    collectIdentifierNames(node, refs)
    return { proof, extraOptions, refs }
  }

  for (const prop of node.properties ?? []) {
    if (prop.kind === K.PropertyAssignment) {
      const key = propertyNameText(prop.name)
      if (!key || skipKeys.has(key)) continue
      const init = prop.initializer

      if (key === 'proof') {
        const text = stringLiteralText(init)

        if (text !== undefined) proof = text
        else if (init) {
          extraOptions.set('proof', {
            canonical: canonicalAst(init),
            display: formatNode(init, sf),
          })
          collectIdentifierNames(init, refs)
        }
      } else if (init) {
        extraOptions.set(key, {
          canonical: canonicalAst(init),
          display: formatNode(init, sf),
        })
        collectIdentifierNames(init, refs)
      }
    } else if (prop.kind === K.ShorthandPropertyAssignment && prop.name?.text) {
      const key = prop.name.text
      if (skipKeys.has(key)) continue
      extraOptions.set(key, { canonical: canonicalAst(prop), display: formatNode(prop, sf) })
      refs.add(key)
    } else {
      const key = `$prop:${formatNode(prop, sf)}`
      extraOptions.set(key, { canonical: canonicalAst(prop), display: formatNode(prop, sf) })
      collectIdentifierNames(prop, refs)
    }
  }

  return { proof, extraOptions, refs }
}

function extractFileSpecs(sf: SourceFile, syntaxErrors: string[]): ExtractedFile {
  const {
    imports,
    puddingBindings,
    puddingNamespaces,
    hasPuddingImport,
    importedByLocal,
    hasDynamicImport,
  } = extractImports(sf)
  const caveats: string[] = []
  if (syntaxErrors.length) caveats.push(`syntax error in file (${syntaxErrors[0]})`)

  if (hasDynamicImport)
    caveats.push('file contains a dynamic import() with a non-literal specifier')

  const specs: ExtractedSpec[] = []
  const nameCounts = new Map<string, number>()

  const isPuddingCall = (node: AstNode | undefined, expected: string): boolean => {
    if (!node || node.kind !== K.CallExpression) return false
    const resolved = resolvePuddingTarget(
      node.expression,
      puddingBindings,
      puddingNamespaces,
      hasPuddingImport,
    )
    return resolved?.target === expected && resolved.modifier === undefined
  }

  const isExpectRootCall = (node: AstNode): boolean => {
    let cur: AstNode | undefined = node

    while (cur) {
      if (cur.kind === K.CallExpression) {
        if (isPuddingCall(cur, 'expect')) return true
        cur = cur.expression
      } else if (cur.kind === K.PropertyAccessExpression) {
        cur = cur.expression
      } else {
        return false
      }
    }

    return false
  }

  const containsExpect = (node: AstNode | undefined): boolean => {
    if (!node) return false
    let found = false

    const visit = (cur: AstNode) => {
      if (found) return
      if (isFunctionLike(cur)) return

      if (cur.kind === K.CallExpression && isExpectRootCall(cur)) {
        found = true
        return
      }

      cur.forEachChild((child) => {
        visit(child as AstNode)
      })
    }

    visit(node)
    return found
  }

  const extractDomainArg = (
    domainArg: AstNode | undefined,
    localTypes: ReadonlyMap<string, LocalDecl>,
    localValues: ReadonlyMap<string, LocalDecl>,
  ): ExtractedDomain | null => {
    if (!domainArg) return null

    if (isPuddingCall(domainArg, 'domain') && domainArg.typeArguments?.[0]) {
      const typeNode = domainArg.typeArguments[0]
      const refs = collectIdentifierNames(typeNode)
      const closed = closeLocalDecls(refs, localTypes, importedByLocal)
      const exactShape = parseExactDomainShape(typeNode, localTypes)
      return {
        canonical: canonicalAst(typeNode),
        display: formatNode(typeNode, sf),
        localTypes: closed.locals,
        importedRefs: closed.imports,
        ...(exactShape ? { exactShape } : {}),
      }
    }

    const refs = collectIdentifierNames(domainArg)
    const closedTypes = closeLocalDecls(refs, localTypes, importedByLocal)
    const closedValues = closeLocalDecls(refs, localValues, importedByLocal)
    const mergedLocals = new Map([...closedTypes.locals, ...closedValues.locals])
    const mergedImports = new Set([...closedTypes.imports, ...closedValues.imports])
    let exactShape: ExactDomainShape | undefined

    if (domainArg.kind === K.Identifier && domainArg.text) {
      const valDecl = localValues.get(domainArg.text)

      if (valDecl?.node.initializer && isPuddingCall(valDecl.node.initializer, 'domain')) {
        const typeArg = valDecl.node.initializer.typeArguments?.[0]
        if (typeArg) exactShape = parseExactDomainShape(typeArg, localTypes)
      }
    }

    return {
      canonical: canonicalAst(domainArg),
      display: formatNode(domainArg, sf),
      localTypes: mergedLocals,
      importedRefs: mergedImports,
      ...(exactShape ? { exactShape } : {}),
    }
  }

  const scanNonTopLevelSpecs = (node: AstNode) => {
    const visit = (cur: AstNode) => {
      if (cur.kind === K.CallExpression) {
        const target = resolvePuddingTarget(
          cur.expression,
          puddingBindings,
          puddingNamespaces,
          hasPuddingImport,
        )

        if (
          target &&
          (target.target === 'law' ||
            target.target === 'reference' ||
            target.target === 'contract' ||
            target.target === 'describe')
        ) {
          const pos = sf.getLineAndCharacterOfPosition(cur.getStart(sf))
          caveats.push(
            `dynamic or conditional ${target.target}() call at line ${pos.line + 1} cannot be statically enumerated`,
          )
          return
        }
      }

      cur.forEachChild((child) => {
        visit(child as AstNode)
      })
    }

    visit(node)
  }

  const walkBlock = (
    statements: readonly AstNode[],
    path: string[],
    inherited: 'active' | 'skip' | 'only',
    parentTypes: ReadonlyMap<string, LocalDecl>,
    parentValues: ReadonlyMap<string, LocalDecl>,
  ) => {
    const { localTypes, localValues } = collectScopeDecls(statements, sf, parentTypes, parentValues)

    for (const stmt of statements) {
      if (stmt.kind !== K.ExpressionStatement) {
        if (
          stmt.kind === K.IfStatement ||
          stmt.kind === K.ForStatement ||
          stmt.kind === K.ForOfStatement ||
          stmt.kind === K.ForInStatement ||
          stmt.kind === K.WhileStatement ||
          stmt.kind === K.DoStatement ||
          stmt.kind === K.SwitchStatement ||
          stmt.kind === K.Block
        ) {
          scanNonTopLevelSpecs(stmt)
        }

        continue
      }

      const call = stmt.expression
      if (!call || call.kind !== K.CallExpression) continue
      const resolved = resolvePuddingTarget(
        call.expression,
        puddingBindings,
        puddingNamespaces,
        hasPuddingImport,
      )
      if (!resolved) continue
      const { target, modifier } = resolved

      if (
        target !== 'law' &&
        target !== 'reference' &&
        target !== 'contract' &&
        target !== 'describe'
      )
        continue

      const args = call.arguments ?? []
      const rawName = stringLiteralText(args[0])
      const pos = sf.getLineAndCharacterOfPosition(call.getStart(sf))

      if (rawName === undefined) {
        caveats.push(
          `${target}() at line ${pos.line + 1} uses a non-literal name and cannot be matched statically`,
        )
        continue
      }

      const rawModifier: SpecModifier =
        modifier === 'skip'
          ? 'skip'
          : modifier === 'only'
            ? 'only'
            : modifier === 'todo'
              ? 'todo'
              : 'active'
      const combinedInherited: 'active' | 'skip' | 'only' =
        rawModifier === 'skip' || inherited === 'skip'
          ? 'skip'
          : rawModifier === 'only' || inherited === 'only'
            ? 'only'
            : 'active'

      if (target === 'describe') {
        const bodyArg = args[1]

        if (isFunctionLike(bodyArg) && bodyArg?.body?.kind === K.Block) {
          walkBlock(
            bodyArg.body.statements ?? [],
            [...path, rawName],
            combinedInherited,
            localTypes,
            localValues,
          )
        }

        continue
      }

      const fullName = [...path, rawName].join(' > ')
      const seenCount = (nameCounts.get(fullName) ?? 0) + 1
      nameCounts.set(fullName, seenCount)
      const key = seenCount === 1 ? fullName : `${fullName}#${seenCount}`
      const effectiveMode: EffectiveMode =
        rawModifier === 'todo' ? 'todo' : combinedInherited === 'skip' ? 'skip' : 'active'

      const baseSpec: ExtractedSpec = {
        kind: target,
        name: fullName,
        key,
        line: pos.line + 1,
        rawModifier,
        inheritedModifier: combinedInherited,
        effectiveMode,
        skippedByOnly: false,
        domain: null,
        guards: [],
        assertions: [],
        proof: null,
        extraOptions: new Map(),
        localHelpers: new Map(),
        referencedImports: new Set(),
      }

      if (rawModifier === 'todo') {
        specs.push(baseSpec)
        continue
      }

      const bodyRefs = new Set<string>()

      if (target === 'law') {
        const hasDomain =
          isPuddingCall(args[1], 'domain') ||
          (args.length >= 3 && !isFunctionLike(args[1]) && isFunctionLike(args[2]))
        const domainNode = hasDomain ? args[1] : undefined
        const callback = hasDomain ? args[2] : args[1]
        const optionsNode = hasDomain ? args[3] : args[2]
        const extraStart = hasDomain ? 4 : 3

        if (args.length > extraStart) {
          baseSpec.extraArgs = args.slice(extraStart).map((a) => canonicalAst(a))
        }

        baseSpec.domain = extractDomainArg(domainNode, localTypes, localValues)
        const opts = extractOptionsObject(optionsNode, sf)
        baseSpec.proof = opts.proof
        baseSpec.extraOptions = opts.extraOptions
        for (const r of opts.refs) bodyRefs.add(r)

        if (callback) {
          collectIdentifierNames(callback, bodyRefs)
          const guardNodes = new Set<AstNode>()
          const assertionNodes = new Set<AstNode>()

          const walkBody = (node: AstNode, activeGuards: string[]) => {
            if (isFunctionLike(node) && node !== callback) return

            if (node.kind === K.IfStatement && node.expression) {
              const condCanonical = canonicalAst(node.expression)
              const condDisplay = formatNode(node.expression, sf)
              const thenPureReturn = isPureEarlyReturn(node.thenStatement)
              const thenHasExpect = containsExpect(node.thenStatement)
              const elseHasExpect = containsExpect(node.elseStatement)

              if (thenPureReturn && !thenHasExpect) {
                baseSpec.guards.push({
                  kind: 'return',
                  canonical: condCanonical,
                  display: condDisplay,
                })
                guardNodes.add(node.expression)

                if (node.elseStatement) {
                  walkBody(node.elseStatement, [...activeGuards, `!return:${condCanonical}`])
                }

                return
              }

              if (thenHasExpect || elseHasExpect) {
                guardNodes.add(node.expression)

                if (thenHasExpect && node.thenStatement) {
                  baseSpec.guards.push({
                    kind: 'if',
                    canonical: condCanonical,
                    display: condDisplay,
                  })
                  walkBody(node.thenStatement, [...activeGuards, `if:${condCanonical}`])
                }

                if (node.elseStatement) {
                  if (node.elseStatement.kind === K.IfStatement) {
                    walkBody(node.elseStatement, [...activeGuards, `else:${condCanonical}`])
                  } else if (elseHasExpect) {
                    baseSpec.guards.push({
                      kind: 'else',
                      canonical: condCanonical,
                      display: condDisplay,
                    })
                    walkBody(node.elseStatement, [...activeGuards, `else:${condCanonical}`])
                  }
                }

                return
              }
            }

            if (node.kind === K.CallExpression && isExpectRootCall(node)) {
              assertionNodes.add(node)
              baseSpec.assertions.push({
                canonical: canonicalAst(node),
                display: formatNode(node, sf),
                guardPath: [...activeGuards],
              })
              return
            }

            if (node.kind === K.Block && node.statements) {
              const running = [...activeGuards]

              for (const child of node.statements) {
                if (
                  child.kind === K.IfStatement &&
                  child.expression &&
                  isPureEarlyReturn(child.thenStatement) &&
                  !containsExpect(child.thenStatement)
                ) {
                  const condCanonical = canonicalAst(child.expression)
                  const condDisplay = formatNode(child.expression, sf)
                  baseSpec.guards.push({
                    kind: 'return',
                    canonical: condCanonical,
                    display: condDisplay,
                  })
                  guardNodes.add(child.expression)
                  running.push(`return:${condCanonical}`)

                  if (child.elseStatement) {
                    walkBody(child.elseStatement, [...running])
                  }

                  continue
                }

                walkBody(child, running)
              }

              return
            }

            node.forEachChild((child) => {
              walkBody(child as AstNode, activeGuards)
            })
          }

          if (callback.body) walkBody(callback.body, [])

          const earlyReturnIfs = new Set<AstNode>()
          const wrappingGuardIfs = new Set<AstNode>()

          const markGuardIfs = (node: AstNode) => {
            if (isFunctionLike(node) && node !== callback) return

            if (node.kind === K.IfStatement && node.expression && guardNodes.has(node.expression)) {
              if (isPureEarlyReturn(node.thenStatement) && !node.elseStatement)
                earlyReturnIfs.add(node)
              else if (!node.elseStatement && containsExpect(node.thenStatement))
                wrappingGuardIfs.add(node)
            }

            node.forEachChild((child) => {
              markGuardIfs(child as AstNode)
            })
          }

          if (callback.body) markGuardIfs(callback.body)

          const skeletonReplace = (n: AstNode): string | undefined => {
            if (assertionNodes.has(n)) return 'EXPECT_HOLE'
            if (guardNodes.has(n)) return 'GUARD_HOLE'
            if (earlyReturnIfs.has(n)) return ''

            if (wrappingGuardIfs.has(n) && n.thenStatement) {
              const inner = n.thenStatement

              if (inner.kind === K.Block && inner.statements) {
                const parts = inner.statements
                  .map((s) => canonicalAst(s, skeletonReplace))
                  .filter(Boolean)
                return parts.join(';')
              }

              return canonicalAst(inner, skeletonReplace)
            }

            if (n.kind === K.Block && n.statements) {
              const parts = n.statements
                .map((s) => canonicalAst(s, skeletonReplace))
                .filter(Boolean)
              return `BLOCK[${parts.join(';')}]`
            }

            return undefined
          }

          baseSpec.bodySkeleton = canonicalAst(callback, skeletonReplace)
        }
      } else if (target === 'reference') {
        const domainNode = args[1]
        const actualNode = args[2]
        const oracleNode = args[3]
        const optionsNode = args[4]

        if (args.length > 5) baseSpec.extraArgs = args.slice(5).map((a) => canonicalAst(a))

        baseSpec.domain = extractDomainArg(domainNode, localTypes, localValues)

        if (actualNode) {
          baseSpec.actual = {
            canonical: canonicalAst(actualNode),
            display: formatNode(actualNode, sf),
          }
          collectIdentifierNames(actualNode, bodyRefs)
        }

        if (oracleNode) {
          baseSpec.oracle = {
            canonical: canonicalAst(oracleNode),
            display: formatNode(oracleNode, sf),
          }
          collectIdentifierNames(oracleNode, bodyRefs)
        }

        const opts = extractOptionsObject(optionsNode, sf)
        baseSpec.proof = opts.proof
        baseSpec.extraOptions = opts.extraOptions
        for (const r of opts.refs) bodyRefs.add(r)
      } else if (target === 'contract') {
        const domainNode = args[1]
        const fnNode = args[2]
        const specNode = args[3]
        const optionsNode = args[4]

        if (args.length > 5) baseSpec.extraArgs = args.slice(5).map((a) => canonicalAst(a))

        baseSpec.domain = extractDomainArg(domainNode, localTypes, localValues)

        if (fnNode) {
          baseSpec.target = {
            canonical: canonicalAst(fnNode),
            display: formatNode(fnNode, sf),
          }
          collectIdentifierNames(fnNode, bodyRefs)
        }

        let resolvedSpecNode = specNode

        if (specNode?.kind === K.Identifier && specNode.text) {
          bodyRefs.add(specNode.text)
          const decl = localValues.get(specNode.text)

          if (decl?.node.initializer?.kind === K.ObjectLiteralExpression)
            resolvedSpecNode = decl.node.initializer
        }

        if (resolvedSpecNode?.kind === K.ObjectLiteralExpression) {
          let ensures: ExtractedExpr | null = null

          const resolveContractExpr = (exprNode: AstNode): ExtractedExpr => {
            if (exprNode.kind === K.Identifier && exprNode.text) {
              const decl = localValues.get(exprNode.text)

              if (decl) {
                for (const r of decl.refs) bodyRefs.add(r)
                return { canonical: decl.canonical, display: decl.display }
              }
            }

            collectIdentifierNames(exprNode, bodyRefs)
            return { canonical: canonicalAst(exprNode), display: formatNode(exprNode, sf) }
          }

          for (const prop of resolvedSpecNode.properties ?? []) {
            if (prop.kind === K.PropertyAssignment) {
              const key = propertyNameText(prop.name)

              if (key === 'requires' && prop.initializer) {
                const resolved = resolveContractExpr(prop.initializer)
                baseSpec.guards.push({ kind: 'requires', ...resolved })
              } else if (key === 'ensures' && prop.initializer) {
                ensures = resolveContractExpr(prop.initializer)
              }
            } else if (prop.kind === K.MethodDeclaration) {
              const key = propertyNameText(prop.name)

              if (key === 'requires') {
                baseSpec.guards.push({
                  kind: 'requires',
                  canonical: canonicalAst(prop),
                  display: formatNode(prop, sf),
                })
                collectIdentifierNames(prop, bodyRefs)
              } else if (key === 'ensures') {
                ensures = {
                  canonical: canonicalAst(prop),
                  display: formatNode(prop, sf),
                }
                collectIdentifierNames(prop, bodyRefs)
              }
            } else if (prop.kind === K.ShorthandPropertyAssignment && prop.name?.text) {
              const key = prop.name.text

              if (key === 'requires') {
                const resolved = resolveContractExpr(prop.name)
                baseSpec.guards.push({ kind: 'requires', ...resolved })
              } else if (key === 'ensures') {
                ensures = resolveContractExpr(prop.name)
              }
            }
          }

          baseSpec.ensures = ensures
          const inlineOpts = extractOptionsObject(
            resolvedSpecNode,
            sf,
            new Set(['requires', 'ensures']),
          )
          baseSpec.proof = inlineOpts.proof
          baseSpec.extraOptions = inlineOpts.extraOptions
          for (const r of inlineOpts.refs) bodyRefs.add(r)
        } else if (resolvedSpecNode) {
          baseSpec.rawContractSpec = {
            canonical: canonicalAst(resolvedSpecNode),
            display: formatNode(resolvedSpecNode, sf),
          }
          collectIdentifierNames(resolvedSpecNode, bodyRefs)
        }

        if (optionsNode) {
          const opts = extractOptionsObject(optionsNode, sf)
          if (opts.proof !== null) baseSpec.proof = opts.proof
          for (const [k, v] of opts.extraOptions) baseSpec.extraOptions.set(k, v)
          for (const r of opts.refs) bodyRefs.add(r)
        }
      }

      const closedHelpers = closeLocalDecls(bodyRefs, localValues, importedByLocal)
      baseSpec.localHelpers = closedHelpers.locals

      for (const imp of closedHelpers.imports) baseSpec.referencedImports.add(imp)

      if (baseSpec.domain) {
        for (const imp of baseSpec.domain.importedRefs) baseSpec.referencedImports.add(imp)
      }

      specs.push(baseSpec)
    }
  }

  walkBlock(sf.statements as readonly AstNode[], [], 'active', new Map(), new Map())

  const hasOnly = specs.some(
    (spec) => spec.inheritedModifier === 'only' && spec.rawModifier !== 'todo',
  )

  if (hasOnly) {
    let skippedCount = 0

    for (const spec of specs) {
      if (spec.inheritedModifier !== 'only' && spec.effectiveMode === 'active') {
        spec.effectiveMode = 'skip'
        spec.skippedByOnly = true
        skippedCount++
      }
    }

    if (skippedCount > 0) {
      caveats.push(
        `.only focuses a subset of specs in this file, skipping ${skippedCount} sibling ${skippedCount === 1 ? 'spec' : 'specs'}`,
      )
    }
  }

  return { specs, imports, caveats, hasDynamicImport }
}

function diffGuardLists(before: ExtractedGuard[], after: ExtractedGuard[]): ChangeDetail[] {
  const same =
    before.length === after.length &&
    before.every((g, i) => g.kind === after[i]!.kind && g.canonical === after[i]!.canonical)
  if (same) return []

  if (before.length === 1 && after.length === 1 && before[0]!.kind === after[0]!.kind) {
    const label = before[0]!.kind === 'requires' ? '`requires`' : `\`${before[0]!.kind}\` guard`
    return [
      {
        kind: 'guards',
        summary: `${label} modified (\`${truncate(before[0]!.display, 48)}\` -> \`${truncate(after[0]!.display, 48)}\`)`,
        before: before[0]!.display,
        after: after[0]!.display,
      },
    ]
  }

  if (before.length === 0 && after.length > 0) {
    const label = after[0]!.kind === 'requires' ? '`requires` added' : `guard added`
    return [
      {
        kind: 'guards',
        summary: `${label} (${after.map((g) => `\`${truncate(g.display, 44)}\``).join(', ')})`,
        before: null,
        after: after.map((g) => g.display).join('; '),
      },
    ]
  }

  if (before.length > 0 && after.length === 0) {
    const label = before[0]!.kind === 'requires' ? '`requires` removed' : `guard removed`
    return [
      {
        kind: 'guards',
        summary: `${label} (${before.map((g) => `\`${truncate(g.display, 44)}\``).join(', ')})`,
        before: before.map((g) => g.display).join('; '),
        after: null,
      },
    ]
  }

  return [
    {
      kind: 'guards',
      summary: `guards changed (${before.length} -> ${after.length})`,
      before: before.map((g) => `${g.kind}: ${g.display}`).join('; '),
      after: after.map((g) => `${g.kind}: ${g.display}`).join('; '),
    },
  ]
}

function diffSpecPair(
  file: string,
  before: ExtractedSpec,
  after: ExtractedSpec,
): SpecChange | undefined {
  const changes: ChangeDetail[] = []

  if (before.kind !== after.kind) {
    changes.push({
      kind: 'kind',
      summary: `spec kind changed (${before.kind} -> ${after.kind})`,
      before: before.kind,
      after: after.kind,
    })
  }

  if (
    before.effectiveMode !== after.effectiveMode ||
    before.rawModifier !== after.rawModifier ||
    before.inheritedModifier !== after.inheritedModifier
  ) {
    const describeMode = (spec: ExtractedSpec): string => {
      if (spec.rawModifier === 'todo') return 'todo'
      if (spec.skippedByOnly) return 'skip (via sibling .only)'
      if (spec.rawModifier === 'skip') return 'skip (via .skip)'
      if (spec.inheritedModifier === 'skip') return 'skip (via describe.skip)'
      if (spec.rawModifier === 'only') return 'only (via .only)'
      if (spec.inheritedModifier === 'only') return 'only (via describe.only)'
      return 'active'
    }

    const bDesc = describeMode(before)
    const aDesc = describeMode(after)

    if (bDesc !== aDesc) {
      changes.push({
        kind: 'skip',
        summary: `${bDesc} -> ${aDesc}`,
        before: bDesc,
        after: aDesc,
      })
    }
  }

  if (before.effectiveMode === 'todo' || after.effectiveMode === 'todo') {
    if (!changes.length) return undefined
    return {
      status: 'modified',
      kind: after.kind,
      name: after.name,
      file,
      baseLine: before.line,
      headLine: after.line,
      baseMode: before.effectiveMode,
      headMode: after.effectiveMode,
      changes,
    }
  }

  const beforeDomain = before.domain
  const afterDomain = after.domain

  if (beforeDomain === null && afterDomain !== null) {
    changes.push({
      kind: 'domain',
      summary: `domain added (\`${truncate(afterDomain.display, 64)}\`)`,
      before: null,
      after: afterDomain.display,
    })
  } else if (beforeDomain !== null && afterDomain === null) {
    changes.push({
      kind: 'domain',
      summary: `domain removed (was \`${truncate(beforeDomain.display, 64)}\`)`,
      before: beforeDomain.display,
      after: null,
    })
  } else if (beforeDomain !== null && afterDomain !== null) {
    const changedLocalTypes: string[] = []

    for (const [name, bDecl] of beforeDomain.localTypes) {
      const aDecl = afterDomain.localTypes.get(name)
      if (!aDecl || aDecl.canonical !== bDecl.canonical) changedLocalTypes.push(name)
    }

    for (const name of afterDomain.localTypes.keys()) {
      if (!beforeDomain.localTypes.has(name)) changedLocalTypes.push(name)
    }

    if (beforeDomain.canonical !== afterDomain.canonical || changedLocalTypes.length > 0) {
      const exactNote = compareExactDomainShapes(beforeDomain.exactShape, afterDomain.exactShape)
      const localNote =
        beforeDomain.canonical === afterDomain.canonical && changedLocalTypes.length > 0
          ? `local ${changedLocalTypes.length === 1 ? 'type' : 'types'} changed: ${changedLocalTypes.sort().join(', ')}`
          : undefined
      const baseSummary = localNote
        ? `${localNote}${exactNote ? ` (${exactNote})` : ''}`
        : `\`${truncate(beforeDomain.display, 48)}\` -> \`${truncate(afterDomain.display, 48)}\`${exactNote ? ` (${exactNote})` : ''}`
      changes.push({
        kind: 'domain',
        summary: baseSummary,
        before: beforeDomain.display,
        after: afterDomain.display,
      })
    }
  }

  const guardChanges = diffGuardLists(before.guards, after.guards)
  changes.push(...guardChanges)

  if (before.kind === 'law' && after.kind === 'law') {
    const sameAssertions =
      before.assertions.length === after.assertions.length &&
      before.assertions.every((a, i) => a.canonical === after.assertions[i]!.canonical)

    if (!sameAssertions) {
      if (before.assertions.length === 1 && after.assertions.length === 1) {
        changes.push({
          kind: 'assertions',
          summary: `expectation modified (\`${truncate(before.assertions[0]!.display, 44)}\` -> \`${truncate(after.assertions[0]!.display, 44)}\`)`,
          before: before.assertions[0]!.display,
          after: after.assertions[0]!.display,
        })
      } else {
        changes.push({
          kind: 'assertions',
          summary: `expectations changed (${before.assertions.length} -> ${after.assertions.length})`,
          before: before.assertions.map((a) => a.display).join('; '),
          after: after.assertions.map((a) => a.display).join('; '),
        })
      }
    } else if (
      !guardChanges.length &&
      before.assertions.some(
        (a, i) => a.guardPath.join('|') !== after.assertions[i]!.guardPath.join('|'),
      )
    ) {
      changes.push({
        kind: 'guards',
        summary: 'guard scope around expectations changed',
      })
    }

    const changedHelpers = diffLocalMaps(before.localHelpers, after.localHelpers)

    if (before.bodySkeleton !== after.bodySkeleton || changedHelpers.length > 0) {
      const summary =
        before.bodySkeleton === after.bodySkeleton && changedHelpers.length > 0
          ? `local ${changedHelpers.length === 1 ? 'helper' : 'helpers'} changed: ${changedHelpers.join(', ')}`
          : changedHelpers.length > 0
            ? `law body and local helpers changed (${changedHelpers.join(', ')})`
            : 'law body modified'
      changes.push({ kind: 'body', summary })
    }
  } else if (before.kind === 'reference' && after.kind === 'reference') {
    if (before.actual?.canonical !== after.actual?.canonical) {
      changes.push({
        kind: 'actual',
        summary: `actual changed (\`${truncate(before.actual?.display ?? '', 44)}\` -> \`${truncate(after.actual?.display ?? '', 44)}\`)`,
        before: before.actual?.display ?? null,
        after: after.actual?.display ?? null,
      })
    }

    if (before.oracle?.canonical !== after.oracle?.canonical) {
      changes.push({
        kind: 'oracle',
        summary: `oracle changed (\`${truncate(before.oracle?.display ?? '', 44)}\` -> \`${truncate(after.oracle?.display ?? '', 44)}\`)`,
        before: before.oracle?.display ?? null,
        after: after.oracle?.display ?? null,
      })
    }

    const changedHelpers = diffLocalMaps(before.localHelpers, after.localHelpers)

    if (changedHelpers.length > 0) {
      changes.push({
        kind: 'body',
        summary: `local ${changedHelpers.length === 1 ? 'helper' : 'helpers'} changed: ${changedHelpers.join(', ')}`,
      })
    }
  } else if (before.kind === 'contract' && after.kind === 'contract') {
    if (before.target?.canonical !== after.target?.canonical) {
      changes.push({
        kind: 'target',
        summary: `target function changed (\`${truncate(before.target?.display ?? '', 44)}\` -> \`${truncate(after.target?.display ?? '', 44)}\`)`,
        before: before.target?.display ?? null,
        after: after.target?.display ?? null,
      })
    }

    if (before.ensures?.canonical !== after.ensures?.canonical) {
      const summary =
        !before.ensures && after.ensures
          ? `\`ensures\` added (\`${truncate(after.ensures.display, 48)}\`)`
          : before.ensures && !after.ensures
            ? `\`ensures\` removed (was \`${truncate(before.ensures.display, 48)}\`)`
            : `\`ensures\` modified (\`${truncate(before.ensures?.display ?? '', 44)}\` -> \`${truncate(after.ensures?.display ?? '', 44)}\`)`
      changes.push({
        kind: 'ensures',
        summary,
        before: before.ensures?.display ?? null,
        after: after.ensures?.display ?? null,
      })
    }

    if (before.rawContractSpec?.canonical !== after.rawContractSpec?.canonical) {
      changes.push({
        kind: 'body',
        summary: `contract spec changed (\`${truncate(before.rawContractSpec?.display ?? '', 44)}\` -> \`${truncate(after.rawContractSpec?.display ?? '', 44)}\`)`,
        before: before.rawContractSpec?.display ?? null,
        after: after.rawContractSpec?.display ?? null,
      })
    }

    const changedHelpers = diffLocalMaps(before.localHelpers, after.localHelpers)

    if (changedHelpers.length > 0) {
      changes.push({
        kind: 'body',
        summary: `local ${changedHelpers.length === 1 ? 'helper' : 'helpers'} changed: ${changedHelpers.join(', ')}`,
      })
    }
  }

  if (before.proof !== after.proof) {
    if (before.proof === null && after.proof !== null) {
      changes.push({
        kind: 'proof',
        summary: `proof script added (\`${truncate(after.proof, 48)}\`)`,
        before: null,
        after: after.proof,
      })
    } else if (before.proof !== null && after.proof === null) {
      changes.push({
        kind: 'proof',
        summary: `proof script removed (was \`${truncate(before.proof, 48)}\`)`,
        before: before.proof,
        after: null,
      })
    } else {
      changes.push({
        kind: 'proof',
        summary: `proof script modified (\`${truncate(before.proof ?? '', 40)}\` -> \`${truncate(after.proof ?? '', 40)}\`)`,
        before: before.proof,
        after: after.proof,
      })
    }
  }

  const optKeys = new Set([...before.extraOptions.keys(), ...after.extraOptions.keys()])
  const changedOptKeys: string[] = []

  for (const key of [...optKeys].sort()) {
    const bOpt = before.extraOptions.get(key)
    const aOpt = after.extraOptions.get(key)
    if (bOpt?.canonical !== aOpt?.canonical) changedOptKeys.push(key)
  }

  if (changedOptKeys.length) {
    changes.push({
      kind: 'options',
      summary: `options changed (${changedOptKeys.join(', ')})`,
    })
  }

  const beforeExtra = before.extraArgs?.join('|') ?? ''
  const afterExtra = after.extraArgs?.join('|') ?? ''

  if (beforeExtra !== afterExtra) {
    changes.push({
      kind: 'options',
      summary: 'additional arguments changed',
    })
  }

  if (!changes.length) return undefined

  return {
    status: 'modified',
    kind: after.kind,
    name: after.name,
    file,
    baseLine: before.line,
    headLine: after.line,
    baseMode: before.effectiveMode,
    headMode: after.effectiveMode,
    changes,
  }
}

function diffLocalMaps(
  before: ReadonlyMap<string, { canonical: string; display: string }>,
  after: ReadonlyMap<string, { canonical: string; display: string }>,
): string[] {
  const changed = new Set<string>()

  for (const [name, bDecl] of before) {
    const aDecl = after.get(name)
    if (!aDecl || aDecl.canonical !== bDecl.canonical) changed.add(name)
  }

  for (const name of after.keys()) {
    if (!before.has(name)) changed.add(name)
  }

  return [...changed].sort()
}

function resolveCandidateFile(
  candidateAbs: string,
  repoRoot: string,
  knownFiles: ReadonlySet<string>,
): string | undefined {
  const tryAbs = (abs: string): string | undefined => {
    const rel = toPosix(relative(repoRoot, abs))
    if (rel.startsWith('..')) return undefined

    if (existsSync(abs)) {
      try {
        if (statSync(abs).isFile()) return rel
      } catch {
        return undefined
      }
    }

    if (knownFiles.has(rel)) return rel
    return undefined
  }

  const exact = tryAbs(candidateAbs)
  if (exact) return exact

  for (const [fromExt, replacements] of Object.entries(TS_EXT_MAP)) {
    if (candidateAbs.endsWith(fromExt)) {
      const stem = candidateAbs.slice(0, -fromExt.length)

      for (const nextExt of replacements) {
        const found = tryAbs(`${stem}${nextExt}`)
        if (found) return found
      }
    }
  }

  for (const ext of CODE_EXTENSIONS) {
    const found = tryAbs(`${candidateAbs}${ext}`)
    if (found) return found
  }

  for (const ext of CODE_EXTENSIONS) {
    const found = tryAbs(join(candidateAbs, `index${ext}`))
    if (found) return found
  }

  return undefined
}

function resolveImportSpecifier(
  fromRepoRel: string,
  specifier: string,
  repoRoot: string,
  knownFiles: ReadonlySet<string>,
  tsPaths: TsconfigPaths | undefined,
): { resolved?: string; isLocal: boolean } {
  if (specifier.startsWith('./') || specifier.startsWith('../')) {
    const fromAbs = resolve(repoRoot, fromRepoRel)
    const candidate = resolve(dirname(fromAbs), specifier)
    const resolved = resolveCandidateFile(candidate, repoRoot, knownFiles)
    return { ...(resolved ? { resolved } : {}), isLocal: true }
  }

  if (tsPaths) {
    for (const [pattern, targets] of tsPaths.paths) {
      const star = pattern.indexOf('*')

      if (star >= 0) {
        const pre = pattern.slice(0, star)
        const post = pattern.slice(star + 1)

        if (specifier.startsWith(pre) && specifier.endsWith(post)) {
          const mid = specifier.slice(pre.length, specifier.length - post.length)

          for (const target of targets) {
            const mapped = target.replace('*', mid)
            const base = tsPaths.baseUrl ?? tsPaths.baseDir
            const found = resolveCandidateFile(resolve(base, mapped), repoRoot, knownFiles)
            if (found) return { resolved: found, isLocal: true }
          }

          return { isLocal: true }
        }
      } else if (specifier === pattern) {
        for (const target of targets) {
          const base = tsPaths.baseUrl ?? tsPaths.baseDir
          const found = resolveCandidateFile(resolve(base, target), repoRoot, knownFiles)
          if (found) return { resolved: found, isLocal: true }
        }

        return { isLocal: true }
      }
    }

    if (tsPaths.baseUrl && !specifier.startsWith('@') && !specifier.startsWith('node:')) {
      const found = resolveCandidateFile(resolve(tsPaths.baseUrl, specifier), repoRoot, knownFiles)
      if (found) return { resolved: found, isLocal: true }
    }
  }

  return { isLocal: false }
}

function readLocalFileSafe(absPath: string): string | undefined {
  try {
    if (!existsSync(absPath) || !statSync(absPath).isFile()) return undefined
    return readFileSync(absPath, 'utf8')
  } catch {
    return undefined
  }
}

export async function computeDiff(cwdInput: string, base: string): Promise<DiffReport> {
  const started = performance.now()
  const ctx = resolveGitContext(cwdInput, base)
  await ensureCompiler(ctx.cwd)
  if (compilerProblem) throw new Error(compilerProblem)

  const baseRepoFiles = listBaseRepoFiles(ctx)
  const { changes: gitChanges, renames, renamedOld } = collectGitChanges(ctx)
  const knownFiles = new Set<string>([...baseRepoFiles, ...gitChanges.keys()])

  const repoCaveats: string[] = []
  let headConfigFile: string | undefined
  let baseConfigFile: string | undefined

  for (const name of CONFIG_NAMES) {
    if (!headConfigFile && existsSync(join(ctx.cwd, name))) headConfigFile = name
    if (!baseConfigFile && baseRepoFiles.has(toRepoRel(ctx, name))) baseConfigFile = name
  }

  const configBlobsToParse = new Map<string, string>()
  const configRepoPaths: string[] = []
  if (baseConfigFile) configRepoPaths.push(toRepoRel(ctx, baseConfigFile))
  const baseConfigBlobs = readBaseBlobs(ctx.repoRoot, ctx.baseSha, configRepoPaths)

  if (headConfigFile) {
    const content = readLocalFileSafe(join(ctx.cwd, headConfigFile))
    if (content !== undefined) configBlobsToParse.set('head:config', content)
  }

  if (baseConfigFile) {
    const content = baseConfigBlobs.get(toRepoRel(ctx, baseConfigFile))
    if (content !== undefined) configBlobsToParse.set('base:config', content)
  }

  let headConfig: StaticConfig = {
    include: [...DEFAULT_INCLUDE],
    exclude: [],
    tsconfig: undefined,
    dynamic: false,
  }
  let baseConfig: StaticConfig = {
    include: [...DEFAULT_INCLUDE],
    exclude: [],
    tsconfig: undefined,
    dynamic: false,
  }

  if (configBlobsToParse.size > 0) {
    withParsedFiles(configBlobsToParse, (parsed) => {
      const h = parsed.get('head:config')
      if (h) headConfig = extractStaticConfig(h.sourceFile)
      const b = parsed.get('base:config')
      if (b) baseConfig = extractStaticConfig(b.sourceFile)
    })
  }

  if (headConfig.dynamic || baseConfig.dynamic) {
    repoCaveats.push(
      'pudding.config contains non-static include/exclude/tsconfig expressions; file discovery used static defaults where needed without executing config code',
    )
  }

  if (
    headConfigFile !== baseConfigFile ||
    (headConfigFile && gitChanges.has(toRepoRel(ctx, headConfigFile)))
  ) {
    repoCaveats.push(
      `configuration file changed (${headConfigFile ?? baseConfigFile}); include/exclude or proof settings may differ`,
    )
  }

  const tsconfigName = headConfig.tsconfig ?? 'tsconfig.json'
  const tsconfigAbs = resolve(ctx.cwd, tsconfigName)
  const tsconfigRepoRel = toPosix(relative(ctx.repoRoot, tsconfigAbs))

  if (!tsconfigRepoRel.startsWith('..') && gitChanges.has(tsconfigRepoRel)) {
    repoCaveats.push(
      `TypeScript configuration changed (${displayFromRepoRel(ctx, tsconfigRepoRel)}); type checking or module resolution may differ`,
    )
  }

  const changedManifests: string[] = []

  for (const changedPath of gitChanges.keys()) {
    const baseName = changedPath.split('/').pop() ?? ''
    if (MANIFEST_FILES.has(baseName)) changedManifests.push(displayFromRepoRel(ctx, changedPath))
  }

  if (changedManifests.length) {
    repoCaveats.push(
      `package manifest changed (${changedManifests.sort().join(', ')}); external dependency versions may differ`,
    )
  }

  const tsPaths = loadTsconfigPaths(tsconfigAbs)

  const headLawFiles = globSync(headConfig.include, {
    cwd: ctx.cwd,
    exclude: [...DEFAULT_EXCLUDE, ...headConfig.exclude],
  })
    .map(toPosix)
    .sort()
  const baseLawFiles = [...baseRepoFiles]
    .filter((f) => f.startsWith(ctx.prefix))
    .map((f) => f.slice(ctx.prefix.length))
    .filter((f) => matchesConfig(f, baseConfig))
    .sort()

  const headLawRepoSet = new Set(headLawFiles.map((f) => toRepoRel(ctx, f)))
  const baseLawRepoSet = new Set(baseLawFiles.map((f) => toRepoRel(ctx, f)))

  interface LawFilePair {
    file: string
    headRepoRel?: string
    baseRepoRel?: string
    renamedFrom?: string
  }

  const pairs: LawFilePair[] = []
  const matchedBaseRepo = new Set<string>()

  for (const headRel of headLawFiles) {
    const headRepoRel = toRepoRel(ctx, headRel)
    const renamedFromRepo = renames.get(headRepoRel)

    if (renamedFromRepo && baseLawRepoSet.has(renamedFromRepo)) {
      matchedBaseRepo.add(renamedFromRepo)
      const renamedFromDisplay = fromRepoRel(ctx, renamedFromRepo) ?? renamedFromRepo
      pairs.push({
        file: headRel,
        headRepoRel,
        baseRepoRel: renamedFromRepo,
        renamedFrom: renamedFromDisplay,
      })
    } else if (baseLawRepoSet.has(headRepoRel)) {
      matchedBaseRepo.add(headRepoRel)
      pairs.push({ file: headRel, headRepoRel, baseRepoRel: headRepoRel })
    } else {
      pairs.push({ file: headRel, headRepoRel })
    }
  }

  for (const baseRel of baseLawFiles) {
    const baseRepoRel = toRepoRel(ctx, baseRel)
    if (matchedBaseRepo.has(baseRepoRel)) continue
    if (renamedOld.has(baseRepoRel) && headLawRepoSet.has(baseRepoRel)) continue
    pairs.push({ file: baseRel, baseRepoRel })
  }

  pairs.sort((a, b) => (a.file < b.file ? -1 : a.file > b.file ? 1 : 0))

  const baseLawPathsToRead = pairs
    .map((p) => p.baseRepoRel)
    .filter((p): p is string => p !== undefined)
  const baseLawBlobs = readBaseBlobs(ctx.repoRoot, ctx.baseSha, baseLawPathsToRead)

  const lawSourcesToParse = new Map<string, string>()
  const identicalFiles = new Set<string>()

  for (const pair of pairs) {
    const headText = pair.headRepoRel
      ? readLocalFileSafe(resolve(ctx.repoRoot, pair.headRepoRel))
      : undefined
    const baseText = pair.baseRepoRel ? baseLawBlobs.get(pair.baseRepoRel) : undefined
    if (pair.headRepoRel && headText === undefined) throw new Error(`cannot read ${pair.file}`)

    if (headText !== undefined && baseText !== undefined && headText === baseText) {
      identicalFiles.add(pair.file)
      lawSourcesToParse.set(`head:${pair.file}`, headText)
    } else {
      if (headText !== undefined) lawSourcesToParse.set(`head:${pair.file}`, headText)
      if (baseText !== undefined) lawSourcesToParse.set(`base:${pair.file}`, baseText)
    }
  }

  const headExtracted = new Map<string, ExtractedFile>()
  const baseExtracted = new Map<string, ExtractedFile>()

  withParsedFiles(lawSourcesToParse, (parsed) => {
    for (const pair of pairs) {
      const headParsed = parsed.get(`head:${pair.file}`)

      if (headParsed) {
        const extracted = extractFileSpecs(headParsed.sourceFile, headParsed.syntaxErrors)
        headExtracted.set(pair.file, extracted)
        if (identicalFiles.has(pair.file)) baseExtracted.set(pair.file, extracted)
      }

      if (!identicalFiles.has(pair.file)) {
        const baseParsed = parsed.get(`base:${pair.file}`)

        if (baseParsed) {
          baseExtracted.set(
            pair.file,
            extractFileSpecs(baseParsed.sourceFile, baseParsed.syntaxErrors),
          )
        }
      }
    }
  })

  const nonLawChangedFiles = new Set<string>()

  for (const repoRel of gitChanges.keys()) {
    if (!headLawRepoSet.has(repoRel) && !baseLawRepoSet.has(repoRel)) {
      nonLawChangedFiles.add(repoRel)
    }
  }

  const fileImportsCache = new Map<string, string[]>()
  const unresolvedByLawFile = new Map<string, string[]>()
  const directImportsByLawFile = new Map<
    string,
    Map<string, { values: Set<string>; types: Set<string>; locals: Set<string>; wildcard: boolean }>
  >()

  const frontier = new Set<string>()

  for (const pair of pairs) {
    if (!pair.headRepoRel) continue
    const ext = headExtracted.get(pair.file)
    if (!ext) continue
    const directMap = new Map<
      string,
      { values: Set<string>; types: Set<string>; locals: Set<string>; wildcard: boolean }
    >()
    const unresolved: string[] = []

    for (const imp of ext.imports) {
      const { resolved, isLocal } = resolveImportSpecifier(
        pair.headRepoRel,
        imp.specifier,
        ctx.repoRoot,
        knownFiles,
        tsPaths,
      )

      if (resolved) {
        let entry = directMap.get(resolved)

        if (!entry) {
          entry = { values: new Set(), types: new Set(), locals: new Set(), wildcard: false }
          directMap.set(resolved, entry)
        }

        for (const v of imp.values) entry.values.add(v)
        for (const t of imp.types) entry.types.add(t)
        for (const b of imp.bindings) entry.locals.add(b.local)
        if (imp.namespace || imp.bindings.length === 0) entry.wildcard = true
        if (nonLawChangedFiles.size > 0 && !fileImportsCache.has(resolved)) frontier.add(resolved)
      } else if (isLocal) {
        unresolved.push(imp.specifier)
      }
    }

    directImportsByLawFile.set(pair.file, directMap)
    if (unresolved.length) unresolvedByLawFile.set(pair.file, [...new Set(unresolved)].sort())
  }

  if (nonLawChangedFiles.size > 0) {
    let wave = [...frontier]

    while (wave.length > 0) {
      const batch = new Map<string, string>()

      for (const repoRel of wave) {
        if (fileImportsCache.has(repoRel)) continue
        fileImportsCache.set(repoRel, [])
        const content = readLocalFileSafe(resolve(ctx.repoRoot, repoRel))
        if (content !== undefined) batch.set(repoRel, content)
      }

      const nextWave = new Set<string>()

      if (batch.size > 0) {
        withParsedFiles(batch, (parsed) => {
          for (const [repoRel, pFile] of parsed) {
            const { imports } = extractImports(pFile.sourceFile)
            const resolvedDeps: string[] = []

            for (const imp of imports) {
              const { resolved } = resolveImportSpecifier(
                repoRel,
                imp.specifier,
                ctx.repoRoot,
                knownFiles,
                tsPaths,
              )

              if (resolved) {
                resolvedDeps.push(resolved)
                if (!fileImportsCache.has(resolved)) nextWave.add(resolved)
              }
            }

            fileImportsCache.set(repoRel, [...new Set(resolvedDeps)])
          }
        })
      }

      wave = [...nextWave]
    }
  }

  const fileDiffs: FileDiff[] = []
  let totalAdded = 0
  let totalRemoved = 0
  let totalModified = 0
  let totalBaseSpecs = 0
  let totalHeadSpecs = 0
  let filesWithChangedDependencies = 0

  for (const pair of pairs) {
    const baseExt = baseExtracted.get(pair.file)
    const headExt = headExtracted.get(pair.file)
    const baseSpecs = baseExt?.specs ?? []
    const headSpecs = headExt?.specs ?? []
    totalBaseSpecs += baseSpecs.length
    totalHeadSpecs += headSpecs.length

    const baseByKey = new Map(baseSpecs.map((s) => [s.key, s]))
    const headByKey = new Map(headSpecs.map((s) => [s.key, s]))
    const specChanges: SpecChange[] = []

    for (const bSpec of baseSpecs) {
      if (!headByKey.has(bSpec.key)) {
        totalRemoved++
        specChanges.push({
          status: 'removed',
          kind: bSpec.kind,
          name: bSpec.name,
          file: pair.file,
          baseLine: bSpec.line,
          baseMode: bSpec.effectiveMode,
          changes: [],
        })
      }
    }

    for (const hSpec of headSpecs) {
      const bSpec = baseByKey.get(hSpec.key)

      if (!bSpec) {
        totalAdded++
        specChanges.push({
          status: 'added',
          kind: hSpec.kind,
          name: hSpec.name,
          file: pair.file,
          headLine: hSpec.line,
          headMode: hSpec.effectiveMode,
          changes: [],
        })
      } else {
        const diff = diffSpecPair(pair.file, bSpec, hSpec)

        if (diff) {
          totalModified++
          specChanges.push(diff)
        }
      }
    }

    const changedDependencies: DependencyChange[] = []
    const directMap = directImportsByLawFile.get(pair.file)

    if (directMap && nonLawChangedFiles.size > 0) {
      const visited = new Map<string, string[]>()
      const queue: { repoRel: string; via: string[] }[] = []

      for (const directDep of directMap.keys()) {
        if (!visited.has(directDep)) {
          visited.set(directDep, [])
          queue.push({ repoRel: directDep, via: [] })
        }
      }

      while (queue.length > 0) {
        const current = queue.shift()!
        const nextDeps = fileImportsCache.get(current.repoRel) ?? []

        for (const dep of nextDeps) {
          if (!visited.has(dep)) {
            const via = [...current.via, current.repoRel]
            visited.set(dep, via)
            queue.push({ repoRel: dep, via })
          }
        }
      }

      for (const [depRepoRel, via] of visited) {
        if (depRepoRel === pair.headRepoRel) continue
        const gitChange = gitChanges.get(depRepoRel)
        if (!gitChange) continue
        const directInfo = directMap.get(depRepoRel)
        const direct = directInfo !== undefined
        const affectedSpecs: string[] = []

        if (direct && directInfo && !directInfo.wildcard) {
          for (const spec of headSpecs) {
            let hit = false

            for (const local of directInfo.locals) {
              if (spec.referencedImports.has(local)) {
                hit = true
                break
              }
            }

            if (hit) affectedSpecs.push(spec.name)
          }
        } else {
          for (const spec of headSpecs) affectedSpecs.push(spec.name)
        }

        changedDependencies.push({
          path: displayFromRepoRel(ctx, depRepoRel),
          gitStatus: gitChange.status,
          direct,
          ...(via.length ? { via: via.map((v) => displayFromRepoRel(ctx, v)) } : {}),
          importedValues: directInfo ? [...directInfo.values].sort() : [],
          importedTypes: directInfo ? [...directInfo.types].sort() : [],
          affectedSpecs,
        })
      }

      changedDependencies.sort((a, b) => (a.path < b.path ? -1 : a.path > b.path ? 1 : 0))
    }

    const fileCaveats: string[] = []
    for (const c of headExt?.caveats ?? []) fileCaveats.push(c)

    for (const c of baseExt?.caveats ?? []) {
      const tagged = `in base (${base}): ${c}`
      if (!fileCaveats.includes(c) && !fileCaveats.includes(tagged)) fileCaveats.push(tagged)
    }

    const unresolved = unresolvedByLawFile.get(pair.file)

    if (unresolved?.length) {
      fileCaveats.push(`unresolved local imports: ${unresolved.join(', ')}`)
    }

    if (changedDependencies.length > 0) filesWithChangedDependencies++

    const fileStatus: FileDiff['status'] = !pair.baseRepoRel
      ? 'added'
      : !pair.headRepoRel
        ? 'removed'
        : specChanges.length > 0 || pair.renamedFrom !== undefined
          ? 'modified'
          : 'unchanged'

    if (
      specChanges.length > 0 ||
      changedDependencies.length > 0 ||
      fileCaveats.length > 0 ||
      pair.renamedFrom !== undefined
    ) {
      fileDiffs.push({
        file: pair.file,
        ...(pair.renamedFrom ? { renamedFrom: pair.renamedFrom } : {}),
        status: fileStatus,
        specs: specChanges,
        changedDependencies,
        caveats: fileCaveats,
      })
    }
  }

  if (totalAdded + totalRemoved + totalModified > 0) {
    repoCaveats.push(
      'AST diff compares specification syntax and structure only; it does not prove semantic equivalence, weakening, or strengthening',
    )
  }

  if (filesWithChangedDependencies > 0) {
    repoCaveats.push(
      `${filesWithChangedDependencies} law ${filesWithChangedDependencies === 1 ? 'file depends' : 'files depend'} on changed source files (implementations, helpers, or imported domain types); run \`pudding\` to verify against updated code`,
    )
  }

  return {
    schemaVersion: 1,
    base,
    baseSha: ctx.baseSha,
    compiler,
    files: fileDiffs,
    caveats: repoCaveats,
    summary: {
      added: totalAdded,
      removed: totalRemoved,
      modified: totalModified,
      filesWithChangedDependencies,
      totalBaseSpecs,
      totalHeadSpecs,
    },
    durationMs: Math.round(performance.now() - started),
  }
}

export function formatDiff(report: DiffReport, options: { color: boolean }): string {
  const paint = (code: number, text: string) =>
    options.color ? `\x1b[${code}m${text}\x1b[0m` : text

  const dim = (text: string) => paint(2, text)
  const shortSha = report.baseSha.slice(0, 7)
  const lines: string[] = []

  if (!report.files.length && !report.caveats.length) {
    lines.push(`No specification changes against ${report.base} ${dim(`(${shortSha})`)}`)
    lines.push(
      dim(
        `  ${report.summary.totalHeadSpecs} ${report.summary.totalHeadSpecs === 1 ? 'spec' : 'specs'} checked in ${report.durationMs} ms (${report.compiler})`,
      ),
    )
    return lines.join('\n') + '\n'
  }

  lines.push(`Specification diff against ${report.base} ${dim(`(${shortSha})`)}`)
  lines.push('')

  for (const file of report.files) {
    const renameSuffix = file.renamedFrom ? dim(` (renamed from ${file.renamedFrom})`) : ''
    const statusSuffix =
      file.status === 'unchanged'
        ? dim(' (specs unchanged)')
        : file.status === 'added'
          ? paint(32, ' (added)')
          : file.status === 'removed'
            ? paint(31, ' (removed)')
            : ''
    lines.push(` ${file.file}${renameSuffix}${statusSuffix}`)

    for (const spec of file.specs) {
      const mark =
        spec.status === 'added'
          ? paint(32, '+')
          : spec.status === 'removed'
            ? paint(31, '-')
            : paint(33, '~')
      const modeTag =
        spec.status === 'added' && spec.headMode && spec.headMode !== 'active'
          ? dim(` (${spec.headMode})`)
          : spec.status === 'removed' && spec.baseMode && spec.baseMode !== 'active'
            ? dim(` (was ${spec.baseMode})`)
            : ''
      lines.push(`   ${mark} ${dim(`[${spec.kind}]`)} ${spec.name}${modeTag}`)

      for (const detail of spec.changes) {
        lines.push(`      ${dim(`${detail.kind}:`)} ${detail.summary}`)
      }
    }

    for (const dep of file.changedDependencies) {
      const parts: string[] = []

      if (dep.direct) {
        if (dep.importedValues.length) parts.push(`values: ${dep.importedValues.join(', ')}`)
        if (dep.importedTypes.length) parts.push(`types: ${dep.importedTypes.join(', ')}`)
      } else if (dep.via?.length) {
        parts.push(`via ${dep.via.join(' -> ')}`)
      }

      const info = parts.length ? dim(` (${parts.join('; ')})`) : ''
      lines.push(`   ${paint(36, '!')} dependency ${dep.gitStatus}: ${dep.path}${info}`)
    }

    for (const caveat of file.caveats) {
      lines.push(`   ${paint(33, '!')} ${caveat}`)
    }

    lines.push('')
  }

  if (report.caveats.length) {
    lines.push(` ${paint(33, 'Caveats')}`)
    for (const caveat of report.caveats) lines.push(`   ${paint(33, '!')} ${caveat}`)
    lines.push('')
  }

  const summaryParts: string[] = []
  if (report.summary.added) summaryParts.push(paint(32, `${report.summary.added} added`))
  if (report.summary.removed) summaryParts.push(paint(31, `${report.summary.removed} removed`))
  if (report.summary.modified) summaryParts.push(paint(33, `${report.summary.modified} modified`))

  if (report.summary.filesWithChangedDependencies) {
    const n = report.summary.filesWithChangedDependencies
    summaryParts.push(paint(36, `${n} ${n === 1 ? 'file' : 'files'} with changed dependencies`))
  }

  lines.push(
    `  Summary  ${summaryParts.join(dim(', ')) || 'no spec changes'} ${dim(`(${report.durationMs} ms, ${report.compiler})`)}`,
  )
  return lines.join('\n') + '\n'
}

export async function diff(cwd: string, base: string, json: boolean): Promise<void> {
  const report = await computeDiff(cwd, base)
  const output = json
    ? JSON.stringify(report, null, 2) + '\n'
    : formatDiff(report, { color: process.stdout.isTTY === true })
  process.stdout.write(output)
}
