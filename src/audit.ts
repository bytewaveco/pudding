import { fork, type ChildProcess } from 'node:child_process'
import { createHash } from 'node:crypto'
import {
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  realpathSync,
  readFileSync,
  rmSync,
  statSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { availableParallelism, tmpdir } from 'node:os'
import { basename, dirname, isAbsolute, join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

import {
  API,
  compiler as activeCompiler,
  compilerProblem,
  DiagnosticCategory,
  ensureCompiler,
  SymbolFlags,
  SyntaxKind as K,
  TypeFlags,
  type Checker,
  type Program,
  type SourceFile,
  type Type,
} from './compiler.ts'
import { collectGitChanges, MANIFEST_FILES, resolveGitContext, runGit } from './git.ts'
import {
  CONFIG_NAMES,
  collectDependencies,
  discoverLaws,
  loadConfig,
  openProject,
  stripJsonc,
  writeProject,
  type AstNode as N,
} from './project.ts'
import {
  createWatchSession,
  displayPath,
  locateLean,
  packageName,
  run,
  type Finding,
  type LawReport,
  type Report,
} from './runner.ts'
import { Translator } from './translate.ts'

import type { Config } from './index.ts'

export type MutantStatus = 'killed' | 'survived' | 'inconclusive'

export type MutantReason =
  | 'counterexample'
  | 'throws'
  | 'inexact'
  | 'vacuous'
  | 'proved'
  | 'unproved'
  | 'unsupported'
  | 'timeout'
  | 'typecheck'
  | 'crosscheck'
  | 'mismatch'
  | 'law-set-changed'
  | 'infra'

export type MutationKind =
  | 'return-constant'
  | 'return-parameter'
  | 'conditional-branch'
  | 'guard-removal'
  | 'comparison-operator'
  | 'logical-operator'
  | 'arithmetic-operator'
  | 'unary-operator'
  | 'boolean-literal'
  | 'numeric-literal'
  | 'swap-operands'
  | 'rounding-boundary'

export interface MutantSpec {
  id: string
  file: string
  sourceFile: string
  functionName: string
  kind: MutationKind
  description: string
  line: number
  column: number
  start: number
  end: number
  original: string
  replacement: string
  tier: 1 | 2
  comparisonTypes?: string[]
  lawFiles: string[]
}

export interface KilledDetail {
  law: string
  file: string
  line: number
  message: string
  inputs?: Record<string, string>
}

export type SurvivorAnalysis =
  | { status: 'unknown' }
  | { status: 'equivalent'; domain: string }
  | {
      status: 'different'
      domain: string
      inputs: Record<string, string>
      original: string
      mutant: string
      regression: string
    }

export interface MutantResult {
  analysis?: SurvivorAnalysis
  id: string
  file: string
  functionName: string
  kind: MutationKind
  description: string
  line: number
  column: number
  status: MutantStatus
  reason: MutantReason
  durationMs: number
  lawsChecked: number
  lawsProved: number
  detail?: string
  killedBy?: KilledDetail
}

export interface AuditOptions {
  cwd: string
  filters?: string[]
  changed?: string
  limit?: number
  mutantTimeoutMs?: number
  totalTimeoutMs?: number
  concurrency?: number
}

interface AuditScope {
  base: string
  baseSha: string
  affectedLawFiles: string[]
  skippedCandidates: number
  fullReason?: string
}

export interface AuditReport {
  scope?: AuditScope
  advisory: true
  notice: string
  cwd: string
  filters: string[]
  limit: number
  compiler: string
  lean: string
  baseline: {
    lawFiles: string[]
    provedLaws: number
    skippedLaws: number
    obligations: number
    durationMs: number
  }
  candidatesGenerated: number
  mutantsTested: number
  truncatedByLimit: boolean
  truncatedByTimeout: boolean
  counts: {
    killed: number
    survived: number
    inconclusive: number
  }
  mutants: MutantResult[]
  durationMs: number
  timings: {
    discoverMs: number
    stageMs: number
    baselineMs: number
    mutateMs: number
  }
}

const DEFAULT_LIMIT = 24
const DEFAULT_MUTANT_TIMEOUT_MS = 15_000
const DEFAULT_TOTAL_TIMEOUT_MS = 180_000
const ADVISORY_NOTICE =
  'Advisory audit. A survivor may reveal a missing requirement or an equivalent implementation.'

const packageRoot = dirname(dirname(fileURLToPath(import.meta.url)))
const selfModulePath = fileURLToPath(import.meta.url)

const normalizeSlashes = (p: string) => p.replaceAll('\\', '/')

function isCrossCheckSkippedWarning(warning: string): boolean {
  return warning.includes('was not compared with the running code:')
}

function lawIdentity(
  cwd: string,
  entry: Pick<LawReport, 'file' | 'name' | 'line' | 'column'>,
): string {
  return `${normalizeSlashes(displayPath(cwd, entry.file))}::${entry.name}::${entry.line}:${entry.column}`
}

function parseJsonc(text: string): Record<string, unknown> | undefined {
  try {
    const parsed: unknown = JSON.parse(stripJsonc(text))
    return parsed && typeof parsed === 'object' && !Array.isArray(parsed)
      ? (parsed as Record<string, unknown>)
      : undefined
  } catch {
    return undefined
  }
}

function commonAncestor(paths: readonly string[]): string {
  if (!paths.length) return process.cwd()
  const split = paths.map((p) => resolve(p).split(/[\\/]/))
  const first = split[0]!
  let prefix = first.length

  for (let i = 1; i < split.length; i++) {
    const parts = split[i]!
    prefix = Math.min(prefix, parts.length)

    for (let j = 0; j < prefix; j++) {
      if (parts[j] !== first[j]) {
        prefix = j
        break
      }
    }
  }

  const joined = first.slice(0, prefix).join('/')
  return joined === '' ? '/' : joined
}

function isWithin(parent: string, child: string): boolean {
  const rel = relative(parent, child)
  return rel === '' || (!rel.startsWith('..') && !isAbsolute(rel))
}

interface TopLevelFunction {
  name: string
  node: N
  body: N
  declarationKey: string
}

function getTopLevelFunctions(source: SourceFile): TopLevelFunction[] {
  const result: TopLevelFunction[] = []

  for (const stmt of source.statements as readonly N[]) {
    if (stmt.kind === K.FunctionDeclaration && stmt.body && stmt.name?.kind === K.Identifier) {
      if (stmt.asteriskToken) continue

      if (stmt.modifiers?.some((m: N) => m.kind === K.AsyncKeyword || m.kind === K.DeclareKeyword))
        continue

      result.push({
        name: String(stmt.name.text),
        node: stmt,
        body: stmt.body,
        declarationKey: `${resolve(source.fileName)}::${stmt.getStart(source)}`,
      })
    } else if (stmt.kind === K.VariableStatement && stmt.declarationList?.declarations) {
      for (const decl of stmt.declarationList.declarations as readonly N[]) {
        if (decl.name?.kind !== K.Identifier || !decl.initializer) continue
        const init = decl.initializer

        if (
          (init.kind === K.ArrowFunction || init.kind === K.FunctionExpression) &&
          init.body &&
          !init.asteriskToken &&
          !init.modifiers?.some((m: N) => m.kind === K.AsyncKeyword)
        ) {
          result.push({
            name: String(decl.name.text),
            node: init,
            body: init.body,
            declarationKey: `${resolve(source.fileName)}::${decl.getStart(source)}`,
          })
        }
      }
    }
  }

  return result
}

function collectReachedDeclarations(
  program: Program,
  checker: Checker,
  lawFiles: readonly string[],
  localSourceFiles: ReadonlySet<string>,
): Set<string> {
  const reached = new Set<string>()
  const visitedDecls = new Set<string>()
  const queue: N[] = []

  const enqueueRoot = (node: N) => {
    const sf = node.getSourceFile?.() as SourceFile | undefined
    if (!sf) return
    const key = `${resolve(sf.fileName)}::${node.getStart(sf)}`
    if (visitedDecls.has(key)) return
    visitedDecls.add(key)
    queue.push(node)
  }

  for (const lawFile of lawFiles) {
    const source = program.getSourceFile(lawFile)
    if (source) enqueueRoot(source)
  }

  const visitIdentifiers = (root: N) => {
    const walk = (node: N) => {
      if (node.kind === K.Identifier) {
        let symbol = checker.getSymbolAtLocation(node)
        if (symbol && symbol.flags & SymbolFlags.Alias) symbol = checker.getAliasedSymbol(symbol)
        const decl = (symbol?.valueDeclaration ?? symbol?.declarations?.[0])?.resolve?.()

        if (decl) {
          const sf = decl.getSourceFile?.() as SourceFile | undefined
          const full = sf ? resolve(sf.fileName) : undefined

          if (full && localSourceFiles.has(full) && !sf!.isDeclarationFile) {
            const key = `${full}::${decl.getStart(sf!)}`
            reached.add(key)
            enqueueRoot(decl)
          }
        }
      }

      node.forEachChild(walk)
    }

    walk(root)
  }

  while (queue.length) visitIdentifiers(queue.pop()!)
  return reached
}

function isNumericOrBigIntType(type: Type): boolean {
  const flags = type.flags

  if (
    flags &
    (TypeFlags.BigInt | TypeFlags.BigIntLiteral | TypeFlags.Number | TypeFlags.NumberLiteral)
  )
    return true

  if (type.isIntersectionType?.())
    return type.getTypes().some((member) => isNumericOrBigIntType(member))

  if (type.isUnionType?.()) return type.getTypes().every((member) => isNumericOrBigIntType(member))
  return false
}

function isBooleanType(type: Type): boolean {
  const flags = type.flags
  if (flags & (TypeFlags.Boolean | TypeFlags.BooleanLiteral)) return true
  if (type.isUnionType?.()) return type.getTypes().every((member) => isBooleanType(member))
  return false
}

function isBrandedIntegerType(type: Type, checker: Checker): boolean {
  if (!type.isIntersectionType?.()) return false
  return type
    .getTypes()
    .some((member) => Boolean(checker.getPropertyOfType(member, '__puddingInteger')))
}

function isZeroInBrandedInteger(type: Type, checker: Checker): boolean {
  if (!type.isIntersectionType?.()) return true
  const marker = type
    .getTypes()
    .map((member) => checker.getPropertyOfType(member, '__puddingInteger'))
    .find(Boolean)
  if (!marker) return true
  const carried = checker.getTypeOfSymbol(marker)
  const tuple = (carried?.isUnionType?.() ? carried.getTypes() : carried ? [carried] : []).find(
    (member) => checker.isTupleType(member),
  )
  if (!tuple) return true
  const [low, high] = checker.getTypeArguments(tuple as Parameters<Checker['getTypeArguments']>[0])
  const lo =
    low &&
    low.flags & TypeFlags.NumberLiteral &&
    Number.isFinite(Number((low as Type & { value: string | number }).value))
      ? Number((low as Type & { value: string | number }).value)
      : Number.MIN_SAFE_INTEGER
  const hi =
    high &&
    high.flags & TypeFlags.NumberLiteral &&
    Number.isFinite(Number((high as Type & { value: string | number }).value))
      ? Number((high as Type & { value: string | number }).value)
      : Number.MAX_SAFE_INTEGER
  return lo <= 0 && 0 <= hi
}

function constantStubsForType(returnType: Type, checker: Checker): string[] {
  const flags = returnType.flags
  if (flags & TypeFlags.BigInt) return ['0n']

  if (flags & TypeFlags.Number) {
    if (isBrandedIntegerType(returnType, checker) && !isZeroInBrandedInteger(returnType, checker))
      return []

    return ['0']
  }

  if (returnType.isIntersectionType?.()) {
    const members = returnType.getTypes()

    if (members.some((m) => m.flags & TypeFlags.Number)) {
      if (isBrandedIntegerType(returnType, checker))
        return isZeroInBrandedInteger(returnType, checker) ? ['0'] : []

      return ['0']
    }
  }

  if (flags & TypeFlags.Boolean) return ['false', 'true']
  if (flags & TypeFlags.String) return ['""']
  if (flags & TypeFlags.BooleanLiteral) return [checker.typeToString(returnType)]

  if (flags & TypeFlags.StringLiteral)
    return [JSON.stringify(String((returnType as Type & { value: string | number }).value))]

  if (flags & TypeFlags.NumberLiteral)
    return [String(Number((returnType as Type & { value: string | number }).value))]

  if (flags & TypeFlags.BigIntLiteral) return [checker.typeToString(returnType)]

  if (returnType.isUnionType?.()) {
    const members = returnType.getTypes()

    if (members.length > 0 && members.every((m) => (m.flags & TypeFlags.BooleanLiteral) !== 0))
      return ['false', 'true']

    const stubs: string[] = []

    for (const member of members) {
      if (member.flags & TypeFlags.StringLiteral) {
        const expr = JSON.stringify(String((member as Type & { value: string | number }).value))
        if (!stubs.includes(expr)) stubs.push(expr)
      } else if (member.flags & TypeFlags.NumberLiteral) {
        const expr = String(Number((member as Type & { value: string | number }).value))
        if (!stubs.includes(expr)) stubs.push(expr)
      } else if (member.flags & TypeFlags.BigIntLiteral) {
        const expr = checker.typeToString(member)
        if (!stubs.includes(expr)) stubs.push(expr)
      }

      if (stubs.length >= 2) break
    }

    return stubs
  }

  return []
}

function typesCompatibleForReturn(paramType: Type, returnType: Type, checker: Checker): boolean {
  if (checker.typeToString(paramType) === checker.typeToString(returnType)) return true
  const pf = paramType.flags
  const rf = returnType.flags
  if (pf & (TypeFlags.BigInt | TypeFlags.BigIntLiteral) && rf & TypeFlags.BigInt) return true

  if (
    pf & (TypeFlags.Number | TypeFlags.NumberLiteral) &&
    rf & TypeFlags.Number &&
    !isBrandedIntegerType(returnType, checker)
  )
    return true

  if (pf & (TypeFlags.String | TypeFlags.StringLiteral) && rf & TypeFlags.String) return true
  if (pf & (TypeFlags.Boolean | TypeFlags.BooleanLiteral) && rf & TypeFlags.Boolean) return true

  if (returnType.isUnionType?.()) {
    const members = returnType.getTypes()

    if (paramType.isUnionType?.())
      return paramType
        .getTypes()
        .every((pm) => members.some((rm) => typesCompatibleForReturn(pm, rm, checker)))

    return members.some((rm) => typesCompatibleForReturn(paramType, rm, checker))
  }

  return false
}

function isTrivialReturnBody(source: SourceFile, body: N, expr: string): boolean {
  const raw = source.text.slice(body.getStart(source), body.end).trim()
  if (raw === expr || raw === `(${expr})`) return true

  if (body.kind === K.Block && body.statements?.length === 1) {
    const only = body.statements[0]!

    if (only.kind === K.ReturnStatement && only.expression) {
      const inner = source.text.slice(only.expression.getStart(source), only.expression.end).trim()
      if (inner === expr || inner === `(${expr})`) return true
    }
  }

  return false
}

function formatBodyReplacement(body: N, expr: string): string {
  return body.kind === K.Block ? `{ return ${expr} }` : `(${expr})`
}

function isTypeSyntaxNode(node: N): boolean {
  const kind = node.kind as number
  return (
    kind === K.TypeReference ||
    kind === K.TypeLiteral ||
    kind === K.UnionType ||
    kind === K.IntersectionType ||
    kind === K.TupleType ||
    kind === K.ArrayType ||
    kind === K.FunctionType ||
    kind === K.LiteralType ||
    kind === K.TypeQuery ||
    kind === K.TypeOperator ||
    kind === K.IndexedAccessType ||
    kind === K.MappedType ||
    kind === K.ConditionalType ||
    kind === K.TemplateLiteralType ||
    kind === K.ParenthesizedType ||
    kind === K.TypeAliasDeclaration ||
    kind === K.InterfaceDeclaration
  )
}

interface FunctionMutantBuckets {
  firstConst: MutantSpec[]
  paramStubs: MutantSpec[]
  extraConst: MutantSpec[]
  tier2: MutantSpec[]
}

function generateMutantsForFunction(
  cwd: string,
  source: SourceFile,
  fn: TopLevelFunction,
  checker: Checker,
  lawFiles: string[],
  seenEdits: Set<string>,
): FunctionMutantBuckets {
  const buckets: FunctionMutantBuckets = {
    firstConst: [],
    paramStubs: [],
    extraConst: [],
    tier2: [],
  }
  const relFile = normalizeSlashes(displayPath(cwd, source.fileName))
  const sourceFile = resolve(source.fileName)
  const text = source.text

  const types = (fn.node.parameters as N[]).map((p) =>
    p.initializer || ('questionToken' in p && p.questionToken) || p.dotDotDotToken
      ? ''
      : p.type?.kind === K.NumberKeyword
        ? 'Integer'
        : (p.type?.getText(source) ?? ''),
  )
  const comparable =
    types.length > 0 &&
    types.every((t) => ['bigint', 'boolean', 'Integer', 'string'].includes(t)) &&
    /^[A-Za-z_$][\w$]*$/.test(fn.name) &&
    /\.[cm]?ts$/.test(sourceFile)

  const add = (
    bucket: MutantSpec[],
    kind: MutationKind,
    description: string,
    start: number,
    end: number,
    replacement: string,
    tier: 1 | 2,
    anchorPos = start,
  ) => {
    const original = text.slice(start, end)
    if (original === replacement) return
    const editKey = `${sourceFile}:${start}:${end}:${replacement}`
    if (seenEdits.has(editKey)) return
    seenEdits.add(editKey)
    const loc = source.getLineAndCharacterOfPosition(anchorPos)
    const id = createHash('sha256')
      .update(`${relFile}\0${fn.name}\0${start}\0${end}\0${replacement}`)
      .digest('hex')
      .slice(0, 12)
    bucket.push({
      id,
      file: relFile,
      sourceFile,
      functionName: fn.name,
      kind,
      description,
      line: loc.line + 1,
      column: loc.character + 1,
      start,
      end,
      original,
      replacement,
      tier,
      ...(comparable ? { comparisonTypes: types } : {}),
      lawFiles,
    })
  }

  const bodyStart = fn.body.getStart(source) as number
  const bodyEnd = fn.body.end as number
  const fnPos = fn.node.getStart(source) as number
  const sig = checker.getSignatureFromDeclaration?.(fn.node)
  const returnType = sig ? checker.getReturnTypeOfSignature?.(sig) : undefined

  if (returnType) {
    const stubs = constantStubsForType(returnType, checker)

    stubs.forEach((expr, index) => {
      if (isTrivialReturnBody(source, fn.body, expr)) return
      add(
        index === 0 ? buckets.firstConst : buckets.extraConst,
        'return-constant',
        `always return ${expr}`,
        bodyStart,
        bodyEnd,
        formatBodyReplacement(fn.body, expr),
        1,
        fnPos,
      )
    })

    const params = (fn.node.parameters ?? []) as readonly N[]
    const paramNames = params.map((p) =>
      p.name?.kind === K.Identifier ? String(p.name.text) : undefined,
    )

    for (let i = 0; i < params.length; i++) {
      const param = params[i]!
      const name = paramNames[i]
      if (!name || param.dotDotDotToken) continue
      const paramType = checker.getTypeAtLocation(param)
      if (!paramType || !typesCompatibleForReturn(paramType, returnType, checker)) continue
      if (isTrivialReturnBody(source, fn.body, name)) continue
      const ignored = paramNames
        .map((other, idx) => (idx === i ? undefined : (other ?? `arg${idx + 1}`)))
        .filter((x): x is string => x !== undefined)
      const desc = ignored.length
        ? `return ${name} (ignores ${ignored.join(', ')})`
        : `return ${name}`
      add(
        buckets.paramStubs,
        'return-parameter',
        desc,
        bodyStart,
        bodyEnd,
        formatBodyReplacement(fn.body, name),
        1,
        fnPos,
      )
    }
  }

  const walk = (node: N) => {
    if (isTypeSyntaxNode(node)) return

    if (node.kind === K.IfStatement && !node.elseStatement) {
      const thenStmt = node.thenStatement!
      const isGuardExit =
        thenStmt.kind === K.ReturnStatement ||
        thenStmt.kind === K.ThrowStatement ||
        (thenStmt.kind === K.Block &&
          thenStmt.statements?.length === 1 &&
          (thenStmt.statements[0]!.kind === K.ReturnStatement ||
            thenStmt.statements[0]!.kind === K.ThrowStatement))

      if (isGuardExit) {
        const start = node.getStart(source) as number
        const condText = node.expression!.getText(source)
        add(buckets.tier2, 'guard-removal', `remove guard if (${condText})`, start, node.end, '', 2)
      }
    } else if (node.kind === K.ConditionalExpression) {
      const start = node.getStart(source) as number
      const whenTrue = node.whenTrue!.getText(source)
      const whenFalse = node.whenFalse!.getText(source)
      const signed = /^(-?)([1-9][0-9_]*)(n?)$/.exec(whenTrue)

      if (signed && (signed[1] ? whenTrue.slice(1) : '-' + whenTrue) === whenFalse) {
        const magnitude = BigInt(signed[2]!.replaceAll('_', ''))
        const lower = magnitude - 1n
        const next = String(lower) + signed[3]
        const replacement = signed[1] ? '-' + next + ' : ' + next : next + ' : -' + next
        add(
          buckets.tier2,
          'rounding-boundary',
          'move both rounding offsets toward zero (' + replacement + ')',
          node.whenTrue!.getStart(source),
          node.whenFalse!.end,
          replacement,
          2,
        )
      }

      add(
        buckets.tier2,
        'conditional-branch',
        `replace ternary with true branch (${whenTrue})`,
        start,
        node.end,
        `(${whenTrue})`,
        2,
      )
      add(
        buckets.tier2,
        'conditional-branch',
        `replace ternary with false branch (${whenFalse})`,
        start,
        node.end,
        `(${whenFalse})`,
        2,
      )
    } else if (node.kind === K.BinaryExpression) {
      const op = node.operatorToken!
      const opStart = op.getStart(source) as number
      const opEnd = op.end as number
      const opKind = op.kind as number
      const compFlip: Record<number, [string, string][]> = {
        [K.LessThanToken]: [
          ['<=', 'change `<` to `<=`'],
          ['>', 'change `<` to `>`'],
        ],
        [K.LessThanEqualsToken]: [
          ['<', 'change `<=` to `<`'],
          ['>=', 'change `<=` to `>=`'],
        ],
        [K.GreaterThanToken]: [
          ['>=', 'change `>` to `>=`'],
          ['<', 'change `>` to `<`'],
        ],
        [K.GreaterThanEqualsToken]: [
          ['>', 'change `>=` to `>`'],
          ['<=', 'change `>=` to `<=`'],
        ],
        [K.EqualsEqualsEqualsToken]: [['!==', 'change `===` to `!==`']],
        [K.ExclamationEqualsEqualsToken]: [['===', 'change `!==` to `===`']],
        [K.EqualsEqualsToken]: [['!=', 'change `==` to `!=`']],
        [K.ExclamationEqualsToken]: [['==', 'change `!=` to `==`']],
      }

      if ([K.MinusToken, K.SlashToken, K.PercentToken].includes(opKind)) {
        const a = node.left!.getText(source)
        const b = node.right!.getText(source)
        const token = op.getText(source)

        if (a !== b)
          add(
            buckets.tier2,
            'swap-operands',
            'reverse operands of ' + token,
            node.getStart(source),
            node.end,
            '((' + b + ') ' + token + ' (' + a + '))',
            2,
          )
      }

      if (compFlip[opKind]) {
        for (const [rep, desc] of compFlip[opKind]!)
          add(buckets.tier2, 'comparison-operator', desc, opStart, opEnd, rep, 2)
      } else if (opKind === K.AmpersandAmpersandToken) {
        add(buckets.tier2, 'logical-operator', 'change `&&` to `||`', opStart, opEnd, '||', 2)
      } else if (opKind === K.BarBarToken) {
        add(buckets.tier2, 'logical-operator', 'change `||` to `&&`', opStart, opEnd, '&&', 2)
      } else if (
        opKind === K.PlusToken ||
        opKind === K.MinusToken ||
        opKind === K.AsteriskToken ||
        opKind === K.SlashToken
      ) {
        const exprType = checker.getTypeAtLocation(node)

        if (exprType && isNumericOrBigIntType(exprType)) {
          const rep: Record<number, [string, string]> = {
            [K.PlusToken]: ['-', 'change `+` to `-`'],
            [K.MinusToken]: ['+', 'change `-` to `+`'],
            [K.AsteriskToken]: ['+', 'change `*` to `+`'],
            [K.SlashToken]: ['*', 'change `/` to `*`'],
          }
          const [sym, desc] = rep[opKind]!
          add(buckets.tier2, 'arithmetic-operator', desc, opStart, opEnd, sym, 2)
        }
      }
    } else if (node.kind === K.PrefixUnaryExpression) {
      const start = node.getStart(source) as number
      const operand = node.operand!
      const operandText = text.slice(operand.getStart(source), operand.end).trim()

      if (node.operator === K.ExclamationToken) {
        const opType = checker.getTypeAtLocation(operand)

        if (opType && isBooleanType(opType))
          add(
            buckets.tier2,
            'unary-operator',
            `remove \`!\` from \`!${operandText}\``,
            start,
            node.end,
            `(${operandText})`,
            2,
          )
      } else if (node.operator === K.MinusToken) {
        add(
          buckets.tier2,
          'unary-operator',
          `remove unary \`-\` from \`-${operandText}\``,
          start,
          node.end,
          `(${operandText})`,
          2,
        )
      }
    } else if (node.kind === K.TrueKeyword || node.kind === K.FalseKeyword) {
      const start = node.getStart(source) as number
      const rep = node.kind === K.TrueKeyword ? 'false' : 'true'
      add(
        buckets.tier2,
        'boolean-literal',
        `flip boolean literal to \`${rep}\``,
        start,
        node.end,
        rep,
        2,
      )
    } else if (
      (node.kind === K.BigIntLiteral || node.kind === K.NumericLiteral) &&
      node.parent?.kind !== K.PropertyAssignment
    ) {
      const start = node.getStart(source) as number
      const raw = text.slice(start, node.end)

      if (/^[0-9][0-9_]*n?$/.test(raw)) {
        const n = BigInt(raw.replaceAll('_', '').replace(/n$/, ''))
        const suffix = raw.endsWith('n') ? 'n' : ''

        for (const value of new Set([n - 1n, n + 1n, 0n])) {
          if (n === value) continue
          const literal = String(value) + suffix
          const rep = value < 0n ? '(' + literal + ')' : literal
          add(
            buckets.tier2,
            'numeric-literal',
            'replace `' + raw + '` with `' + rep + '`',
            start,
            node.end,
            rep,
            2,
          )
        }
      }
    }

    node.forEachChild(walk)
  }

  walk(fn.body)
  buckets.tier2.sort(
    (a, b) => Number(b.kind === 'rounding-boundary') - Number(a.kind === 'rounding-boundary'),
  )
  return buckets
}

function interleave(lists: readonly (readonly MutantSpec[])[]): MutantSpec[] {
  const out: MutantSpec[] = []
  let maxLen = 0
  for (const list of lists) if (list.length > maxLen) maxLen = list.length

  for (let i = 0; i < maxLen; i++) {
    for (const list of lists) if (i < list.length) out.push(list[i]!)
  }

  return out
}

function changedScope(cwd: string, base: string) {
  const ctx = resolveGitContext(cwd, base)
  const { changes, renamedOld } = collectGitChanges(ctx)
  const changed = new Set<string>()
  const scope: AuditScope = {
    base,
    baseSha: ctx.baseSha,
    affectedLawFiles: [],
    skippedCandidates: 0,
  }

  const changedAndPreviousPaths = [...changes.keys(), ...renamedOld]

  for (const path of changedAndPreviousPaths) {
    const name = basename(path)
    const status = changes.get(path)?.status ?? 'deleted'
    changed.add(resolve(ctx.repoRoot, path))

    if (CONFIG_NAMES.includes(name) || MANIFEST_FILES.has(name) || /\.jsonc?$/i.test(name))
      scope.fullReason ??= `configuration or metadata changed (${path})`
    else if ((status === 'deleted' || status === 'renamed') && /\.[cm]?[jt]sx?$/.test(name))
      scope.fullReason ??= `source removed or renamed (${path})`
  }

  const visible = new Set(
    runGit(ctx.repoRoot, ['ls-files', '-z', '--cached'])
      .toString('utf8')
      .split('\0')
      .filter(Boolean)
      .map((file) => resolve(ctx.repoRoot, file)),
  )

  const importsChanged = () => {
    const paths = runGit(ctx.repoRoot, [
      'diff',
      '--name-only',
      '-z',
      '--diff-filter=M',
      '--no-ext-diff',
      '--no-textconv',
      '-G',
      `(import|from|require|<reference)[^[:alnum:]_]`,
      ctx.baseSha,
      '--',
    ])
    return paths
      .toString('utf8')
      .split('\0')
      .filter(Boolean)
      .map((file) => resolve(ctx.repoRoot, file))
  }

  const ownDeclarations = join(packageRoot, 'dist', 'index.d.ts')
  return {
    cwd: ctx.cwd,
    scope,
    importsChanged,
    touches: (file: string) =>
      changed.has(file) || (file !== ownDeclarations && !visible.has(file)),
  }
}

interface DiscoveryResult {
  lawFiles: string[]
  copyFiles: string[]
  sourceContents: Map<string, string>
  baseTsconfig: string | undefined
  candidates: MutantSpec[]
  affectedSources: Set<string>
}

function discoverProject(
  cwd: string,
  filters: string[],
  workRoot: string,
  config: Config,
  changes?: ReturnType<typeof changedScope>,
): DiscoveryResult {
  const lawFiles = discoverLaws(cwd, config).filter(
    (file) => !filters.length || filters.some((filter) => displayPath(cwd, file).includes(filter)),
  )

  if (!lawFiles.length) {
    throw new Error(
      filters.length
        ? `no law file matches ${filters.map((f) => `\`${f}\``).join(' or ')}`
        : 'no law files were found',
    )
  }

  const candidateBase = resolve(cwd, config.tsconfig ?? 'tsconfig.json')

  if (config.tsconfig && !existsSync(candidateBase)) {
    throw new Error(`the tsconfig \`${config.tsconfig}\` named in the configuration was not found`)
  }

  const baseTsconfig = existsSync(candidateBase) ? candidateBase : undefined
  const projectPath = writeProject(join(workRoot, 'discover'), baseTsconfig, lawFiles, false)
  const api = new API({ cwd })

  try {
    const project = openProject(api, projectPath)

    if (!project) {
      throw new Error('TypeScript could not open the project Pudding generated for the law files')
    }

    const { program, checker } = project
    const errors: string[] = []

    const diagnose = (file: string) => {
      const source = program.getSourceFile(file)

      for (const diagnostic of [
        ...program.getSyntacticDiagnostics(file),
        ...program.getSemanticDiagnostics(file),
      ]) {
        if (diagnostic.category !== DiagnosticCategory.Error) continue
        const at = source?.getLineAndCharacterOfPosition(diagnostic.pos)
        errors.push(
          `${displayPath(cwd, file)}:${at ? `${at.line + 1}:${at.character + 1}` : '?'} TS${diagnostic.code}: ${diagnostic.text}`,
        )
      }
    }

    const readable = lawFiles.filter((file) => {
      if (program.getSourceFile(file)) return true
      errors.push(`${displayPath(cwd, file)} could not be read by TypeScript`)
      return false
    })
    readable.forEach(diagnose)

    if (errors.length) throw new Error(errors.join('\n'))

    const lawFileSet = new Set(readable.map((f) => resolve(f)))
    const copyFileSet = new Set<string>(lawFileSet)
    const affectedSources = new Set<string>()
    const reachedByLaw = new Map<string, Set<string>>()
    const translator = new Translator(program, checker, packageName)

    for (const lawFile of readable) {
      const source = program.getSourceFile(lawFile)!
      translator.translateFile(source)
      const deps = collectDependencies(program, checker, lawFile)

      for (const reached of translator.fileReached.get(lawFile) ?? []) {
        const full = resolve(reached)
        deps.add(full)
        if (lawFileSet.has(full)) continue
        let set = reachedByLaw.get(full)
        if (!set) reachedByLaw.set(full, (set = new Set()))
        set.add(resolve(lawFile))
      }

      for (const file of deps) copyFileSet.add(file)

      if (changes && !changes.scope.fullReason && [...deps].some(changes.touches)) {
        changes.scope.affectedLawFiles.push(normalizeSlashes(displayPath(cwd, lawFile)))
        for (const file of deps) affectedSources.add(file)
      }
    }

    if (changes && affectedSources.size && !changes.scope.fullReason) {
      const rewired = changes.importsChanged().find((file) => affectedSources.has(file))
      if (rewired) changes.scope.fullReason = `imports changed (${displayPath(cwd, rewired)})`
    }

    for (const reached of translator.reached) {
      const full = resolve(reached)
      copyFileSet.add(full)
      if (!lawFileSet.has(full)) diagnose(full)
    }

    if (errors.length) throw new Error(errors.join('\n'))

    const targetSources = [...reachedByLaw.keys()].sort()
    const targetSourceSet = new Set(targetSources)
    const reachedDecls = collectReachedDeclarations(program, checker, readable, targetSourceSet)

    const allBuckets: FunctionMutantBuckets[] = []
    const seenEdits = new Set<string>()

    for (const targetFile of targetSources) {
      const source = program.getSourceFile(targetFile)
      if (!source || source.isDeclarationFile) continue
      const allFns = getTopLevelFunctions(source)
      const filtered = allFns.filter((fn) => reachedDecls.has(fn.declarationKey))
      const fns = filtered.length ? filtered : allFns
      const affectedLaws = [...reachedByLaw.get(targetFile)!].sort()

      for (const fn of fns) {
        allBuckets.push(
          generateMutantsForFunction(cwd, source, fn, checker, affectedLaws, seenEdits),
        )
      }
    }

    const candidates = [
      ...interleave(allBuckets.map((b) => b.firstConst)),
      ...interleave(allBuckets.map((b) => b.paramStubs)),
      ...interleave(allBuckets.map((b) => b.extraConst)),
      ...interleave(allBuckets.map((b) => b.tier2)),
    ]

    const copyFiles = [...copyFileSet].filter((f) => existsSync(f)).sort()
    const sourceContents = new Map<string, string>()

    for (const file of copyFiles) {
      const sf = program.getSourceFile(file)
      sourceContents.set(file, sf ? sf.text : readFileSync(file, 'utf8'))
    }

    return {
      lawFiles: readable,
      copyFiles,
      sourceContents,
      baseTsconfig,
      candidates,
      affectedSources,
    }
  } finally {
    api.close()
  }
}

function findAncestorDirs(startDir: string): string[] {
  const dirs: string[] = []
  let current = resolve(startDir)

  while (true) {
    dirs.push(current)
    const parent = dirname(current)
    if (parent === current) break
    current = parent
  }

  return dirs
}

function linkNodeModules(tmpCwd: string, originalCwd: string): void {
  const targetNm = join(tmpCwd, 'node_modules')
  mkdirSync(targetNm, { recursive: true })
  const linkedTop = new Set<string>()
  const linkedScoped = new Map<string, Set<string>>()

  const linkEntry = (name: string, target: string) => {
    if (name.startsWith('@') && name.includes('/')) {
      const [scope, pkg] = name.split('/') as [string, string]
      let seen = linkedScoped.get(scope)

      if (!seen) {
        seen = new Set()
        linkedScoped.set(scope, seen)
      }

      if (seen.has(pkg)) return
      const scopeDir = join(targetNm, scope)
      mkdirSync(scopeDir, { recursive: true })
      const dest = join(scopeDir, pkg)

      if (!existsSync(dest)) {
        symlinkSync(target, dest, 'dir')
        seen.add(pkg)
      }

      return
    }

    if (linkedTop.has(name)) return
    const dest = join(targetNm, name)

    if (!existsSync(dest)) {
      symlinkSync(target, dest, 'dir')
      linkedTop.add(name)
    }
  }

  const ancestors = findAncestorDirs(originalCwd)

  for (const dir of ancestors) {
    const pkgPath = join(dir, 'package.json')
    if (!existsSync(pkgPath)) continue

    try {
      const pkg = JSON.parse(readFileSync(pkgPath, 'utf8')) as {
        name?: unknown
        exports?: unknown
        main?: unknown
      }

      if (typeof pkg.name === 'string' && pkg.name && (pkg.exports || pkg.main)) {
        linkEntry(pkg.name, dir)
      }
    } catch {}
  }

  for (const dir of ancestors) {
    const nm = join(dir, 'node_modules')
    if (!existsSync(nm)) continue

    let entries: string[]

    try {
      entries = readdirSync(nm)
    } catch {
      continue
    }

    for (const entry of entries) {
      if (entry === '.cache' || entry === '.bin') continue
      const full = join(nm, entry)

      if (entry.startsWith('@')) {
        let scopedEntries: string[]

        try {
          if (!statSync(full).isDirectory()) continue
          scopedEntries = readdirSync(full)
        } catch {
          continue
        }

        for (const pkg of scopedEntries) {
          if (pkg === '.cache') continue
          linkEntry(`${entry}/${pkg}`, join(full, pkg))
        }
      } else {
        try {
          const st = lstatSync(full)
          if (!st.isDirectory() && !st.isSymbolicLink()) continue
        } catch {
          continue
        }

        linkEntry(entry, full)
      }
    }
  }

  linkEntry(packageName, packageRoot)
}

function writeStagePackageJson(tmpCwd: string, originalCwd: string): void {
  const ancestors = findAncestorDirs(originalCwd)

  for (const dir of ancestors) {
    const pkgPath = join(dir, 'package.json')
    if (!existsSync(pkgPath)) continue

    try {
      const pkg = JSON.parse(readFileSync(pkgPath, 'utf8')) as Record<string, unknown>
      const minimal: Record<string, unknown> = {}
      if (typeof pkg['type'] === 'string') minimal['type'] = pkg['type']

      if (dir === originalCwd && pkg['imports'] && typeof pkg['imports'] === 'object')
        minimal['imports'] = pkg['imports']

      if (Object.keys(minimal).length > 0) {
        writeFileSync(join(tmpCwd, 'package.json'), JSON.stringify(minimal, null, 2) + '\n')
      }

      return
    } catch {
      return
    }
  }
}

function stageTsconfig(
  stageRoot: string,
  projectRoot: string,
  sourceTsconfig: string,
  relaxUnused: boolean,
  copied: Set<string>,
): string {
  const full = resolve(sourceTsconfig)
  const dest = join(stageRoot, relative(projectRoot, full))
  if (copied.has(dest)) return dest
  copied.add(dest)

  const raw = readFileSync(full, 'utf8')
  const parsed = parseJsonc(raw)
  mkdirSync(dirname(dest), { recursive: true })

  if (!parsed) {
    writeFileSync(dest, raw)
    return dest
  }

  const resolveExtend = (spec: string): string => {
    if (!spec.startsWith('.') && !isAbsolute(spec)) return spec
    const candidate = resolve(dirname(full), spec)
    const target = existsSync(candidate)
      ? candidate
      : existsSync(candidate + '.json')
        ? candidate + '.json'
        : candidate

    if (existsSync(target) && isWithin(projectRoot, target)) {
      stageTsconfig(stageRoot, projectRoot, target, false, copied)
      return spec
    }

    return target
  }

  let modified = false

  if (typeof parsed['extends'] === 'string') {
    const next = resolveExtend(parsed['extends'])

    if (next !== parsed['extends']) {
      parsed['extends'] = next
      modified = true
    }
  } else if (Array.isArray(parsed['extends'])) {
    const next = parsed['extends'].map((item) =>
      typeof item === 'string' ? resolveExtend(item) : item,
    )

    if (JSON.stringify(next) !== JSON.stringify(parsed['extends'])) {
      parsed['extends'] = next
      modified = true
    }
  }

  if (relaxUnused) {
    const compilerOptions =
      parsed['compilerOptions'] &&
      typeof parsed['compilerOptions'] === 'object' &&
      !Array.isArray(parsed['compilerOptions'])
        ? { ...(parsed['compilerOptions'] as Record<string, unknown>) }
        : {}
    compilerOptions['noUnusedLocals'] = false
    compilerOptions['noUnusedParameters'] = false
    parsed['compilerOptions'] = compilerOptions
    modified = true
  }

  writeFileSync(dest, modified ? JSON.stringify(parsed, null, 2) + '\n' : raw)
  return dest
}

interface StagedWorkspace {
  root: string
  cwd: string
  tsconfig: string | undefined
  mapFile(originalFile: string): string
}

function stageWorkspace(
  stageRoot: string,
  originalCwd: string,
  projectRoot: string,
  sourceContents: ReadonlyMap<string, string>,
  baseTsconfig: string | undefined,
  relaxUnused: boolean,
): StagedWorkspace {
  const tmpCwd = join(stageRoot, relative(projectRoot, originalCwd))
  mkdirSync(tmpCwd, { recursive: true })

  for (const [originalFile, content] of sourceContents) {
    const dest = join(stageRoot, relative(projectRoot, originalFile))
    mkdirSync(dirname(dest), { recursive: true })
    writeFileSync(dest, content)
  }

  writeStagePackageJson(tmpCwd, originalCwd)
  linkNodeModules(tmpCwd, originalCwd)

  let stagedTsconfig: string | undefined

  if (baseTsconfig) {
    if (isWithin(projectRoot, baseTsconfig)) {
      stagedTsconfig = stageTsconfig(stageRoot, projectRoot, baseTsconfig, relaxUnused, new Set())
    } else {
      stagedTsconfig = join(tmpCwd, 'tsconfig.audit.json')
      writeFileSync(
        stagedTsconfig,
        JSON.stringify(
          {
            extends: baseTsconfig,
            ...(relaxUnused
              ? { compilerOptions: { noUnusedLocals: false, noUnusedParameters: false } }
              : {}),
          },
          null,
          2,
        ) + '\n',
      )
    }
  } else if (relaxUnused) {
    stagedTsconfig = join(tmpCwd, 'tsconfig.audit.json')
    writeFileSync(
      stagedTsconfig,
      JSON.stringify(
        { compilerOptions: { noUnusedLocals: false, noUnusedParameters: false } },
        null,
        2,
      ) + '\n',
    )
  }

  return {
    root: stageRoot,
    cwd: tmpCwd,
    tsconfig: stagedTsconfig,
    mapFile: (originalFile: string) =>
      join(stageRoot, relative(projectRoot, resolve(originalFile))),
  }
}

function formatKillDetail(cwd: string, law: LawReport, finding: Finding): KilledDetail {
  return {
    law: law.name,
    file: normalizeSlashes(displayPath(cwd, finding.file)),
    line: finding.line,
    message: finding.message,
    ...(finding.inputs && Object.keys(finding.inputs).length ? { inputs: finding.inputs } : {}),
  }
}

export function classifyMutantReport(
  report: Report,
  expectedProvedKeys: ReadonlySet<string>,
  workerCwd: string,
): {
  status: MutantStatus
  reason: MutantReason
  lawsChecked: number
  lawsProved: number
  detail?: string
  killedBy?: KilledDetail
} {
  const proved = new Set<string>()
  const relevant = report.laws.filter((entry) => {
    const key = lawIdentity(workerCwd, entry)
    if (!expectedProvedKeys.has(key)) return false
    if (entry.status === 'proved') proved.add(key)
    return true
  })
  const counts = { lawsChecked: expectedProvedKeys.size, lawsProved: proved.size }

  const inconclusive = (reason: MutantReason, detail: string) => ({
    ...counts,
    status: 'inconclusive' as const,
    reason,
    detail,
  })

  if (report.errors.length)
    return inconclusive(
      report.errors.some((e) => /TS\d+:/.test(e)) ? 'typecheck' : 'infra',
      report.errors[0]!,
    )

  for (const entry of report.laws) {
    const mismatch = entry.findings.find((f) => f.kind === 'mismatch')
    if (mismatch) return inconclusive('mismatch', `${entry.name}: ${mismatch.message}`)
  }

  const warning = report.warnings.find(isCrossCheckSkippedWarning)
  if (warning) return inconclusive('crosscheck', warning)

  for (const kind of [
    'counterexample',
    'throws',
    'inexact',
    'vacuous',
    'unproved',
    'unsupported',
    'invalid',
  ] as const) {
    for (const entry of relevant) {
      const finding = entry.findings.find((f) => f.kind === kind)
      if (!finding) continue

      if (kind === 'unproved' || kind === 'unsupported' || kind === 'invalid')
        return inconclusive(
          kind === 'invalid' ? 'unsupported' : kind,
          `${entry.name}: ${finding.message}`,
        )

      return {
        ...counts,
        status: 'killed',
        reason: kind,
        killedBy: formatKillDetail(workerCwd, entry, finding),
      }
    }
  }

  if (
    !expectedProvedKeys.size ||
    proved.size !== expectedProvedKeys.size ||
    report.laws.filter((entry) => entry.status === 'proved').length !== proved.size
  )
    return inconclusive(
      'law-set-changed',
      `expected ${expectedProvedKeys.size} proved laws, matched ${proved.size}`,
    )

  if (!report.ok || report.counts.failed)
    return inconclusive('infra', 'run did not succeed cleanly')

  return { ...counts, status: 'survived', reason: 'proved' }
}

interface WorkerRunRequest {
  type: 'run'
  mutantId: string
  cwd: string
  changedFiles: string[]
  cache: boolean
  lawFiles: string[]
  lean: string
  tsconfig?: string
}

interface WorkerShutdownRequest {
  type: 'shutdown'
}

type WorkerRequest = WorkerRunRequest | WorkerShutdownRequest

interface WorkerResponse {
  type: 'result' | 'error'
  mutantId: string
  report?: Report
  error?: string
}

function killProcessGroup(child: ChildProcess): void {
  if (child.pid !== undefined && process.platform !== 'win32') {
    try {
      process.kill(-child.pid, 'SIGKILL')
    } catch {}
  }

  try {
    child.kill('SIGKILL')
  } catch {}
}

class AuditWorker {
  private child: ChildProcess | undefined
  private stderr = ''
  private lastMutatedOriginal: string | undefined
  readonly workspace: StagedWorkspace

  constructor(workspace: StagedWorkspace) {
    this.workspace = workspace
  }

  private ensureChild(): ChildProcess {
    if (this.child && this.child.exitCode === null && !this.child.killed && this.child.connected)
      return this.child

    this.stderr = ''
    const child = fork(selfModulePath, [], {
      detached: process.platform !== 'win32',
      cwd: this.workspace.cwd,
      stdio: ['ignore', 'ignore', 'pipe', 'ipc'],
      env: { ...process.env, PUDDING_AUDIT_WORKER: '1' },
    })
    child.stderr?.on('data', (chunk: Buffer) => {
      this.stderr = (this.stderr + chunk.toString('utf8')).slice(-4096)
    })
    this.child = child
    return child
  }

  private restoreWorkspace(sourceContents: ReadonlyMap<string, string>): void {
    if (!this.lastMutatedOriginal) return
    const original = sourceContents.get(this.lastMutatedOriginal)

    if (original !== undefined) {
      writeFileSync(this.workspace.mapFile(this.lastMutatedOriginal), original)
    }

    this.lastMutatedOriginal = undefined
  }

  async evaluate(
    mutant: MutantSpec,
    sourceContents: ReadonlyMap<string, string>,
    lean: string,
    cache: boolean,
    timeoutMs: number,
    compare = false,
  ): Promise<
    | { ok: true; report: Report; durationMs: number }
    | { ok: false; reason: 'timeout' | 'infra'; detail: string; durationMs: number }
  > {
    const started = performance.now()
    const child = this.ensureChild()
    const targetFile = this.workspace.mapFile(mutant.sourceFile)
    const originalText = sourceContents.get(mutant.sourceFile)!
    const mutatedText =
      originalText.slice(0, mutant.start) + mutant.replacement + originalText.slice(mutant.end)

    const changedFiles = [targetFile]

    if (this.lastMutatedOriginal && this.lastMutatedOriginal !== mutant.sourceFile) {
      changedFiles.push(this.workspace.mapFile(this.lastMutatedOriginal))
      this.restoreWorkspace(sourceContents)
    }

    writeFileSync(targetFile, mutatedText)
    this.lastMutatedOriginal = mutant.sourceFile

    let lawFiles = mutant.lawFiles.map((f) => this.workspace.mapFile(f))

    if (compare) {
      const stem = 'pudding_' + mutant.id + '_' + process.pid
      const original = join(
        dirname(targetFile),
        stem + targetFile.slice(targetFile.lastIndexOf('.')),
      )
      const law = join(dirname(targetFile), stem + '.law.ts')
      const names = mutant.comparisonTypes!.map((_, i) => 'arg' + i).join(', ')
      const specifier = (file: string) => JSON.stringify('./' + basename(file))
      const types = mutant.comparisonTypes!.join(', ')
      writeFileSync(original, originalText, { flag: 'wx' })
      writeFileSync(
        law,
        `import {domain, reference${types.includes('Integer') ? ', type Integer' : ''}} from '@bytewaveco/pudding'
import { ${mutant.functionName} as before } from ${specifier(original)}
import { ${mutant.functionName} as after } from ${specifier(targetFile)}
reference('compare', domain<[${types}]>(), ([${names}]) => before(${names}), ([${names}]) => after(${names}))
`,
        { flag: 'wx' },
      )
      changedFiles.push(original, law)
      lawFiles = [law]
    }

    const request: WorkerRunRequest = {
      type: 'run',
      mutantId: mutant.id,
      cwd: this.workspace.cwd,
      changedFiles,
      cache,
      lawFiles,
      lean,
      ...(this.workspace.tsconfig ? { tsconfig: this.workspace.tsconfig } : {}),
    }

    return new Promise((resolvePromise) => {
      let settled = false

      const cleanupListeners = () => {
        child.off('message', onMessage)
        child.off('exit', onExit)
        child.off('error', onError)
        clearTimeout(timer)
      }

      const finish = (
        outcome:
          | { ok: true; report: Report; durationMs: number }
          | { ok: false; reason: 'timeout' | 'infra'; detail: string; durationMs: number },
      ) => {
        if (settled) return
        settled = true
        cleanupListeners()
        resolvePromise(outcome)
      }

      const onMessage = (message: WorkerResponse) => {
        if (message.mutantId !== mutant.id) return
        const durationMs = Math.round(performance.now() - started)

        if (message.type === 'result' && message.report) {
          finish({ ok: true, report: message.report, durationMs })
        } else {
          finish({
            ok: false,
            reason: 'infra',
            detail: message.error ?? 'worker reported an error',
            durationMs,
          })
        }
      }

      const onExit = (code: number | null, signal: NodeJS.Signals | null) => {
        this.child = undefined
        this.restoreWorkspace(sourceContents)
        const stderr = this.stderr.trim()
        finish({
          ok: false,
          reason: 'infra',
          detail:
            stderr ||
            `audit worker exited unexpectedly (${signal ? `signal ${signal}` : `code ${code ?? 'unknown'}`})`,
          durationMs: Math.round(performance.now() - started),
        })
      }

      const onError = (error: Error) => {
        killProcessGroup(child)
        this.child = undefined
        this.restoreWorkspace(sourceContents)
        finish({
          ok: false,
          reason: 'infra',
          detail: error.message,
          durationMs: Math.round(performance.now() - started),
        })
      }

      const timer = setTimeout(
        () => {
          const current = this.child
          this.child = undefined
          if (current) killProcessGroup(current)
          this.restoreWorkspace(sourceContents)
          finish({
            ok: false,
            reason: 'timeout',
            detail: `mutant evaluation timed out after ${timeoutMs} ms`,
            durationMs: Math.round(performance.now() - started),
          })
        },
        Math.max(1, timeoutMs),
      )

      child.on('message', onMessage)
      child.on('exit', onExit)
      child.on('error', onError)

      try {
        child.send(request)
      } catch (error) {
        onError(error instanceof Error ? error : new Error(String(error)))
      }
    })
  }

  async close(): Promise<void> {
    const child = this.child
    this.child = undefined
    if (!child || child.exitCode !== null) return

    await new Promise<void>((resolvePromise) => {
      const done = () => {
        clearTimeout(timer)
        resolvePromise()
      }

      const timer = setTimeout(() => {
        killProcessGroup(child)
        resolvePromise()
      }, 1_000)

      child.once('exit', done)

      try {
        if (child.connected) child.send({ type: 'shutdown' } satisfies WorkerShutdownRequest)
        else killProcessGroup(child)
      } catch {
        killProcessGroup(child)
      }
    })
  }
}

async function runWorkerLoop(): Promise<void> {
  const session = createWatchSession()

  const handleMessage = async (message: WorkerRequest) => {
    if (message.type === 'shutdown') {
      session.close()
      process.exit(0)
    }

    try {
      const report = await run({
        cwd: message.cwd,
        lawFiles: message.lawFiles,
        strict: true,
        crossCheck: true,
        cache: message.cache,
        lean: message.lean,
        session,
        changedFiles: message.changedFiles,
        ...(message.tsconfig ? { tsconfig: message.tsconfig } : {}),
      })

      process.send?.({
        type: 'result',
        mutantId: message.mutantId,
        report,
      } satisfies WorkerResponse)
    } catch (error) {
      process.send?.({
        type: 'error',
        mutantId: message.mutantId,
        error: error instanceof Error ? error.message : String(error),
      } satisfies WorkerResponse)
    }
  }

  process.once('disconnect', () => process.exit(0))
  process.on('message', (message: WorkerRequest) => {
    void handleMessage(message)
  })
}

function isScalarLiteral(value: string | undefined): boolean {
  if (!value) return false
  if (/^(-?\d+n|true|false)$/.test(value)) return true
  if (/^-?\d+$/.test(value)) return Number.isSafeInteger(Number(value))
  if (!value.startsWith('"')) return false

  try {
    return JSON.stringify(JSON.parse(value)) === value
  } catch {
    return false
  }
}

function analyzeSurvivor(report: Report, mutant: MutantSpec): SurvivorAnalysis {
  const unknown = { status: 'unknown' } as const
  const law = report.laws[0]

  if (!law || report.laws.length !== 1 || report.errors.length || report.warnings.length)
    return unknown

  const domain = '[' + mutant.comparisonTypes!.join(', ') + ']'

  if (report.ok && law.status === 'proved' && law.obligations)
    return { status: 'equivalent', domain }

  const finding = law.findings[0]

  if (law.findings.length !== 1 || finding?.kind !== 'counterexample' || !finding.inputs)
    return unknown

  const values = finding.values
  if (!values || values.actual === values.expected) return unknown
  const args = mutant.comparisonTypes!.map((_, i) => finding.inputs!['x' + i])
  const { actual: original, expected } = values
  if (![...args, original, expected].every(isScalarLiteral)) return unknown
  const regression = `import { test } from 'node:test'
import assert from 'node:assert/strict'
import { ${mutant.functionName} } from ${JSON.stringify('./' + basename(mutant.file))}

test('preserve ${mutant.functionName} ${mutant.id}', () => assert.equal(${mutant.functionName}(${args.join(', ')}), ${original}))`
  return {
    status: 'different',
    domain,
    inputs: finding.inputs,
    original,
    mutant: expected,
    regression,
  }
}

export async function runAudit(options: AuditOptions): Promise<AuditReport> {
  const started = performance.now()
  const filters = options.filters ?? []
  const limit = options.limit ?? DEFAULT_LIMIT
  const mutantTimeoutMs = options.mutantTimeoutMs ?? DEFAULT_MUTANT_TIMEOUT_MS
  const totalTimeoutMs = options.totalTimeoutMs ?? DEFAULT_TOTAL_TIMEOUT_MS

  if (
    options.concurrency !== undefined &&
    (!Number.isSafeInteger(options.concurrency) || options.concurrency < 1)
  )
    throw new Error('concurrency must be a positive integer')

  if (!Number.isSafeInteger(limit) || limit < 1) {
    throw new Error(`audit limit must be a positive integer, got ${limit}`)
  }

  if (!Number.isFinite(mutantTimeoutMs) || mutantTimeoutMs < 1) {
    throw new Error(`mutantTimeoutMs must be a positive number, got ${mutantTimeoutMs}`)
  }

  if (!Number.isFinite(totalTimeoutMs) || totalTimeoutMs < 1) {
    throw new Error(`totalTimeoutMs must be a positive number, got ${totalTimeoutMs}`)
  }

  const changes =
    options.changed === undefined ? undefined : changedScope(options.cwd, options.changed)
  const cwd = changes?.cwd ?? resolve(options.cwd)
  await ensureCompiler(cwd)
  if (compilerProblem) throw new Error(compilerProblem)

  const { config } = await loadConfig(cwd)
  const lean = locateLean(config, cwd)
  const workRoot = mkdtempSync(join(realpathSync(tmpdir()), 'pudding-audit-'))
  const workers: AuditWorker[] = []

  try {
    const discoverStart = performance.now()
    const discovered = discoverProject(cwd, filters, workRoot, config, changes)
    const discoverMs = Math.round(performance.now() - discoverStart)

    const projectRoot = commonAncestor([
      cwd,
      ...discovered.copyFiles,
      ...(discovered.baseTsconfig && isWithin(cwd, discovered.baseTsconfig)
        ? [discovered.baseTsconfig]
        : []),
    ])

    const stageStart = performance.now()
    const baselineStage = stageWorkspace(
      join(workRoot, 'baseline'),
      cwd,
      projectRoot,
      discovered.sourceContents,
      discovered.baseTsconfig,
      false,
    )
    let stageMs = performance.now() - stageStart

    const baselineStart = performance.now()
    const baseline = await run({
      cwd: baselineStage.cwd,
      lawFiles: discovered.lawFiles.map((f) => baselineStage.mapFile(f)),
      strict: true,
      crossCheck: true,
      cache: config.cache ?? true,
      lean,
      ...(baselineStage.tsconfig ? { tsconfig: baselineStage.tsconfig } : {}),
    })
    const baselineMs = Math.round(performance.now() - baselineStart)

    if (baseline.errors.length > 0) {
      throw new Error(`baseline failed:\n${baseline.errors.join('\n')}`)
    }

    const baselineCrossCheckSkip = baseline.warnings.find(isCrossCheckSkippedWarning)

    if (baselineCrossCheckSkip) {
      throw new Error(`baseline runtime cross-check did not complete: ${baselineCrossCheckSkip}`)
    }

    if (!baseline.ok) {
      const failedNames = baseline.laws
        .filter((l) => l.status === 'failed')
        .map((l) => `${displayPath(baselineStage.cwd, l.file)}:${l.line} ${l.name}`)
      throw new Error(
        `baseline must pass in strict mode before auditing (${failedNames.length} failed: ${failedNames.slice(0, 5).join(', ')})`,
      )
    }

    if (baseline.counts.proved === 0) {
      throw new Error('baseline proved 0 laws; nothing to audit')
    }

    const provedByLawFile = new Map<string, Set<string>>()

    for (const entry of baseline.laws) {
      if (entry.status !== 'proved') continue
      const rel = normalizeSlashes(displayPath(baselineStage.cwd, entry.file))
      let set = provedByLawFile.get(rel)
      if (!set) provedByLawFile.set(rel, (set = new Set()))
      set.add(lawIdentity(baselineStage.cwd, entry))
    }

    const candidates = discovered.candidates.filter((m) =>
      m.lawFiles.some(
        (lf) => (provedByLawFile.get(normalizeSlashes(displayPath(cwd, lf)))?.size ?? 0) > 0,
      ),
    )
    const scope = changes?.scope
    const eligible =
      scope && !scope.fullReason
        ? candidates.filter((m) => discovered.affectedSources.has(m.sourceFile))
        : candidates

    if (scope) {
      scope.skippedCandidates = candidates.length - eligible.length

      if (scope.fullReason)
        scope.affectedLawFiles = discovered.lawFiles.map((f) =>
          normalizeSlashes(displayPath(cwd, f)),
        )
    }

    const selected = eligible.slice(0, limit)
    const truncatedByLimit = eligible.length > limit

    const deadline = performance.now() + totalTimeoutMs
    const defaultConcurrency = Math.min(4, Math.max(1, Math.floor(availableParallelism() / 2)))
    const requestedConcurrency = options.concurrency ?? defaultConcurrency
    const workerCount =
      selected.length <= 2
        ? Math.min(1, selected.length)
        : Math.min(requestedConcurrency, Math.ceil(selected.length / 2))

    if (selected.length > 0) {
      const workerStageStart = performance.now()

      for (let i = 0; i < workerCount; i++) {
        const ws = stageWorkspace(
          join(workRoot, `worker-${i}`),
          cwd,
          projectRoot,
          discovered.sourceContents,
          discovered.baseTsconfig,
          true,
        )
        workers.push(new AuditWorker(ws))
      }

      stageMs += performance.now() - workerStageStart
    }

    const bySource = new Map<string, number[]>()

    for (let i = 0; i < selected.length; i++) {
      const file = selected[i]!.sourceFile
      let group = bySource.get(file)
      if (!group) bySource.set(file, (group = []))
      group.push(i)
    }

    const dispatchOrder = [...bySource.values()].sort((a, b) => b.length - a.length).flat()

    const mutateStart = performance.now()
    const results: (MutantResult | undefined)[] = Array.from({ length: selected.length })
    let nextCursor = 0
    let truncatedByTimeout = false

    const runLane = async (worker: AuditWorker) => {
      while (true) {
        const remaining = deadline - performance.now()

        if (remaining <= 0) {
          if (nextCursor < dispatchOrder.length) truncatedByTimeout = true
          return
        }

        const cursor = nextCursor++
        if (cursor >= dispatchOrder.length) return
        const idx = dispatchOrder[cursor]!
        const mutant = selected[idx]!
        const expectedProved = new Set<string>()

        for (const lf of mutant.lawFiles) {
          const rel = normalizeSlashes(displayPath(cwd, lf))
          for (const key of provedByLawFile.get(rel) ?? []) expectedProved.add(key)
        }

        const timeout = Math.min(mutantTimeoutMs, Math.max(1, Math.floor(remaining)))
        const outcome = await worker.evaluate(
          mutant,
          discovered.sourceContents,
          lean,
          config.cache ?? true,
          timeout,
        )

        const { id, file, functionName, kind, description, line, column } = mutant
        const classified = outcome.ok
          ? classifyMutantReport(outcome.report, expectedProved, worker.workspace.cwd)
          : {
              status: 'inconclusive' as const,
              reason: outcome.reason,
              detail: outcome.detail,
              lawsChecked: expectedProved.size,
              lawsProved: 0,
            }
        let analysis: SurvivorAnalysis | undefined

        if (classified.status === 'survived') {
          analysis = { status: 'unknown' }
          const budget = Math.min(
            deadline - performance.now(),
            mutantTimeoutMs - outcome.durationMs,
          )

          if (mutant.comparisonTypes && budget > 0) {
            const comparison = await worker.evaluate(
              mutant,
              discovered.sourceContents,
              lean,
              config.cache ?? true,
              budget,
              true,
            )
            outcome.durationMs += comparison.durationMs
            if (comparison.ok) analysis = analyzeSurvivor(comparison.report, mutant)
          }
        }

        results[idx] = {
          ...(analysis ? { analysis } : {}),
          id,
          file,
          functionName,
          kind,
          description,
          line,
          column,
          durationMs: outcome.durationMs,
          ...classified,
        }
      }
    }

    await Promise.all(workers.map(runLane))
    const mutateMs = Math.round(performance.now() - mutateStart)
    const completed = results.filter((r): r is MutantResult => r !== undefined)
    const counts = { killed: 0, survived: 0, inconclusive: 0 }
    for (const r of completed) counts[r.status]++

    return {
      ...(scope ? { scope } : {}),
      advisory: true,
      notice: ADVISORY_NOTICE,
      cwd,
      filters: [...filters],
      limit,
      compiler: baseline.compiler || activeCompiler,
      lean: baseline.lean,
      baseline: {
        lawFiles: discovered.lawFiles.map((f) => normalizeSlashes(displayPath(cwd, f))),
        provedLaws: baseline.counts.proved,
        skippedLaws: baseline.counts.skipped + baseline.counts.todo,
        obligations: baseline.obligations,
        durationMs: baselineMs,
      },
      candidatesGenerated: eligible.length,
      mutantsTested: completed.length,
      truncatedByLimit,
      truncatedByTimeout,
      counts,
      mutants: completed,
      durationMs: Math.round(performance.now() - started),
      timings: {
        discoverMs,
        stageMs: Math.round(stageMs),
        baselineMs,
        mutateMs,
      },
    }
  } finally {
    await Promise.all(workers.map((w) => w.close()))

    try {
      rmSync(workRoot, { recursive: true, force: true })
    } catch {}
  }
}

export function formatAudit(
  report: AuditReport,
  options: { color: boolean; json: boolean; regressions?: boolean },
): string {
  if (options.json) return JSON.stringify(report, null, 2) + '\n'

  const paint = (code: number, text: string) =>
    options.color ? `\x1b[${code}m${text}\x1b[0m` : text

  const dim = (text: string) => paint(2, text)
  const lines: string[] = []

  lines.push(` ${paint(33, report.notice)}`)

  if (report.scope) {
    const { base, baseSha, affectedLawFiles, skippedCandidates, fullReason } = report.scope
    lines.push(
      ` Since ${base} (${baseSha.slice(0, 7)}) — ${fullReason ? 'full audit because ' + fullReason : `${affectedLawFiles.length} affected law files, ${skippedCandidates} unrelated candidates skipped`}`,
    )
  }

  lines.push('')

  const files = [...new Set(report.mutants.map((m) => m.file))]

  for (const file of files) {
    const fileMutants = report.mutants.filter((m) => m.file === file)
    const survived = fileMutants.filter((m) => m.status === 'survived').length
    const mark = survived > 0 ? paint(33, '!') : paint(32, '✓')
    lines.push(
      ` ${mark} ${file} ${dim(`(${fileMutants.length} ${fileMutants.length === 1 ? 'mutant' : 'mutants'})`)}`,
    )

    for (const m of fileMutants) {
      if (m.status === 'survived') {
        lines.push(
          `   ${paint(33, '!')} ${paint(33, 'SURVIVED (advisory)')}  ${m.functionName} (${m.file}:${m.line}) — ${m.description}`,
        )
        lines.push(
          dim(
            `      all ${m.lawsProved} proved ${m.lawsProved === 1 ? 'law' : 'laws'} still proved with runtime cross-check`,
          ),
        )
        const a = m.analysis

        if (a?.status === 'equivalent') lines.push('      equivalent on ' + a.domain + ' (proved)')
        else if (a?.status === 'different') {
          lines.push(
            `      ${m.functionName}(${Object.values(a.inputs).join(', ')}) gives ${a.original} originally and ${a.mutant} after mutation`,
          )
          if (options.regressions) lines.push(a.regression)
        } else lines.push('      equivalence unknown')
      } else if (m.status === 'killed') {
        const inputs =
          m.killedBy?.inputs && Object.keys(m.killedBy.inputs).length
            ? ` with ${Object.entries(m.killedBy.inputs)
                .map(([k, v]) => `${k} = ${v}`)
                .join(', ')}`
            : ''
        const who = m.killedBy ? ` by "${m.killedBy.law}" (${m.reason}${inputs})` : ` (${m.reason})`
        lines.push(
          `   ${paint(32, '✓')} ${dim('killed')}  ${m.functionName} (${m.file}:${m.line}) — ${m.description}${dim(who)}`,
        )
      } else {
        lines.push(
          `   ${paint(36, '~')} ${paint(36, `INCONCLUSIVE (${m.reason})`)}  ${m.functionName} (${m.file}:${m.line}) — ${m.description}`,
        )
        if (m.detail) lines.push(dim(`      ${m.detail.split('\n')[0]}`))
      }
    }
  }

  if (files.length) lines.push('')

  const parts: string[] = []
  if (report.counts.survived) parts.push(paint(33, `${report.counts.survived} survived (advisory)`))
  if (report.counts.killed) parts.push(paint(32, `${report.counts.killed} killed`))

  if (report.counts.inconclusive)
    parts.push(paint(36, `${report.counts.inconclusive} inconclusive`))

  const truncNotes: string[] = []
  if (report.truncatedByLimit) truncNotes.push(`limit ${report.limit}`)
  if (report.truncatedByTimeout) truncNotes.push('total timeout reached')
  const scope =
    report.mutantsTested < report.candidatesGenerated
      ? ` (${report.mutantsTested} of ${report.candidatesGenerated} tested${truncNotes.length ? `; ${truncNotes.join(', ')}` : ''})`
      : ''

  lines.push(
    `  Baseline  ${report.baseline.provedLaws} proved (${report.baseline.lawFiles.length} ${report.baseline.lawFiles.length === 1 ? 'file' : 'files'}, ${report.baseline.obligations} ${report.baseline.obligations === 1 ? 'theorem' : 'theorems'})`,
  )
  lines.push(`  Mutants   ${parts.join(dim(', ')) || 'none'}${dim(scope)}`)
  lines.push(
    `  Time      ${report.durationMs} ms ${dim(`(discover ${report.timings.discoverMs} ms, stage ${report.timings.stageMs} ms, baseline ${report.timings.baselineMs} ms, mutate ${report.timings.mutateMs} ms)`)}`,
  )

  return lines.join('\n') + '\n'
}

export async function audit(
  cwd: string,
  filters: string[],
  json: boolean,
  limit: number,
  changed?: string,
  regressions = false,
): Promise<void> {
  const report = await runAudit({
    cwd,
    filters,
    limit,
    ...(changed !== undefined ? { changed } : {}),
  })
  process.stdout.write(
    formatAudit(report, {
      color: process.stdout.isTTY === true && !json,
      json,
      regressions,
    }),
  )
}

if (process.env['PUDDING_AUDIT_WORKER'] === '1' && typeof process.send === 'function') {
  void runWorkerLoop()
}
