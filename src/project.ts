import { createHash } from 'node:crypto'
import {
  existsSync,
  globSync,
  mkdirSync,
  readFileSync,
  renameSync,
  rmSync,
  statSync,
  writeFileSync,
} from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import { threadId } from 'node:worker_threads'

import { API, SyntaxKind as K, type Checker, type Node, type Program } from './compiler.ts'

import type { Config } from './index.ts'

export function collectDependencies(
  program: Program,
  checker: Checker,
  entry: string,
): Set<string> {
  const visited = new Set<string>([resolve(entry)])
  const queue = [entry]

  while (queue.length) {
    const current = queue.pop()!
    const source = program.getSourceFile(current)
    if (!source) continue

    const addFile = (fileName: string) => {
      const full = resolve(fileName)
      if (visited.has(full)) return
      const target = program.getSourceFile(fileName) ?? program.getSourceFile(full)

      if (
        target &&
        (program.isSourceFileFromExternalLibrary(target) ||
          program.isSourceFileDefaultLibrary(target))
      )
        return

      visited.add(full)
      queue.push(target ? target.fileName : full)
    }

    const addSpecifier = (specifier?: Node) => {
      if (!specifier || specifier.kind !== K.StringLiteral) return
      const symbol = checker.getSymbolAtLocation(specifier)
      const target = (symbol?.valueDeclaration ?? symbol?.declarations[0])
        ?.resolve()
        ?.getSourceFile()

      if (
        !target ||
        program.isSourceFileFromExternalLibrary(target) ||
        program.isSourceFileDefaultLibrary(target)
      )
        return

      addFile(target.fileName)
    }

    const visit = (node: AstNode) => {
      if (
        (node.kind === K.ImportDeclaration || node.kind === K.ExportDeclaration) &&
        node.moduleSpecifier
      ) {
        addSpecifier(node.moduleSpecifier)
      } else if (
        K.ImportType !== undefined &&
        node.kind === K.ImportType &&
        node.argument?.kind === K.LiteralType &&
        node.argument.literal?.kind === K.StringLiteral
      ) {
        addSpecifier(node.argument.literal)
      } else if (
        K.ImportEqualsDeclaration !== undefined &&
        node.kind === K.ImportEqualsDeclaration &&
        node.moduleReference?.kind === K.ExternalModuleReference
      ) {
        addSpecifier(node.moduleReference.expression)
      }

      node.forEachChild(visit)
    }

    visit(source)
    const referenced = (source as { referencedFiles?: readonly { fileName: string }[] })
      .referencedFiles

    if (referenced) {
      for (const ref of referenced) {
        const target = resolve(dirname(current), ref.fileName)
        if (existsSync(target) || program.getSourceFile(target)) addFile(target)
      }
    }

    for (const match of source.text.matchAll(
      /^[ \t]*\/\/\/[ \t]*<reference[ \t]+path[ \t]*=[ \t]*["']([^"']+)["']/gm,
    )) {
      const target = resolve(dirname(current), match[1]!)
      if (existsSync(target) || program.getSourceFile(target)) addFile(target)
    }
  }

  return visited
}

export const CONFIG_NAMES = [
  'pudding.config.ts',
  'pudding.config.mts',
  'pudding.config.js',
  'pudding.config.mjs',
]

export async function loadConfig(
  cwd: string,
): Promise<{ config: Config; file: string | undefined }> {
  for (const name of CONFIG_NAMES) {
    const file = join(cwd, name)
    if (!existsSync(file)) continue
    const module = (await import(
      `${pathToFileURL(file).href}?changed=${statSync(file).mtimeMs}`
    )) as { default?: Config }
    return { config: module.default ?? {}, file }
  }

  return { config: {}, file: undefined }
}

export function replaceFile(file: string, text: string): void {
  const partial = `${file}.${process.pid}.${threadId}.tmp`

  try {
    writeFileSync(partial, text)
    renameSync(partial, file)
  } catch (error) {
    try {
      rmSync(partial, { force: true })
    } catch {}

    throw error
  }
}

export function writeProject(
  directory: string,
  base: string | undefined,
  lawFiles: string[],
  partial: boolean,
): string {
  const defaults = join(directory, 'tsconfig.defaults.json')
  const subset = createHash('sha256').update(lawFiles.join('\0')).digest('hex').slice(0, 12)
  const project = join(directory, partial ? `tsconfig.${subset}.json` : 'tsconfig.json')

  const write = (file: string, value: unknown) => {
    const text = JSON.stringify(value, null, 2) + '\n'
    if (!existsSync(file) || readFileSync(file, 'utf8') !== text) replaceFile(file, text)
  }

  mkdirSync(directory, { recursive: true })
  write(defaults, {
    compilerOptions: {
      target: 'ESNext',
      module: 'Preserve',
      moduleResolution: 'Bundler',
      strict: true,
      skipLibCheck: true,
    },
  })
  write(project, {
    extends: base ? [defaults, base] : [defaults],
    compilerOptions: {
      noEmit: true,
      allowImportingTsExtensions: true,
      composite: false,
      incremental: false,
      declaration: false,
    },
    files: lawFiles,
    include: [],
    exclude: [],
  })
  return project
}

export function discoverLaws(cwd: string, config: Config): string[] {
  return globSync(config.include ?? ['**/*.law.ts'], {
    cwd,
    exclude: ['**/node_modules/**', '**/.toolchain/**', ...(config.exclude ?? [])],
  })
    .sort()
    .map((file) => resolve(cwd, file))
}

export function openProject(api: InstanceType<typeof API>, path: string, changed?: string[]) {
  const open = { openProjects: [path], ...(changed?.length ? { fileChanges: { changed } } : {}) }
  const snapshot =
    'createSnapshot' in api && typeof api.createSnapshot === 'function'
      ? api.createSnapshot(open)
      : api.updateSnapshot(open)
  return snapshot.getProject(path) ?? snapshot.getProjects()[0]
}

export interface AstNode extends Node {
  readonly asteriskToken?: Node
  readonly dotDotDotToken?: Node
  readonly modifiers?: readonly AstNode[]
  readonly whenTrue?: AstNode
  readonly whenFalse?: AstNode
  readonly operatorToken?: AstNode
  readonly text?: string
  readonly rawText?: string
  readonly operator?: number
  readonly flags: number
  readonly isTypeOnly?: boolean
  readonly expression?: AstNode
  readonly name?: AstNode
  readonly propertyName?: AstNode
  readonly arguments?: readonly AstNode[]
  readonly typeArguments?: readonly AstNode[]
  readonly parameters?: readonly AstNode[]
  readonly body?: AstNode
  readonly statements?: readonly AstNode[]
  readonly properties?: readonly AstNode[]
  readonly initializer?: AstNode
  readonly declarationList?: AstNode
  readonly declarations?: readonly AstNode[]
  readonly type?: AstNode
  readonly typeName?: AstNode
  readonly types?: readonly AstNode[]
  readonly elements?: readonly AstNode[]
  readonly thenStatement?: AstNode
  readonly elseStatement?: AstNode
  readonly importClause?: AstNode
  readonly namedBindings?: AstNode
  readonly exportClause?: AstNode
  readonly moduleSpecifier?: AstNode
  readonly moduleReference?: AstNode
  readonly argument?: AstNode
  readonly literal?: AstNode
  readonly operand?: AstNode
  readonly phaseModifier?: number
  readonly left?: AstNode
  readonly right?: AstNode
  readonly elementType?: AstNode
}

export function stripJsonc(text: string): string {
  const clean = text.replace(/"(?:[^"\\]|\\.)*"|\/\/[^\r\n]*|\/\*[\s\S]*?\*\//g, (token) =>
    token.startsWith('"') ? token : ' ',
  )
  return clean.replace(/"(?:[^"\\]|\\.)*"|,\s*(?=[}\]])/g, (token) =>
    token.startsWith('"') ? token : '',
  )
}
