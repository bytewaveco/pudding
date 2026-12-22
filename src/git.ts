import { execFileSync } from 'node:child_process'
import { realpathSync } from 'node:fs'
import { relative, resolve } from 'node:path'

export interface GitChange {
  status: 'modified' | 'added' | 'deleted' | 'renamed' | 'untracked'
  renamedFrom?: string
}

export interface GitContext {
  cwd: string
  repoRoot: string
  prefix: string
  baseSha: string
}

const MAX_GIT_BUFFER = 64 * 1024 * 1024
export const MANIFEST_FILES = new Set([
  'package.json',
  'package-lock.json',
  'pnpm-lock.yaml',
  'yarn.lock',
  'bun.lock',
  'bun.lockb',
])

export const toPosix = (p: string) => p.replaceAll('\\', '/')

function realPathOrResolve(p: string): string {
  try {
    return realpathSync(p)
  } catch {
    return resolve(p)
  }
}

export function runGit(cwd: string, args: string[], input?: string): Buffer {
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

export function resolveGitContext(cwdInput: string, base: string): GitContext {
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

export function collectGitChanges(ctx: GitContext): {
  changes: Map<string, GitChange>
  renames: Map<string, string>
  renamedOld: Set<string>
} {
  const changes = new Map<string, GitChange>()
  const renames = new Map<string, string>()
  const renamedOld = new Set<string>()
  const rawDiff = runGit(ctx.repoRoot, [
    'diff',
    '--name-status',
    '-z',
    '-M',
    '--no-ext-diff',
    '--no-textconv',
    ctx.baseSha,
    '--',
  ]).toString('utf8')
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
