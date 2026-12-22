#!/usr/bin/env node
import { existsSync, readFileSync, rmSync, watch as watchFiles } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { createInterface } from 'node:readline/promises'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'

import type { Reporter } from './report.ts'
import type { RunOptions } from './runner.ts'

const HELP = `pudding: prove laws about TypeScript functions

Usage
  pudding [filters...] [options]   check law files; filters match parts of their paths
  pudding audit [filters...]       check laws against mutations of their implementations
  pudding diff <base>              compare law declarations with a Git revision
  pudding watch [filters...]       check again whenever a file changes
  pudding install-lean             download the Lean runtime
  pudding skill                    print the bundled agent SKILL.md

Options
  -t, --name <pattern>   only laws whose name matches this regular expression
  -w, --watch            same as the watch command
      --regressions      show runnable tests for concrete counterexamples or differing survivors
      --changed <base>   audit implementations affected by changes since a Git revision
      --limit <n>        maximum mutations to check with audit (default: 24)
      --json             write machine-readable results
      --strict           fail when a law was only executed, not proved
      --reporter <name>  default, verbose, json or github
      --no-cache         ignore results from earlier runs
      --no-cross-check   do not execute laws against the real code
      --emit <file>      also write the generated Lean source to <file>
      --receipt <file>   write a JSON verification receipt to <file>
      --cwd <dir>        project directory (default: current directory)
      --full             with install-lean: keep the whole toolchain
      --local            with install-lean: install into ./.toolchain, not the shared cache
  -v, --version
  -h, --help
`

const REPORTERS = ['default', 'verbose', 'json', 'github']
const IGNORED = /(^|[\\/])(node_modules|\.git|dist|\.pudding|\.toolchain|\.lab)([\\/]|$)/

function clearStaleReceiptFromArgv(argv: readonly string[]): void {
  let cwd = process.cwd()
  let receipt: string | undefined
  let command: string | undefined

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!

    if (arg === '--') {
      command ??= argv[i + 1]
      break
    }

    if (!arg.startsWith('-')) command ??= arg

    if (arg === '--cwd' && i + 1 < argv.length) cwd = resolve(argv[++i]!)
    else if (arg.startsWith('--cwd=')) cwd = resolve(arg.slice('--cwd='.length))
    else if (arg === '--receipt' && i + 1 < argv.length) receipt = argv[++i]!
    else if (arg.startsWith('--receipt=')) receipt = arg.slice('--receipt='.length)
    else if (
      arg === '-t' ||
      arg === '--name' ||
      arg === '--reporter' ||
      arg === '--changed' ||
      arg === '--limit' ||
      arg === '--emit'
    )
      i++
  }

  if (command === 'diff' || command === 'audit') return

  if (receipt && receipt.trim() !== '') {
    try {
      rmSync(resolve(cwd, receipt), { force: true })
    } catch {}
  }
}

async function main(): Promise<void> {
  clearStaleReceiptFromArgv(process.argv.slice(2))
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      name: { type: 'string', short: 't' },
      changed: { type: 'string' },
      regressions: { type: 'boolean' },
      limit: { type: 'string' },
      watch: { type: 'boolean', short: 'w' },
      strict: { type: 'boolean' },
      reporter: { type: 'string' },
      'no-cache': { type: 'boolean' },
      'no-cross-check': { type: 'boolean' },
      emit: { type: 'string' },
      receipt: { type: 'string' },
      cwd: { type: 'string' },
      full: { type: 'boolean' },
      local: { type: 'boolean' },
      version: { type: 'boolean', short: 'v' },
      help: { type: 'boolean', short: 'h' },
      json: { type: 'boolean' },
      verbose: { type: 'boolean' },
    },
  })
  const cwd = resolve(values.cwd ?? process.cwd())
  if (values.help) return void process.stdout.write(HELP)

  if (values.version) {
    const manifest = JSON.parse(
      readFileSync(join(dirname(dirname(fileURLToPath(import.meta.url))), 'package.json'), 'utf8'),
    ) as { version: string }
    return void console.log(manifest.version)
  }

  if (positionals[0] === 'install-lean') {
    const { installLean } = await import('./install.ts')
    return void (await installLean(cwd, {
      full: !!values.full,
      local: !!values.local,
      log: (line) => console.log(line),
    }))
  }

  if (positionals[0] === 'skill') {
    const skillPath = join(
      dirname(dirname(fileURLToPath(import.meta.url))),
      'crates',
      'cargo-pudding',
      'skills',
      'pudding',
      'SKILL.md',
    )
    return void process.stdout.write(readFileSync(skillPath, 'utf8'))
  }

  const watching = values.watch || positionals[0] === 'watch'
  const filters = positionals[0] === 'watch' ? positionals.slice(1) : positionals
  const named = values.reporter ?? (values.json ? 'json' : values.verbose ? 'verbose' : undefined)

  if (named !== undefined && !REPORTERS.includes(named))
    throw new Error(`unknown reporter \`${named}\`; choose one of ${REPORTERS.join(', ')}`)

  if (values.receipt !== undefined && values.receipt.trim() === '')
    throw new Error('missing value for --receipt')

  const [command, ...rest] = positionals

  if (values.changed !== undefined && command !== 'audit')
    throw new Error('--changed requires audit')

  if (values.limit !== undefined && command !== 'audit') throw new Error('--limit requires audit')

  if (command === 'audit' || command === 'diff') {
    for (const key of Object.keys(values)) {
      if (
        ![
          'cwd',
          'json',
          'reporter',
          'limit',
          'changed',
          ...(command === 'audit' ? ['regressions'] : []),
        ].includes(key)
      )
        throw new Error(`--${key} does not apply to ${command}`)
    }

    if (named && named !== 'json' && named !== 'default')
      throw new Error(`${command} supports the default and json reporters`)

    if (command === 'diff') {
      if (rest.length !== 1 || !rest[0]) throw new Error('usage: pudding diff <base>')
      const { diff } = await import('./diff.ts')
      return diff(cwd, rest[0], named === 'json')
    }

    const limit = Number(values.limit ?? 24)

    if (!Number.isSafeInteger(limit) || limit < 1)
      throw new Error('--limit needs a positive integer')

    const { audit } = await import('./audit.ts')
    return audit(cwd, rest, named === 'json', limit, values.changed, values.regressions)
  }

  const [{ run }, { format }] = await Promise.all([import('./runner.ts'), import('./report.ts')])
  const options: RunOptions = {
    cwd,
    ...(filters.length ? { files: filters } : {}),
    ...(values.name ? { name: values.name } : {}),
    ...(values.regressions ? { regressions: true } : {}),
    ...(values.strict ? { strict: true } : {}),
    ...(values['no-cache'] ? { cache: false } : {}),
    ...(values['no-cross-check'] ? { crossCheck: false } : {}),
    ...(values.emit ? { emit: values.emit } : {}),
    ...(values.receipt !== undefined ? { receipt: values.receipt } : {}),
  }

  const once = async (override?: Partial<RunOptions>) => {
    const report = await run({ ...options, ...override })
    const reporter = (named ??
      report.reporter ??
      (process.env['GITHUB_ACTIONS'] ? 'github' : 'default')) as Reporter
    process.stdout.write(
      format(report, {
        cwd,
        color: process.stdout.isTTY === true && reporter !== 'json',
        reporter,
      }),
    )
    return report.ok
  }

  if (!watching) return once().then((ok) => void (process.exitCode = ok ? 0 : 1))
  const ignoreReceipt = values.receipt ? resolve(cwd, values.receipt) : undefined
  return watch(cwd, once, ignoreReceipt)
}

async function watch(
  cwd: string,
  once: (override?: Partial<RunOptions>) => Promise<boolean>,
  ignoreReceipt?: string,
): Promise<void> {
  const { createWatchSession } = await import('./runner.ts')
  const session = createWatchSession()
  let running = false
  let again = false
  let pendingFiles: Set<string> | 'all' = 'all'
  let timer: NodeJS.Timeout | undefined
  const interactive = process.stdout.isTTY === true

  const cycle = async () => {
    if (running) return void (again = true)
    running = true

    do {
      again = false
      const target = pendingFiles
      pendingFiles = new Set()
      let lawFiles: string[] | undefined

      if (target !== 'all') {
        const hit = new Set<string>()
        let needAll = false

        for (const file of target) {
          const affected = session.affected(file)

          if (!affected) {
            needAll = true
            break
          }

          for (const lawFile of affected) hit.add(lawFile)
        }

        if (!needAll) {
          if (!hit.size) continue
          lawFiles = [...hit].sort()
        }
      }

      if (interactive) process.stdout.write('\x1b[2J\x1b[3J\x1b[H')
      if (!lawFiles) session.close()

      try {
        await once({
          session,
          ...(lawFiles
            ? { lawFiles, ...(target !== 'all' ? { changedFiles: [...target] } : {}) }
            : {}),
        })
      } catch (error) {
        process.stderr.write(`pudding: ${error instanceof Error ? error.message : String(error)}\n`)
      }

      process.stdout.write(
        interactive
          ? '\n  Watching for changes. Press q to quit, enter to check again.\n'
          : '\n  Watching for changes.\n',
      )
    } while (again)

    running = false
  }

  watchFiles(cwd, { recursive: true }, (event, file) => {
    if (!file || IGNORED.test(file) || !/\.(m?[jt]sx?|c[jt]s|json)$/.test(file)) return
    const full = resolve(cwd, file)
    if (ignoreReceipt && full === ignoreReceipt) return
    const tracked = (session.affected(full)?.length ?? 0) > 0

    if (
      file.endsWith('.json') ||
      /pudding\.config\./.test(file) ||
      (event === 'rename' && (!existsSync(full) || !tracked)) ||
      (/\.law\.[mc]?[jt]sx?$/.test(file) && !tracked)
    ) {
      pendingFiles = 'all'
    } else if (pendingFiles !== 'all') pendingFiles.add(full)

    clearTimeout(timer)
    timer = setTimeout(() => void cycle(), 60)
  })

  const shutdown = () => {
    session.close()
    process.exit(0)
  }

  process.on('SIGINT', shutdown)
  process.on('SIGTERM', shutdown)

  if (process.stdin.isTTY) {
    process.stdin.setRawMode(true)
    process.stdin.resume()
    process.stdin.on('data', (data) => {
      const key = data.toString()
      if (key === 'q' || key === '\x03') shutdown()

      if (key === '\r' || key === '\n') {
        pendingFiles = 'all'
        void cycle()
      }
    })
  }

  await cycle()
}

async function offerInstall(): Promise<boolean> {
  const { installLean, LEAN_VERSION } = await import('./install.ts')
  const prompt = createInterface({ input: process.stdin, output: process.stdout })
  const answer = await prompt.question(
    `Lean ${LEAN_VERSION} is not installed. Download it now? [Y/n] `,
  )
  prompt.close()
  if (answer.trim() !== '' && !/^y/i.test(answer.trim())) return false
  await installLean(process.cwd(), { full: false, local: false, log: (line) => console.log(line) })
  return true
}

try {
  await main()
} catch (error) {
  if (
    process.stdin.isTTY &&
    process.stdout.isTTY &&
    error instanceof (await import('./runner.ts')).LeanMissing &&
    (await offerInstall())
  )
    await main()
  else {
    process.stderr.write(`pudding: ${error instanceof Error ? error.message : String(error)}\n`)
    process.exitCode = 2
  }
}
