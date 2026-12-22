import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import {
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  statSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs'
import { tmpdir } from 'node:os'
import { isAbsolute, join, relative } from 'node:path'
import { after, describe, test } from 'node:test'

import { audit, classifyMutantReport, runAudit, type AuditReport } from '../dist/audit.js'
import { locateLean, type Report } from '../dist/runner.js'

const repoRoot = join(import.meta.dirname, '..')
const cliPath = join(repoRoot, 'dist', 'cli.js')
const fixtures = join(import.meta.dirname, 'fixtures')
const lean = locateLean({}, repoRoot)
if (isAbsolute(lean)) process.env['PUDDING_LEAN'] = lean

const cacheDirectory = mkdtempSync(join(tmpdir(), 'pudding-audit-cache-'))
process.env['PUDDING_CACHE_DIR'] = cacheDirectory
after(() => rmSync(cacheDirectory, { recursive: true, force: true }))

const ORIGINAL_MONEY_TS = `export function clamp(x: bigint, lo: bigint, hi: bigint): bigint {
  if (x < lo) return lo
  if (x > hi) return hi
  return x
}

export function abs(x: bigint) {
  return x < 0n ? -x : x
}

export function applyBasisPoints(amount: bigint, bps: bigint): bigint {
  return (amount * bps) / 10_000n
}

export function perPart(total: bigint, parts: bigint): bigint {
  return total / parts
}

export function roundToDollars(cents: bigint): bigint {
  const half = cents < 0n ? -50n : 50n
  return (cents + half) / 100n
}
`

const ORIGINAL_MONEY_LAW_TS = `import { domain, expect, law } from '@bytewaveco/pudding'

import { abs, applyBasisPoints, clamp, perPart, roundToDollars } from './money.ts'

law('clamp stays within its bounds', domain<[bigint, bigint, bigint]>(), ([x, lo, hi]) => {
  if (lo <= hi) {
    expect(clamp(x, lo, hi) >= lo).toBe(true)
    expect(clamp(x, lo, hi) <= hi).toBe(true)
  }
})

law(
  'clamp is idempotent when the bounds are ordered',
  domain<[bigint, bigint, bigint]>(),
  ([x, lo, hi]) => {
    if (lo <= hi) expect(clamp(clamp(x, lo, hi), lo, hi)).toEqual(clamp(x, lo, hi))
  },
)

law('abs is never negative and ignores sign', domain<bigint>(), (x) => {
  expect(abs(x) >= 0n).toBe(true)
  expect(abs(-x)).toEqual(abs(x))
})

law('a full rate returns the amount', domain<bigint>(), (amount) => {
  expect(applyBasisPoints(amount, 10_000n)).toEqual(amount)
})

law('rounding is symmetric around zero', domain<bigint>(), (cents) => {
  expect(roundToDollars(-cents)).toEqual(-roundToDollars(cents))
})

law('rounding never moves by more than half a dollar', domain<bigint>(), (cents) => {
  const difference = roundToDollars(cents) * 100n - cents
  expect(difference <= 50n && difference >= -50n).toBe(true)
})

law('nothing split into parts is nothing', domain<[bigint, bigint]>(), ([total, parts]) => {
  if (parts !== 0n) expect(perPart(total - total, parts)).toEqual(0n)
})

law(
  'a product of positives is positive',
  domain<[bigint, bigint]>(),
  ([a, b]) => {
    if (a > 0n && b > 0n) expect(a * b > 0n).toBe(true)
  },
  { proof: 'intro h; simp_all; exact Int.mul_pos h.1 h.2' },
)
`

function makeTempProject(files: Record<string, string>): string {
  const dir = mkdtempSync(join(fixtures, '.tmp-audit-'))

  for (const [rel, content] of Object.entries(files)) {
    const full = join(dir, rel)
    mkdirSync(join(full, '..'), { recursive: true })
    writeFileSync(full, content)
  }

  return dir
}

function snapshotTree(root: string): Map<string, { content: string; mtimeMs: number }> {
  const out = new Map<string, { content: string; mtimeMs: number }>()

  const walk = (dir: string) => {
    for (const entry of readdirSync(dir, { withFileTypes: true })) {
      const full = join(dir, entry.name)
      const rel = relative(root, full).replaceAll('\\', '/')

      if (entry.isDirectory()) {
        out.set(rel + '/', { content: '<dir>', mtimeMs: 0 })
        walk(full)
      } else {
        const st = statSync(full)
        out.set(rel, { content: readFileSync(full, 'utf8'), mtimeMs: st.mtimeMs })
      }
    }
  }

  walk(root)
  return out
}

function runCliAudit(cwd: string, args: string[]): string {
  return execFileSync(process.execPath, [cliPath, 'audit', '--cwd', cwd, ...args], {
    encoding: 'utf8',
    env: process.env,
  })
}

test('audits extensionless imports when the temporary directory is a symlink', (t) => {
  const cwd = makeTempProject({
    'increment.ts': 'export function increment(x: bigint) { return x + 1n }',
    'increment.law.ts': `import { domain, expect, law } from '@bytewaveco/pudding'
import { increment } from './increment'
law('increments', domain<bigint>(), x => expect(increment(x)).toBe(x + 1n))`,
  })
  t.after(() => rmSync(cwd, { recursive: true, force: true }))
  const alias = join(cwd, 'temp')
  symlinkSync(tmpdir(), alias, 'junction')
  const output = execFileSync(
    process.execPath,
    [cliPath, 'audit', '--cwd', cwd, '--json', '--limit', '1'],
    {
      encoding: 'utf8',
      env: { ...process.env, TMPDIR: alias, TEMP: alias, TMP: alias },
    },
  )
  assert.equal((JSON.parse(output) as AuditReport).counts.killed, 1)
})

describe('specification mutation audit', () => {
  test('detects original money spec holes (clamp -> lo, abs -> 0n, applyBasisPoints -> amount) and kills genuine violations', async () => {
    const dir = makeTempProject({
      'money.ts': ORIGINAL_MONEY_TS,
      'money.law.ts': ORIGINAL_MONEY_LAW_TS,
    })

    try {
      const report = await runAudit({ cwd: dir, limit: 24 })
      assert.equal(report.advisory, true)
      assert.match(report.notice, /advisory/i)
      assert.equal(report.baseline.provedLaws, 8)
      assert.equal(report.counts.inconclusive, 0)

      const findMutant = (fn: string, descPattern: RegExp) => {
        const found = report.mutants.find(
          (m) => m.functionName === fn && descPattern.test(m.description),
        )
        assert.ok(found, `expected mutant for ${fn} matching ${descPattern}`)
        return found
      }

      const clampLo = findMutant('clamp', /return lo\b/)
      assert.equal(clampLo.status, 'survived')
      assert.equal(clampLo.reason, 'proved')
      assert.equal(clampLo.lawsProved, 8)

      const absZero = findMutant('abs', /always return 0n/)
      assert.equal(absZero.status, 'survived')
      assert.equal(absZero.reason, 'proved')
      assert.equal(absZero.lawsProved, 8)

      const bpsIgnore = findMutant('applyBasisPoints', /return amount\b.*ignores bps/)
      assert.equal(bpsIgnore.status, 'survived')
      assert.equal(bpsIgnore.reason, 'proved')
      assert.equal(bpsIgnore.lawsProved, 8)

      const absIdentity = findMutant('abs', /return x\b/)
      assert.equal(absIdentity.status, 'killed')
      assert.equal(absIdentity.reason, 'counterexample')
      assert.ok(absIdentity.killedBy?.inputs && Object.keys(absIdentity.killedBy.inputs).length > 0)

      const roundZero = findMutant('roundToDollars', /always return 0n/)
      assert.equal(roundZero.status, 'killed')
      assert.equal(roundZero.reason, 'counterexample')
      assert.ok(roundZero.killedBy?.inputs)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test('reports zero survivors when specifications tightly pin the implementation (examples/jobs)', async () => {
    const report = await runAudit({ cwd: repoRoot, filters: ['jobs'], limit: 24 })
    assert.equal(report.advisory, true)
    assert.equal(report.baseline.provedLaws, 2)
    assert.ok(report.mutantsTested >= 4)
    assert.equal(report.counts.survived, 0)
    assert.equal(report.counts.inconclusive, 0)
    assert.equal(report.counts.killed, report.mutantsTested)

    for (const mutant of report.mutants) {
      assert.equal(mutant.reason, 'counterexample')
      assert.ok(mutant.killedBy)
    }
  })

  test('makes zero writes to the original project and does not overwrite receipt or emit files', async () => {
    const dir = makeTempProject({
      'pudding.config.ts': `export default {
  include: ['**/*.law.ts'],
  strict: false,
  crossCheck: false,
  receipt: 'existing-receipt.json',
  emit: 'existing-emit.lean',
}\n`,
      'existing-receipt.json': '{"sentinel":"keep-receipt"}\n',
      'existing-emit.lean': '-- sentinel lean file\n',
      'calc.ts': `export function double(x: bigint): bigint {
  return x + x
}
`,
      'calc.law.ts': `import { domain, expect, law } from '@bytewaveco/pudding'
import { double } from './calc.ts'

law('double adds a value to itself', domain<bigint>(), (x) => {
  expect(double(x)).toEqual(x * 2n)
})
`,
    })

    try {
      const before = snapshotTree(dir)
      const jsonOutput = runCliAudit(dir, ['--json', '--limit', '6'])

      for (const command of ['audit', 'diff']) {
        const bad = spawnSync(
          process.execPath,
          [cliPath, '--cwd', dir, '--receipt', 'existing-receipt.json', command],
          { encoding: 'utf8' },
        )
        assert.equal(bad.status, 2)
        assert.match(bad.stderr, /--receipt does not apply/)
      }

      const afterSnap = snapshotTree(dir)

      assert.deepEqual([...afterSnap.keys()].sort(), [...before.keys()].sort())

      for (const [key, prev] of before) {
        const next = afterSnap.get(key)!
        assert.equal(next.content, prev.content, `${key} content changed`)
        assert.equal(next.mtimeMs, prev.mtimeMs, `${key} mtime changed`)
      }

      const parsed = JSON.parse(jsonOutput) as AuditReport
      assert.equal(parsed.advisory, true)
      assert.equal(parsed.counts.survived, 0)
      assert.ok(parsed.counts.killed > 0)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test('distinguishes unproved mutations as inconclusive rather than killed or survived', async () => {
    const dir = makeTempProject({
      'pos.ts': `export function posProduct(a: bigint, b: bigint): bigint {
  return a * b + 0n
}
`,
      'pos.law.ts': `import { domain, expect, law } from '@bytewaveco/pudding'
import { posProduct } from './pos.ts'

law(
  'product of positives is positive',
  domain<[bigint, bigint]>(),
  ([a, b]) => {
    if (a > 0n && b > 0n) expect(posProduct(a, b) > 0n).toBe(true)
  },
  { proof: 'intro h; simp_all; exact Int.mul_pos h.1 h.2' },
)
`,
    })

    try {
      const report = await runAudit({ cwd: dir, limit: 24 })
      assert.equal(report.baseline.provedLaws, 1)

      const zeroToOne = report.mutants.find(
        (m) => m.functionName === 'posProduct' && m.description.includes('replace `0n` with `1n`'),
      )
      assert.ok(zeroToOne, 'expected literal mutation 0n -> 1n')
      assert.equal(zeroToOne.status, 'inconclusive')
      assert.equal(zeroToOne.reason, 'unproved')

      const constZero = report.mutants.find(
        (m) => m.functionName === 'posProduct' && m.description === 'always return 0n',
      )
      assert.ok(constZero)
      assert.equal(constZero.status, 'killed')
      assert.equal(constZero.reason, 'counterexample')
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test('time-bounds hanging mutations and recovers cleanly for remaining mutants', async () => {
    const dir = makeTempProject({
      'loop.ts': `export function countTo(n: bigint): bigint {
  let i = 0n
  while (i < n) {
    i = i + 1n
  }
  return i
}
`,
      'loop.law.ts': `import { domain, expect, law } from '@bytewaveco/pudding'
import { countTo } from './loop.ts'

law('countTo matches small positive inputs', domain<1n | 2n | 3n | 4n>(), (n) => {
  expect(countTo(n)).toEqual(n)
})
`,
    })

    try {
      const started = performance.now()
      const report = await runAudit({
        cwd: dir,
        limit: 20,
        mutantTimeoutMs: 1_500,
        totalTimeoutMs: 25_000,
        concurrency: 2,
      })
      const elapsed = performance.now() - started

      assert.ok(elapsed < 15_000, `expected bounded completion, took ${Math.round(elapsed)} ms`)

      const infiniteLoop = report.mutants.find(
        (m) => m.functionName === 'countTo' && m.description === 'change `+` to `-`',
      )
      assert.ok(infiniteLoop, 'expected arithmetic mutation + -> - in while loop')
      assert.equal(infiniteLoop.status, 'inconclusive')
      assert.equal(infiniteLoop.reason, 'timeout')

      assert.ok(report.counts.killed >= 2)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test('only calls a mutant survived when exact same baseline laws proved without crosscheck warnings', () => {
    const cwd = '/tmp/proj'

    const baseReport = (overrides: Partial<Report>): Report => ({
      ok: true,
      laws: [
        {
          name: 'law A',
          file: '/tmp/proj/a.law.ts',
          line: 3,
          column: 1,
          status: 'proved',
          findings: [],
          notes: [],
          obligations: 1,
          cases: 0,
        },
      ],
      errors: [],
      warnings: [],
      counts: { proved: 1, checked: 0, sampled: 0, failed: 0, skipped: 0, todo: 0 },
      obligations: 1,
      cachedObligations: 0,
      cases: 0,
      durationMs: 10,
      retried: 0,
      timings: { typescript: 1, prove: 1, retry: 0, crossCheck: 1 },
      lean: '4.36.0',
      compiler: 'TypeScript 7.0.2',
      ...overrides,
    })

    const expected = new Set(['a.law.ts::law A::3:1'])

    assert.equal(classifyMutantReport(baseReport({}), expected, cwd).status, 'survived')

    const skippedCrossCheck = classifyMutantReport(
      baseReport({ warnings: ['a.law.ts was not compared with the running code: timed out'] }),
      expected,
      cwd,
    )
    assert.equal(skippedCrossCheck.status, 'inconclusive')
    assert.equal(skippedCrossCheck.reason, 'crosscheck')

    const droppedLaw = classifyMutantReport(
      baseReport({
        laws: [],
        counts: { proved: 0, checked: 0, sampled: 0, failed: 0, skipped: 0, todo: 0 },
      }),
      expected,
      cwd,
    )
    assert.equal(droppedLaw.status, 'inconclusive')
    assert.equal(droppedLaw.reason, 'law-set-changed')

    const typeError = classifyMutantReport(
      baseReport({ ok: false, laws: [], errors: ['a.ts:1:1 TS2322: bad type'] }),
      expected,
      cwd,
    )
    assert.equal(typeError.status, 'inconclusive')
    assert.equal(typeError.reason, 'typecheck')

    const mismatch = classifyMutantReport(
      baseReport({
        ok: false,
        laws: [
          {
            name: 'law A',
            file: '/tmp/proj/a.law.ts',
            line: 3,
            column: 1,
            status: 'failed',
            findings: [
              {
                kind: 'mismatch',
                message: 'model disagreed',
                file: '/tmp/proj/a.law.ts',
                line: 3,
                column: 1,
              },
            ],
            notes: [],
            obligations: 1,
            cases: 0,
          },
        ],
      }),
      expected,
      cwd,
    )
    assert.equal(mismatch.status, 'inconclusive')
    assert.equal(mismatch.reason, 'mismatch')
  })

  test('throws on invalid arguments, failing baselines, and non-strict executed-only baselines', async () => {
    await assert.rejects(() => audit(repoRoot, ['jobs'], false, 0), /positive integer/)
    await assert.rejects(() => audit(repoRoot, ['jobs'], false, -5), /positive integer/)
    await assert.rejects(() => audit(repoRoot, ['does-not-exist-xyz'], false, 5), /no law file/)

    const failingDir = makeTempProject({
      'bad.ts': 'export function f(x: bigint): bigint { return x }\n',
      'bad.law.ts': `import { domain, expect, law } from '@bytewaveco/pudding'
import { f } from './bad.ts'
law('false law', domain<bigint>(), (x) => { expect(f(x)).toEqual(0n) })
`,
    })

    const sampledDir = makeTempProject({
      'fallback.ts': `export function touch(xs: readonly bigint[]): bigint {
  return [...xs].copyWithin(0, 0)[0] ?? 0n
}
`,
      'fallback.law.ts': `import { domain, expect, law } from '@bytewaveco/pudding'
import { touch } from './fallback.ts'
law('sampled law', domain<[bigint, bigint]>(), ([a, b]) => {
  expect(touch([a, b])).toEqual(a)
})
`,
    })

    const skippedDir = makeTempProject({
      'skip.ts': 'export function id(x: bigint): bigint { return x }\n',
      'skip.law.ts': `import { domain, expect, law } from '@bytewaveco/pudding'
import { id } from './skip.ts'
law.skip('skipped', domain<bigint>(), (x) => { expect(id(x)).toEqual(x) })
`,
    })

    try {
      await assert.rejects(
        () => audit(failingDir, [], false, 5),
        /baseline must pass in strict mode/,
      )
      await assert.rejects(
        () => audit(sampledDir, [], false, 5),
        /baseline must pass in strict mode/,
      )
      await assert.rejects(() => audit(skippedDir, [], false, 5), /baseline proved 0 laws/)
    } finally {
      rmSync(failingDir, { recursive: true, force: true })
      rmSync(sampledDir, { recursive: true, force: true })
      rmSync(skippedDir, { recursive: true, force: true })
    }
  })

  test('CLI audit() prints advisory text or valid JSON without throwing on surviving mutants', async () => {
    const dir = makeTempProject({
      'weak.ts': `export function clampLow(x: bigint, lo: bigint): bigint {
  return x < lo ? lo : x
}
`,
      'weak.law.ts': `import { domain, expect, law } from '@bytewaveco/pudding'
import { clampLow } from './weak.ts'

law('result is at least lo', domain<[bigint, bigint]>(), ([x, lo]) => {
  expect(clampLow(x, lo) >= lo).toBe(true)
})
`,
    })

    try {
      const textOut = runCliAudit(dir, ['--limit', '6'])
      assert.match(textOut, /advisory/i)
      assert.match(textOut, /SURVIVED \(advisory\)/)
      assert.match(textOut, /return lo/)

      const jsonOut = runCliAudit(dir, ['--json', '--limit', '6'])
      const report = JSON.parse(jsonOut) as AuditReport
      assert.equal(report.advisory, true)
      assert.ok(report.counts.survived >= 1)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
})

test('changed audit follows Git and TypeScript dependencies before spending its limit', async (t) => {
  const use = (
    name: string,
    importPath: string,
    expected: string,
  ) => `import {domain,expect,law} from '@bytewaveco/pudding'
import { ${name} } from './${importPath}.ts'
law('${name}',domain<bigint>(),x=>expect(${name}(x)).toBe(${expected}))
`

  const root = makeTempProject({
    'pkg/tsconfig.json': '{"compilerOptions":{"strict":true}}',
    'pkg/a.ts': 'export function increment(x:bigint){return x+1n}',
    'pkg/a.law.ts': use('increment', 'a', 'x+1n'),
    'pkg/z.ts':
      "import {unit} from './nested.ts'\nexport function decrement(x:bigint){return x-unit}",
    'pkg/nested.ts': "export { unit } from './value.ts'",
    'pkg/value.ts': 'export const unit = 1n',
    'pkg/z.law.ts': use('decrement', 'z', 'x-1n'),
    'pkg/shared.law.ts': use('decrement', 'z', 'x-1n').replace(
      "law('decrement'",
      "law('second check'",
    ),
  })
  t.after(() => rmSync(root, { recursive: true, force: true }))

  const git = (...args: string[]) =>
    execFileSync(
      'git',
      [
        '-c',
        'user.name=Test',
        '-c',
        'user.email=test@example.com',
        '-c',
        'commit.gpgsign=false',
        ...args,
      ],
      { cwd: root, encoding: 'utf8' },
    ).trim()

  git('init', '-q')
  git('add', '.')
  git('commit', '-qm', 'baseline')
  const cwd = join(root, 'pkg')
  const changed = () => runAudit({ cwd, changed: 'HEAD', limit: 1 })
  const clean = await changed()
  assert.equal(clean.baseline.provedLaws, 3)
  assert.equal(clean.mutantsTested, 0)
  assert.equal(clean.truncatedByLimit, false)
  assert.equal(clean.scope?.baseSha, git('rev-parse', 'HEAD'))
  assert.ok(clean.scope!.skippedCandidates > 1)
  await assert.rejects(runAudit({ cwd, changed: 'not-a-revision' }), /unknown git revision/)

  writeFileSync(join(cwd, 'value.ts'), 'export const unit = 2n - 1n')
  git('add', 'pkg/value.ts')
  const staged = JSON.parse(
    runCliAudit(cwd, ['--changed', 'HEAD', '--json', '--limit', '1']),
  ) as AuditReport
  assert.deepEqual(staged.scope?.affectedLawFiles, ['shared.law.ts', 'z.law.ts'])
  assert.equal(staged.mutants[0]?.file, 'z.ts')
  assert.equal(staged.mutants[0]?.lawsChecked, 2)
  assert.equal(staged.truncatedByLimit, true)
  assert.equal(
    staged.candidatesGenerated + staged.scope!.skippedCandidates,
    clean.scope!.skippedCandidates,
  )
  git('restore', '--source=HEAD', '--staged', '--worktree', 'pkg/value.ts')

  writeFileSync(join(cwd, 'z.law.ts'), use('decrement', 'z', 'x+(-1n)'))
  const edited = await changed()
  assert.deepEqual(edited.scope?.affectedLawFiles, ['z.law.ts'])
  assert.deepEqual(
    edited.mutants.map((m) => [m.id, m.status, m.lawsChecked]),
    staged.mutants.map((m) => [m.id, m.status, m.lawsChecked]),
  )
  writeFileSync(join(cwd, 'z.law.ts'), use('increment', 'a', 'x+1n'))
  const rewired = await changed()
  assert.match(rewired.scope?.fullReason ?? '', /imports changed/)
  assert.equal(rewired.scope?.skippedCandidates, 0)
  git('restore', 'pkg/z.law.ts')
  writeFileSync(join(cwd, 'new.law.ts'), use('increment', 'a', 'x+1n'))
  const added = await changed()
  assert.deepEqual(added.scope?.affectedLawFiles, ['new.law.ts'])
  assert.equal(added.mutants[0]?.file, 'a.ts')
  assert.equal(added.mutants[0]?.lawsChecked, 2)
  rmSync(join(cwd, 'new.law.ts'))

  writeFileSync(
    join(cwd, 'tsconfig.json'),
    '{"compilerOptions":{"strict":true,"noUnusedLocals":true}}',
  )
  const full = await changed()
  assert.match(full.scope?.fullReason ?? '', /tsconfig/)
  assert.equal(full.scope?.skippedCandidates, 0)
  assert.equal(full.candidatesGenerated, clean.scope?.skippedCandidates)
  git('restore', 'pkg/tsconfig.json')
  git('rm', '-q', 'pkg/shared.law.ts')
  const removed = await changed()
  assert.match(removed.scope?.fullReason ?? '', /removed/)
  assert.equal(removed.scope?.skippedCandidates, 0)
  git('restore', '--source=HEAD', '--staged', '--worktree', 'pkg/shared.law.ts')
  git('mv', 'pkg/shared.law.ts', 'pkg/shared.disabled')
  const renamed = await changed()
  assert.match(renamed.scope?.fullReason ?? '', /renamed.*shared\.law\.ts/)
  assert.equal(renamed.scope?.skippedCandidates, 0)

  writeFileSync(join(cwd, 'a.ts'), 'export function increment(x:bigint){return x}')
  await assert.rejects(changed(), /baseline must pass/)
})

test('survivor comparison proves equivalence or shows a distinguishing input and a runnable test', async (t) => {
  const dir = makeTempProject({
    'money.ts': ORIGINAL_MONEY_TS,
    'money.law.ts': ORIGINAL_MONEY_LAW_TS,
  })
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const report = await runAudit({ cwd: dir, limit: 32 })
  const rounding = report.mutants.find((m) => m.kind === 'rounding-boundary')
  assert.equal(rounding?.status, 'survived')
  const analysis = rounding?.analysis
  assert.ok(analysis?.status === 'different')
  assert.match(analysis.inputs.x0!, /^-?50n$/)
  assert.equal(analysis.original, analysis.inputs.x0 === '50n' ? '1n' : '-1n')
  assert.equal(analysis.mutant, '0n')
  assert.ok(
    report.mutants.some((m) => m.functionName === 'abs' && m.analysis?.status === 'equivalent'),
  )
  assert.ok(report.mutants.some((m) => m.kind === 'swap-operands'))
  const regression = join(dir, 'rounding.test.ts')
  writeFileSync(regression, analysis.regression)

  const check = () =>
    spawnSync(process.execPath, ['--test', regression], {
      encoding: 'utf8',
      env: { ...process.env, NODE_TEST_CONTEXT: undefined },
    })

  assert.equal(check().status, 0)
  writeFileSync(join(dir, 'money.ts'), ORIGINAL_MONEY_TS.replace('-50n : 50n', '-49n : 49n'))
  assert.match(check().stdout, /0n !== -?1n/)
})

test('counterexamples replay structured inputs against the named law after a fix', (t) => {
  const source = `import {describe, law, expect, domain} from '@bytewaveco/pudding'
import { negate } from './negate.js'
describe('sign', () => {
  law('preserve', domain<{ pair: [bigint, boolean] }>(), ({pair}) => {
    if (pair[1]) expect(negate(pair[0])).toEqual(pair[0])
  })
})`
  const dir = makeTempProject({
    'sign.law.ts': source,
    'negate.ts': 'export function negate(x: bigint){return -x}',
  })
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const cli = spawnSync(process.execPath, [cliPath, '--cwd', dir, '--regressions', '--json'], {
    encoding: 'utf8',
  })
  assert.equal(cli.status, 1)
  const report = JSON.parse(cli.stdout) as Report
  const testSource = report.laws[0]?.findings[0]?.regression
  assert.ok(testSource, cli.stdout)
  const path = join(dir, 'sign.test.ts')
  writeFileSync(path, testSource)

  const check = () =>
    spawnSync(process.execPath, ['--test', path], {
      encoding: 'utf8',
      env: { ...process.env, NODE_TEST_CONTEXT: undefined },
    })

  assert.match(check().stdout, /expectation failed/)
  writeFileSync(join(dir, 'negate.ts'), 'export function negate(x: bigint){return x}')
  assert.equal(check().status, 0)
  writeFileSync(join(dir, 'sign.law.ts'), source.replace("'sign'", "'renamed'"))
  assert.match(check().stdout, /Expected one law/)
  writeFileSync(
    join(dir, 'sign.law.ts'),
    source.replace(
      'negate(pair[0])',
      '/^no$/.test(String(negate(pair[0]))) ? pair[0] : pair[0]+1n',
    ),
  )
  const fallback = spawnSync(process.execPath, [cliPath, '--cwd', dir, '--regressions', '--json'], {
    encoding: 'utf8',
  })
  const finding = (JSON.parse(fallback.stdout) as Report).laws[0]?.findings[0]
  assert.equal(finding?.message, 'the law fails when executed')
  assert.ok(finding?.regression)
  writeFileSync(path, finding.regression)
  assert.match(check().stdout, /expectation failed/)
})

test('integer comparisons describe their domain and find off-by-one witnesses', async (t) => {
  const cwd = makeTempProject({
    'edge.ts': `export function edge(x: number) {return x < 10 ? 0 : 1}`,
    'edge.law.ts': `import {domain,law,expect,type Integer} from '@bytewaveco/pudding'
import {edge} from './edge.ts'
law('nonnegative', domain<Integer<0,20>>(), x => expect(edge(x) >= 0).toBe(true))`,
  })
  t.after(() => rmSync(cwd, { recursive: true, force: true }))
  const report = await runAudit({ cwd, limit: 12 })
  const next = report.mutants.find((m) => m.description === 'replace `10` with `11`')
  assert.equal(next?.analysis?.status, 'different', JSON.stringify(next))

  if (next?.analysis?.status === 'different') {
    assert.equal(next.analysis.domain, '[Integer]')
    assert.equal(next.analysis.inputs.x0, '10')
  }
})

test('staged workers mutate the aliased source even when tsconfig lives above cwd', async (t) => {
  const root = makeTempProject({
    'tsconfig.json':
      '{"extends":"@fixture/base/tsconfig.json","compilerOptions":{"paths":{"@impl":["./pkg/impl.ts"]}}}',
    'node_modules/@fixture/base/package.json': '{"name":"@fixture/base","version":"1.0.0"}',
    'node_modules/@fixture/base/tsconfig.json': '{"compilerOptions":{"noImplicitAny":false}}',
    'pkg/pudding.config.mjs': "export default {tsconfig:'../tsconfig.json'}",
    'pkg/impl.ts': 'export function inc(x:bigint){return x+1n}',
    'pkg/alias.law.ts': `import {domain,expect,law} from '@bytewaveco/pudding'
import {inc} from '@impl'
function helper(value){return value}
law('increments',domain<bigint>(),x=>expect(inc(x)).toBe(x+1n))`,
  })
  t.after(() => rmSync(root, { recursive: true, force: true }))
  const cwd = join(root, 'pkg')

  const check = async () => {
    const report = await runAudit({ cwd, limit: 1 })
    assert.equal(report.counts.killed, 1, JSON.stringify(report.mutants))
  }

  await check()
  writeFileSync(
    join(root, 'pkg/pudding.config.mjs'),
    "export default {tsconfig:'tsconfig.json', strict:true}",
  )
  writeFileSync(join(root, 'pkg/tsconfig.json'), '{"extends":"../tsconfig.json"}')
  await check()
  writeFileSync(
    join(root, 'tsconfig.json'),
    JSON.stringify({
      extends: '@fixture/base/tsconfig.json',
      compilerOptions: { paths: { '@impl': [join(cwd, 'impl.ts')] } },
    }),
  )
  await check()
})

test('nested package imports resolve within the staged package scope', async (t) => {
  const root = makeTempProject({
    'package.json': '{"type":"module","imports":{"#impl":"./wrong.ts"}}',
    'nested/package.json': '{"type":"module","imports":{"#impl":"./impl.ts"}}',
    'nested/impl.ts': 'export function inc(x:bigint){return x+1n}',
    'nested/tests/alias.law.ts': `import {domain,expect,law} from '@bytewaveco/pudding'
import {inc} from '#impl'
law('increments',domain<bigint>(),x=>expect(inc(x)).toBe(x+1n))`,
  })
  t.after(() => rmSync(root, { recursive: true, force: true }))
  mkdirSync(join(root, 'node_modules/@bytewaveco'), { recursive: true })
  symlinkSync(repoRoot, join(root, 'node_modules/@bytewaveco/pudding'), 'junction')
  const report = await runAudit({ cwd: root, limit: 1 })
  assert.equal(report.counts.killed, 1)
})
