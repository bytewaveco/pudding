import { mkdtempSync, rmSync, statSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'

import { run } from '../dist/runner.js'

const cwd = mkdtempSync(join(import.meta.dirname, '../test/fixtures/.tmp-bench-'))

try {
  writeFileSync(
    join(cwd, 'tsconfig.json'),
    '{"extends":"../../../tsconfig.json","include":["*.ts"],"exclude":[]}',
  )
  const measurements = []

  for (const using of [false, true]) {
    const spec = using
      ? `contract('bounds', domain<[bigint,bigint,bigint]>(), clamp, {
      requires: (_, l, h) => l <= h, ensures: (r, _, l, h) => l <= r && r <= h
    })`
      : ''
    const callers = Array.from(
      { length: 40 },
      (_, i) =>
        `law('cap ${i}', domain<bigint>(), x => expect(clamp(x + ${i}n, 0n, 1000n) <= 1000n).toBe(true)${using ? ', {using:[clamp]}' : ''})`,
    )
    writeFileSync(
      join(cwd, 'bench.law.ts'),
      `import {clamp} from '../../../examples/money.ts'
import {domain,expect,contract,law} from '@bytewaveco/pudding'
${spec}
${callers.join('\n')}`,
    )
    const times = []

    for (let i = 0; i < 5; i++) {
      const report = await run({ cwd, cache: false, strict: true, emit: 'goals.lean' })

      if (
        !report.ok ||
        report.warnings.length ||
        report.counts.proved !== callers.length + Number(using)
      )
        throw new Error(JSON.stringify(report))

      times.push(report.durationMs)

      if (i === 4)
        measurements.push({
          using,
          medianMs: times.sort((a, b) => a - b)[2],
          goals: report.obligations,
          bytes: statSync(join(cwd, 'goals.lean')).size,
        })
    }
  }

  console.table(measurements)
} finally {
  rmSync(cwd, { recursive: true, force: true })
}
