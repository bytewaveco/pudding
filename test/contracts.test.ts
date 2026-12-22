import assert from 'node:assert/strict'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'

import { run } from '../dist/runner.js'

const prelude = `import { law, contract, reference, domain, expect } from '@bytewaveco/pudding'
import { clamp, abs } from './impl.ts'
contract('bounds', domain<[bigint, bigint, bigint]>(), clamp, {
  requires: (_, lo, hi) => lo <= hi,
  ensures: (r, _, lo, hi) => lo <= r && r <= hi
})
`
const impl = `
export function clamp(x:bigint, lo:bigint, hi:bigint) { return x < lo ? lo : x > hi ? hi : x }
export function abs(x: bigint) { return x < 0n ? -x : x }
`

function project() {
  const cwd = mkdtempSync(join(import.meta.dirname, 'fixtures/.tmp-contracts-'))
  const set = (file: string, src: string) => writeFileSync(join(cwd, file), src)
  set('impl.ts', impl)
  set('tsconfig.json', '{"extends":"../../../tsconfig.json", "include":["*.ts"], "exclude":[]}')
  return { cwd, set, close: () => rmSync(cwd, { recursive: true, force: true }) }
}

test('callers use a verified relation and recheck dependencies even with a warm cache', async (t) => {
  const { cwd, set, close } = project()
  t.after(close)
  set(
    'spec.law.ts',
    prelude +
      `
function budget(x:bigint) { return clamp(clamp(x, 0n, 4n), 0n, 5n) }
law('limited', domain<bigint>(), x => expect(budget(x) <= 5n).toBe(true), {using: [clamp]})
`,
  )
  const options = { cwd, strict: true, emit: 'proof.lean', receipt: 'receipt.json' }
  const first = await run(options)
  assert.deepEqual(first.errors, [])
  assert.equal(first.counts.proved, 2, JSON.stringify(first.laws))
  assert.deepEqual(first.warnings, [])
  const lean = readFileSync(join(cwd, 'proof.lean'), 'utf8')
  assert.match(lean, /theorem .*result1 : Int/)
  const filtered = await run({ ...options, name: 'limited' })
  assert.equal(filtered.ok, false)
  const source = readFileSync(join(cwd, 'spec.law.ts'), 'utf8')
  set('spec.law.ts', source.replace("law('limited'", "law.only('limited'"))
  const focused = await run({ cwd, strict: true })
  assert.deepEqual(
    focused.laws.map((l) => l.status),
    ['skipped', 'failed'],
  )
  assert.match(focused.laws[1]!.findings[0]!.message, /required contract/)
  set('spec.law.ts', source)
  set('impl.ts', impl.replace('x < lo ? lo : x > hi ? hi : x', 'x'))
  const broken = await run({ ...options, crossCheck: false })
  assert.deepEqual(
    broken.laws.map((l) => l.status),
    ['failed', 'failed'],
  )
  assert.match(broken.laws[1]!.findings[0]!.message, /required contract/)
  assert.equal(JSON.parse(readFileSync(join(cwd, 'receipt.json'), 'utf8')).verdict, 'failed')
})

test('distinguish failed requires, insufficient guarantees, concrete failures, and vacuity', async (t) => {
  const { cwd, set, close } = project()
  t.after(close)
  set(
    'spec.law.ts',
    prelude +
      `
law('FALSE: precondition',domain<bigint>(),x=>expect(clamp(x, 1n, x) <= 10n || x > 10n).toBe(true),{using:[clamp]})
law('UNPROVED: weak bounds',domain<bigint>(),x=>expect(clamp(0n, 0n, 4n)).toBe(0n),{using:[clamp]})
law('FALSE: wrong post',domain<bigint>(),x=>expect(clamp(x, 0n, 4n)).toBe(0n),{using:[clamp]})
law('VACUOUS: no such input',domain<bigint>(),x=>{ if (clamp(x, 0n, 4n)>5n) expect(x).toBe(x) },{using:[clamp]})
law('conditional',domain<bigint>(),x=>{ if (x >= 0n) expect(clamp(1n, 0n, x) <= x).toBe(true) },{using:[clamp]})
reference('FALSE: signed', domain<bigint>(), abs, x => x)
reference('absolute',domain<bigint>(),abs,x=>x > -x ? x : -x)
`,
  )
  const report = await run({ cwd })
  assert.deepEqual(report.errors, [])
  const [bounds, bad, weak, wrong, vacuous, guarded, negative, positive] = report.laws
  assert.equal(bounds?.status, 'proved')
  assert.equal(bad?.findings[0]?.obligation, 'requires')
  assert.ok(bad?.findings[0]?.goal)
  assert.deepEqual(
    weak?.findings.map((f) => f.kind),
    ['unproved'],
  )
  assert.equal(wrong?.findings[0]?.kind, 'counterexample')
  assert.equal(vacuous?.findings[0]?.kind, 'vacuous')
  assert.equal(guarded?.status, 'proved')
  assert.equal(negative?.findings[0]?.kind, 'counterexample')
  assert.equal(positive?.status, 'proved')
  assert.deepEqual(report.warnings, [])
})

test('unsupported reference logic still executes every union alternative', async (t) => {
  const { cwd, set, close } = project()
  t.after(close)
  set(
    'spec.law.ts',
    `
import {reference,domain} from '@bytewaveco/pudding'
type Input = {a:true} | {b:true}
reference('FALSE: second alternative',domain<Input>(), x => /^a$/.test('a' in x ? 'a':'b'), () => true)
reference('CHECKED: both alternatives',domain<Input>(), x => /^a$/.test('a' in x ? 'a':'b'), x => 'a' in x)
`,
  )
  const report = await run({ cwd })
  assert.deepEqual(report.errors, [])
  assert.deepEqual(
    report.laws.map((l) => l.status),
    ['failed', 'checked'],
  )
})

test('false preconditions cannot justify their own guarantee, even without runtime checks', async (t) => {
  const { cwd, set, close } = project()
  t.after(close)
  set(
    'spec.law.ts',
    prelude +
      `
law('FALSE: impossible bounds', domain<bigint>(), x => {
  const y = clamp(x, 1n, 0n)
  expect(y < y).toBe(true)
}, { using: [clamp] })
law('FALSE: independent calls',domain<bigint>(), x => {
  expect(clamp(x, 0n, 5n)).toEqual(clamp(x+1n, 0n, 5n))
}, {using:[clamp]})
`,
  )
  const report = await run({ cwd, crossCheck: false })
  assert.deepEqual(report.errors, [])
  assert.deepEqual(
    report.laws.map((l) => l.status),
    ['proved', 'failed', 'failed'],
  )
  assert.equal(report.laws[1]?.findings[0]?.obligation, 'requires')
  assert.equal(report.laws[2]?.findings[0]?.kind, 'counterexample')
})

test('call preconditions cannot replace assertions or escape symbolic list scopes', async (t) => {
  const { cwd, set, close } = project()
  t.after(close)
  set(
    'spec.law.ts',
    prelude +
      `
law('FALSE: no assertion',domain<bigint>(),x=>{if(x>=0n) clamp(x,0n,x)},{using:[clamp]})
law('SAMPLED: list',domain<[bigint[],bigint]>(),([xs,x])=>{
  if(x>=0n) expect(xs.map(el=>{const d=el!==0n?1n/el:0n;return clamp(x,0n,x)+d}).length).toBe(xs.length)
},{using:[clamp]})
law('SAMPLED: loop',domain<[bigint[],bigint]>(),([xs,x])=>{
  let sum=0n
  for(const el of xs) sum+=clamp(el,0n,4n)
  expect(sum>=0n).toBe(true)
},{using:[clamp]})
law('FALSE: bad using',domain<bigint>(),x=>expect(x).toBe(x),{using:[Math.abs]})
`,
  )
  const report = await run({ cwd })
  assert.deepEqual(report.errors, [])
  const [, empty, list, loop, invalid] = report.laws
  assert.equal(empty?.findings[0]?.kind, 'invalid')
  assert.equal(list?.status, 'sampled')
  assert.equal(loop?.status, 'sampled')
  assert.equal(invalid?.findings[0]?.kind, 'invalid')
})

test('partial implementations are compared only inside their verified domain', async (t) => {
  const { cwd, set, close } = project()
  t.after(close)
  set(
    'spec.law.ts',
    prelude +
      `
function nonneg(x:bigint) { if(x<0n)throw new Error(); return x }
contract('partial',domain<[bigint]>(),nonneg,{requires:x=>x>=0n, ensures:(r,x)=>r===x})
law('FALSE: outside',domain<bigint>(),x=>expect(nonneg(x)).toBe(x),{using:[nonneg]})
reference('FALSE: outside oracle',domain<bigint>(),x=>x,nonneg,{using:[nonneg]})
law('inside',domain<bigint>(),x=>{if(x>=0n)expect(nonneg(x)).toBe(x)},{using:[nonneg]})
law('FALSE: literal',domain<string>(),x=>expect(x).toBe('a = true := by b'))
`,
  )
  const report = await run({ cwd })
  assert.deepEqual(report.errors, [])
  assert.equal(report.laws[1]?.status, 'proved')

  for (const entry of report.laws.slice(2, 4)) {
    assert.deepEqual(
      entry.findings.map((f) => [f.kind, f.obligation]),
      [['counterexample', 'requires']],
    )
  }

  assert.equal(report.laws[4]?.status, 'proved')
  assert.match(report.laws[5]?.findings[0]?.goal ?? '', /a = true := by b/)
  assert.deepEqual(report.warnings, [])
})
