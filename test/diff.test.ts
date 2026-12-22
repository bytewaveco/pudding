import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { after, describe, test } from 'node:test'

import { computeDiff, diff, formatDiff, type DiffReport } from '../dist/diff.js'

const tempDirs: string[] = []
after(() => {
  for (const dir of tempDirs) rmSync(dir, { recursive: true, force: true })
})

function git(cwd: string, args: string[]): string {
  return execFileSync('git', args, {
    cwd,
    encoding: 'utf8',
    env: {
      ...process.env,
      GIT_AUTHOR_NAME: 'Pudding Test',
      GIT_AUTHOR_EMAIL: 'test@pudding.local',
      GIT_COMMITTER_NAME: 'Pudding Test',
      GIT_COMMITTER_EMAIL: 'test@pudding.local',
    },
  }).trim()
}

function writeFiles(root: string, files: Record<string, string>): void {
  for (const [rel, content] of Object.entries(files)) {
    const full = join(root, rel)
    mkdirSync(dirname(full), { recursive: true })
    writeFileSync(full, content)
  }
}

function makeRepo(files: Record<string, string>): string {
  const dir = mkdtempSync(join(tmpdir(), 'pudding-diff-test-'))
  tempDirs.push(dir)
  git(dir, ['init', '-b', 'main'])
  writeFiles(dir, files)
  git(dir, ['add', '-A'])
  git(dir, ['commit', '-m', 'initial'])
  return dir
}

async function captureDiff(cwd: string, base: string, json: boolean): Promise<string> {
  const chunks: string[] = []
  const original = process.stdout.write.bind(process.stdout)
  process.stdout.write = ((chunk: string | Uint8Array) => {
    chunks.push(typeof chunk === 'string' ? chunk : Buffer.from(chunk).toString('utf8'))
    return true
  }) as typeof process.stdout.write

  try {
    await diff(cwd, base, json)
  } finally {
    process.stdout.write = original
  }

  return chunks.join('')
}

describe('specification-aware diff', () => {
  test('never executes base code, base config, or imported modules', async () => {
    const sentinel = join(tmpdir(), `pudding-diff-sentinel-${process.pid}-${Date.now()}`)
    const repo = makeRepo({
      'pudding.config.ts': [
        `import { writeFileSync } from 'node:fs'`,
        `writeFileSync(${JSON.stringify(sentinel)}, 'config-executed')`,
        `export default { include: ['src/**/*.law.ts'] }`,
      ].join('\n'),
      'src/boom.ts': [
        `import { writeFileSync } from 'node:fs'`,
        `writeFileSync(${JSON.stringify(sentinel)}, 'dep-executed')`,
        `throw new Error('base dep must not run')`,
      ].join('\n'),
      'src/a.law.ts': [
        `import { writeFileSync } from 'node:fs'`,
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `import { x } from './boom.ts'`,
        `writeFileSync(${JSON.stringify(sentinel)}, 'law-executed')`,
        `law('id', domain<bigint>(), (n) => { expect(n).toBe(n) })`,
      ].join('\n'),
    })

    writeFiles(repo, {
      'src/a.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `import { x } from './boom.ts'`,
        `law('id', domain<bigint>(), (n) => { expect(n).toBe(n) })`,
        `law('added', domain<boolean>(), (b) => { expect(b || !b).toBe(true) })`,
      ].join('\n'),
    })

    const report = await computeDiff(repo, 'HEAD')
    assert.equal(existsSync(sentinel), false)
    assert.equal(report.summary.added, 1)
    assert.equal(report.summary.removed, 0)
    assert.equal(report.summary.modified, 0)
  })

  test('ignores formatting, comments, quote style, numeric separators, parens, and return braces', async () => {
    const repo = makeRepo({
      'money.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `law('bounds', domain<[bigint, bigint]>(), ([a, b]) => {`,
        `  if (a <= 1000n) return`,
        `  if (b > 0n) expect(a + b > 0n).toBe(true)`,
        `})`,
      ].join('\n'),
    })

    writeFiles(repo, {
      'money.law.ts': [
        `import { domain, expect, law } from "@bytewaveco/pudding";`,
        `// formatting and comments only`,
        `law(`,
        `  "bounds",`,
        `  domain<[bigint, bigint]>(),`,
        `  ([a, b]) => {`,
        `    /* block comment */`,
        `    if ((a <= 1_000n)) { return; }`,
        `    if ((b > 0n)) expect((a + b) > 0n).toBe(true);`,
        `  },`,
        `);`,
      ].join('\n'),
    })

    const report = await computeDiff(repo, 'HEAD')
    assert.equal(report.files.length, 0)
    assert.equal(report.summary.added, 0)
    assert.equal(report.summary.removed, 0)
    assert.equal(report.summary.modified, 0)
    const human = formatDiff(report, { color: false })
    assert.match(human, /No specification changes against HEAD/)
  })

  test('detects law adds, removes, domains, local types, guards, assertions, body, proofs, and skips', async () => {
    const repo = makeRepo({
      'rules.law.ts': [
        `import { describe, domain, expect, law, type Integer } from '@bytewaveco/pudding'`,
        `type Items = Integer<1, 100>`,
        `type Flag = 'a' | 'b'`,
        `const helper = (x: bigint) => x + 1n`,
        `law('removed law', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `law('domain narrowed', domain<Integer<1, 100>>(), (n) => { expect(n > 0).toBe(true) })`,
        `law('local type domain', domain<Items>(), (n) => { expect(n > 0).toBe(true) })`,
        `law('union domain', domain<Flag>(), (f) => { expect(typeof f).toBe('string') })`,
        `law('guard edited', domain<[bigint, bigint]>(), ([a, b]) => {`,
        `  if (a > 0n) expect(a + b > b).toBe(true)`,
        `})`,
        `law('guard scope moved', domain<bigint>(), (a) => {`,
        `  if (a > 0n) {`,
        `    expect(a > 0n).toBe(true)`,
        `    expect(a >= 0n).toBe(true)`,
        `  }`,
        `})`,
        `law('proof edited', domain<bigint>(), (a) => {`,
        `  expect(a === a).toBe(true)`,
        `}, { proof: 'grind' })`,
        `law('helper user', domain<bigint>(), (a) => {`,
        `  expect(helper(a) > a).toBe(true)`,
        `})`,
        `law('assertion edited', domain<bigint>(), (a) => {`,
        `  expect(a + 0n).toEqual(a)`,
        `})`,
        `describe('grouped', () => {`,
        `  law('skip toggle', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `  law('todo toggle', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `})`,
      ].join('\n'),
    })

    writeFiles(repo, {
      'rules.law.ts': [
        `import { describe, domain, expect, law, type Integer } from '@bytewaveco/pudding'`,
        `type Items = Integer<1, 20>`,
        `type Flag = 'a' | 'b' | 'c'`,
        `const helper = (x: bigint) => x + 2n`,
        `law('added law', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `law('domain narrowed', domain<Integer<1, 50>>(), (n) => { expect(n > 0).toBe(true) })`,
        `law('local type domain', domain<Items>(), (n) => { expect(n > 0).toBe(true) })`,
        `law('union domain', domain<Flag>(), (f) => { expect(typeof f).toBe('string') })`,
        `law('guard edited', domain<[bigint, bigint]>(), ([a, b]) => {`,
        `  if (a >= 1n) expect(a + b > b).toBe(true)`,
        `})`,
        `law('guard scope moved', domain<bigint>(), (a) => {`,
        `  if (a > 0n) {`,
        `    expect(a > 0n).toBe(true)`,
        `  }`,
        `  expect(a >= 0n).toBe(true)`,
        `})`,
        `law('proof edited', domain<bigint>(), (a) => {`,
        `  expect(a === a).toBe(true)`,
        `}, { proof: 'intro h; simp_all' })`,
        `law('helper user', domain<bigint>(), (a) => {`,
        `  expect(helper(a) > a).toBe(true)`,
        `})`,
        `law('assertion edited', domain<bigint>(), (a) => {`,
        `  expect(a + 1n).toEqual(a + 1n)`,
        `})`,
        `describe.skip('grouped', () => {`,
        `  law('skip toggle', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `  law.todo('todo toggle')`,
        `})`,
      ].join('\n'),
    })

    const report = await computeDiff(repo, 'HEAD')
    assert.equal(report.files.length, 1)
    const file = report.files[0]!
    const byName = new Map(file.specs.map((s) => [s.name, s]))

    assert.equal(byName.get('removed law')?.status, 'removed')
    assert.equal(byName.get('added law')?.status, 'added')

    const narrowed = byName.get('domain narrowed')
    assert.deepEqual(
      narrowed?.changes.map((c) => c.kind),
      ['domain'],
    )
    assert.match(
      narrowed?.changes[0]?.summary ?? '',
      /integer bounds narrowed \(1\.\.100 -> 1\.\.50\)/,
    )

    const localDomain = byName.get('local type domain')
    assert.deepEqual(
      localDomain?.changes.map((c) => c.kind),
      ['domain'],
    )
    assert.match(localDomain?.changes[0]?.summary ?? '', /local type changed: Items/)

    const unionDomain = byName.get('union domain')
    assert.deepEqual(
      unionDomain?.changes.map((c) => c.kind),
      ['domain'],
    )
    assert.match(unionDomain?.changes[0]?.summary ?? '', /added "c"/)

    const guardEdited = byName.get('guard edited')
    assert.deepEqual(
      guardEdited?.changes.map((c) => c.kind),
      ['guards'],
    )
    assert.doesNotMatch(guardEdited?.changes[0]?.summary ?? '', /weaken|strengthen/i)

    const guardMoved = byName.get('guard scope moved')
    assert.deepEqual(
      guardMoved?.changes.map((c) => c.kind),
      ['guards'],
    )

    const proofEdited = byName.get('proof edited')
    assert.deepEqual(
      proofEdited?.changes.map((c) => c.kind),
      ['proof'],
    )
    assert.equal(proofEdited?.changes[0]?.before, 'grind')
    assert.equal(proofEdited?.changes[0]?.after, 'intro h; simp_all')

    const helperUser = byName.get('helper user')
    assert.deepEqual(
      helperUser?.changes.map((c) => c.kind),
      ['body'],
    )
    assert.match(helperUser?.changes[0]?.summary ?? '', /local helper changed: helper/)

    const assertionEdited = byName.get('assertion edited')
    assert.deepEqual(
      assertionEdited?.changes.map((c) => c.kind),
      ['assertions'],
    )

    const skipToggle = byName.get('grouped > skip toggle')
    assert.deepEqual(
      skipToggle?.changes.map((c) => c.kind),
      ['skip'],
    )
    assert.match(skipToggle?.changes[0]?.summary ?? '', /describe\.skip/)

    const todoToggle = byName.get('grouped > todo toggle')
    assert.deepEqual(
      todoToggle?.changes.map((c) => c.kind),
      ['skip'],
    )
    assert.equal(todoToggle?.headMode, 'todo')
  })

  test('detects sibling skip side-effect when .only is introduced', async () => {
    const repo = makeRepo({
      'focus.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `law('first', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `law('second', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
      ].join('\n'),
    })

    writeFiles(repo, {
      'focus.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `law.only('first', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `law('second', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
      ].join('\n'),
    })

    const report = await computeDiff(repo, 'HEAD')
    const file = report.files[0]!
    const byName = new Map(file.specs.map((s) => [s.name, s]))
    assert.equal(byName.get('first')?.changes[0]?.kind, 'skip')
    assert.match(byName.get('first')?.changes[0]?.summary ?? '', /only/)
    assert.equal(byName.get('second')?.headMode, 'skip')
    assert.match(byName.get('second')?.changes[0]?.summary ?? '', /sibling \.only/)
    assert.ok(file.caveats.some((c) => c.includes('skipping 1 sibling spec')))
  })

  test('supports planned reference() and contract() specs without false semantic weakening claims', async () => {
    const repo = makeRepo({
      'spec.law.ts': [
        `import { contract, domain, reference, type Integer } from '@bytewaveco/pudding'`,
        `import { clamp, fastClamp, slowClamp, type Input } from './impl.ts'`,
        `reference('fast matches slow', domain<Input>(), fastClamp, slowClamp)`,
        `reference('removed ref', domain<Integer<0, 10>>(), fastClamp, slowClamp)`,
        `contract('clamp bounds', domain<[bigint, bigint, bigint]>(), clamp, {`,
        `  requires: ([_x, lo, hi]) => lo <= hi,`,
        `  ensures: ([_x, lo, hi], out) => out >= lo && out <= hi,`,
        `})`,
      ].join('\n'),
      'impl.ts': `export type Input = [bigint, bigint, bigint]\nexport const clamp = (x: bigint) => x\nexport const fastClamp = clamp\nexport const slowClamp = clamp\n`,
    })

    writeFiles(repo, {
      'spec.law.ts': [
        `import { contract, domain, reference, type Integer } from '@bytewaveco/pudding'`,
        `import { clamp, fastClamp, slowClamp, v2Clamp, type Input, type StrictInput } from './impl.ts'`,
        `reference.skip('fast matches slow', domain<StrictInput>(), v2Clamp, slowClamp, { proof: 'grind' })`,
        `reference('added ref', domain<Integer<0, 5>>(), fastClamp, slowClamp)`,
        `contract('clamp bounds', domain<[bigint, bigint, bigint]>(), clamp, {`,
        `  requires: ([_x, lo, hi]) => lo < hi,`,
        `  ensures: ([_x, lo, hi], out) => out >= lo,`,
        `}, { proof: 'intro h; grind' })`,
      ].join('\n'),
    })

    const report = await computeDiff(repo, 'HEAD')
    const file = report.files[0]!
    const byName = new Map(file.specs.map((s) => [s.name, s]))

    const refChanged = byName.get('fast matches slow')
    assert.equal(refChanged?.kind, 'reference')
    assert.deepEqual(
      refChanged?.changes.map((c) => c.kind),
      ['skip', 'domain', 'actual', 'proof'],
    )
    assert.doesNotMatch(JSON.stringify(refChanged), /weaken|strengthen/i)

    assert.equal(byName.get('removed ref')?.status, 'removed')
    assert.equal(byName.get('removed ref')?.kind, 'reference')
    assert.equal(byName.get('added ref')?.status, 'added')
    assert.equal(byName.get('added ref')?.kind, 'reference')

    const contractChanged = byName.get('clamp bounds')
    assert.equal(contractChanged?.kind, 'contract')
    assert.deepEqual(
      contractChanged?.changes.map((c) => c.kind),
      ['guards', 'ensures', 'proof'],
    )
    assert.doesNotMatch(JSON.stringify(contractChanged), /weaken|strengthen/i)
  })

  test('supports aliased/namespace pudding imports, contract shorthand helpers, whole-file add/delete, and syntax/config caveats', async () => {
    const repo = makeRepo({
      'pudding.config.ts': `export default { include: ['src/**/*.law.ts'] }\n`,
      'package.json': `{"name":"fixture","version":"1.0.0"}\n`,
      'src/deleted.law.ts': [
        `import * as P from '@bytewaveco/pudding'`,
        `P.law('gone', P.domain<boolean>(), (b) => { P.expect(b).toBe(b) })`,
      ].join('\n'),
      'src/alias.law.ts': [
        `import { contract as ct, describe as grp, domain as dom, expect as chk, law as prop } from '@bytewaveco/pudding'`,
        `import { fn } from './dep.ts'`,
        `const requires = (x: bigint) => x > 0n`,
        `const ensures = (_x: bigint, r: bigint) => r > 0n`,
        `grp('aliased', () => {`,
        `  prop('early return', dom<bigint>(), (x) => {`,
        `    if (x <= 0n) return`,
        `    chk(fn(x) >= 0n).toBe(true)`,
        `  })`,
        `  ct('shorthand contract', dom<bigint>(), fn, { requires, ensures, proof: 'grind' })`,
        `})`,
      ].join('\n'),
      'src/dep.ts': `export const fn = (x: bigint) => x\n`,
      'src/broken.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `law('still ok', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
      ].join('\n'),
    })

    rmSync(join(repo, 'src/deleted.law.ts'))
    rmSync(join(repo, 'src/dep.ts'))
    writeFiles(repo, {
      'pudding.config.ts': `export default { include: ['src/**/*.law.ts'], strict: true }\n`,
      'package.json': `{"name":"fixture","version":"1.0.1"}\n`,
      'src/added.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `law('brand new', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
      ].join('\n'),
      'src/alias.law.ts': [
        `import { contract as ct, describe as grp, domain as dom, expect as chk, law as prop } from '@bytewaveco/pudding'`,
        `import { fn } from './dep.ts'`,
        `const requires = (x: bigint) => x >= 0n`,
        `const ensures = (_x: bigint, r: bigint) => r >= 0n`,
        `grp('aliased', () => {`,
        `  prop('early return', dom<bigint>(), (x) => {`,
        `    chk(fn(x) >= 0n).toBe(true)`,
        `  })`,
        `  ct('shorthand contract', dom<bigint>(), fn, { requires, ensures })`,
        `})`,
      ].join('\n'),
      'src/broken.law.ts': `import { law } from '@bytewaveco/pudding'\nlaw('unclosed', (\n`,
    })

    const report = await computeDiff(repo, 'HEAD')
    const byFile = new Map(report.files.map((f) => [f.file, f]))

    assert.equal(byFile.get('src/deleted.law.ts')?.status, 'removed')
    assert.equal(byFile.get('src/deleted.law.ts')?.specs[0]?.status, 'removed')
    assert.equal(byFile.get('src/added.law.ts')?.status, 'added')
    assert.equal(byFile.get('src/added.law.ts')?.specs[0]?.status, 'added')

    const aliased = byFile.get('src/alias.law.ts')
    assert.ok(aliased)
    const specByName = new Map(aliased.specs.map((s) => [s.name, s]))
    assert.deepEqual(
      specByName.get('aliased > early return')?.changes.map((c) => c.kind),
      ['guards'],
    )
    assert.deepEqual(
      specByName.get('aliased > shorthand contract')?.changes.map((c) => c.kind),
      ['guards', 'ensures', 'proof'],
    )
    assert.equal(aliased.changedDependencies[0]?.path, 'src/dep.ts')
    assert.equal(aliased.changedDependencies[0]?.gitStatus, 'deleted')

    const broken = byFile.get('src/broken.law.ts')
    assert.ok(broken?.caveats.some((c) => c.includes('syntax error')))

    assert.ok(report.caveats.some((c) => c.includes('configuration file changed')))
    assert.ok(report.caveats.some((c) => c.includes('package manifest changed')))
  })

  test('reports direct, type-only, transitive, alias, and config changed dependency caveats', async () => {
    const repo = makeRepo({
      'tsconfig.json': JSON.stringify({
        compilerOptions: {
          baseUrl: '.',
          paths: { '@core/*': ['src/core/*'] },
        },
      }),
      'src/core/leaf.ts': `export const add = (a: bigint, b: bigint) => a + b\n`,
      'src/mid.ts': `import { add } from '@core/leaf.ts'\nexport const inc = (a: bigint) => add(a, 1n)\n`,
      'src/types.ts': `export type Pair = [bigint, bigint]\n`,
      'src/a.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `import { inc } from './mid.ts'`,
        `import { type Pair } from './types.ts'`,
        `law('uses inc', domain<Pair>(), ([a]) => { expect(inc(a) > a).toBe(true) })`,
        `law('pure', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
      ].join('\n'),
    })

    writeFiles(repo, {
      'src/core/leaf.ts': `export const add = (a: bigint, b: bigint) => a + b + 0n\n`,
      'src/types.ts': `export type Pair = [bigint, bigint]\nexport type Extra = boolean\n`,
    })

    const report = await computeDiff(repo, 'HEAD')
    assert.equal(report.summary.added, 0)
    assert.equal(report.summary.removed, 0)
    assert.equal(report.summary.modified, 0)
    assert.equal(report.summary.filesWithChangedDependencies, 1)

    const file = report.files[0]!
    assert.equal(file.status, 'unchanged')
    const depsByPath = new Map(file.changedDependencies.map((d) => [d.path, d]))

    const typesDep = depsByPath.get('src/types.ts')
    assert.ok(typesDep)
    assert.equal(typesDep.direct, true)
    assert.deepEqual(typesDep.importedTypes, ['Pair'])
    assert.deepEqual(typesDep.affectedSpecs, ['uses inc'])

    const leafDep = depsByPath.get('src/core/leaf.ts')
    assert.ok(leafDep)
    assert.equal(leafDep.direct, false)
    assert.deepEqual(leafDep.via, ['src/mid.ts'])

    assert.ok(
      report.caveats.some(
        (c) =>
          c.includes('depend on changed source files') ||
          c.includes('depends on changed source files'),
      ),
    )
  })

  test('tracks file renames, subdirectory cwd, and dynamic/syntax caveats', async () => {
    const repo = makeRepo({
      'pkg/old.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `law('stays', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
      ].join('\n'),
    })

    git(repo, ['mv', 'pkg/old.law.ts', 'pkg/renamed.law.ts'])
    writeFiles(repo, {
      'pkg/dynamic.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `const n = 'dyn'`,
        `law(n, domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `for (const x of ['a']) { law(x, domain<boolean>(), (b) => { expect(b).toBe(b) }) }`,
      ].join('\n'),
    })

    const report = await computeDiff(join(repo, 'pkg'), 'HEAD')
    const renamed = report.files.find((f) => f.file === 'renamed.law.ts')
    assert.ok(renamed)
    assert.equal(renamed.renamedFrom, 'old.law.ts')
    assert.equal(renamed.specs.length, 0)

    const dyn = report.files.find((f) => f.file === 'dynamic.law.ts')
    assert.ok(dyn)
    assert.ok(dyn.caveats.some((c) => c.includes('non-literal name')))
    assert.ok(dyn.caveats.some((c) => c.includes('dynamic or conditional')))
  })

  test('diff() prints valid JSON and human output and throws on invalid git state', async () => {
    const repo = makeRepo({
      'a.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `law('one', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
      ].join('\n'),
    })

    writeFiles(repo, {
      'a.law.ts': [
        `import { domain, expect, law } from '@bytewaveco/pudding'`,
        `law('one', domain<boolean>(), (b) => { expect(b).toBe(b) })`,
        `law('two', domain<bigint>(), (x) => { expect(x).toBe(x) })`,
      ].join('\n'),
    })

    const jsonOut = await captureDiff(repo, 'HEAD', true)
    const parsed = JSON.parse(jsonOut) as DiffReport
    assert.equal(parsed.schemaVersion, 1)
    assert.equal(parsed.summary.added, 1)

    const humanOut = await captureDiff(repo, 'HEAD', false)
    assert.match(humanOut, /Specification diff against HEAD/)
    assert.match(humanOut, /\+ \[law\] two/)

    await assert.rejects(() => diff(repo, 'nonexistent-ref-xyz', false), /unknown git revision/)
    await assert.rejects(() => diff(repo, '', false), /missing base git revision/)
    await assert.rejects(() => diff(repo, '--exec=evil', false), /invalid git revision/)

    const nonGit = mkdtempSync(join(tmpdir(), 'pudding-non-git-'))
    tempDirs.push(nonGit)
    await assert.rejects(() => diff(nonGit, 'HEAD', false), /not a git repository/)
  })

  test('handles a 30-file multi-spec repository benchmark fixture', async () => {
    const files: Record<string, string> = {}

    for (let i = 0; i < 30; i++) {
      files[`src/mod${i}.ts`] = `export const fn${i} = (x: bigint) => x + ${i}n\n`
      files[`src/mod${i}.law.ts`] = [
        `import { contract, domain, expect, law, reference } from '@bytewaveco/pudding'`,
        `import { fn${i} } from './mod${i}.ts'`,
        `law('law-${i}', domain<bigint>(), (x) => { if (x >= 0n) expect(fn${i}(x) >= 0n).toBe(true) })`,
        `reference('ref-${i}', domain<bigint>(), fn${i}, (x: bigint) => x + ${i}n)`,
        `contract('contract-${i}', domain<bigint>(), fn${i}, { requires: (x) => x >= 0n, ensures: (_x, r) => r >= 0n })`,
      ].join('\n')
    }

    const repo = makeRepo(files)
    writeFiles(repo, {
      'src/mod0.law.ts': [
        `import { contract, domain, expect, law, reference } from '@bytewaveco/pudding'`,
        `import { fn0 } from './mod0.ts'`,
        `law('law-0', domain<bigint>(), (x) => { if (x > 0n) expect(fn0(x) >= 0n).toBe(true) })`,
        `reference('ref-0', domain<bigint>(), fn0, (x: bigint) => x + 0n, { proof: 'grind' })`,
        `contract('contract-0', domain<bigint>(), fn0, { requires: (x) => x >= 0n, ensures: (_x, r) => r >= 0n })`,
      ].join('\n'),
      'src/mod15.ts': `export const fn15 = (x: bigint) => x + 16n\n`,
    })

    const report = await computeDiff(repo, 'HEAD')
    assert.equal(report.summary.totalBaseSpecs, 90)
    assert.equal(report.summary.totalHeadSpecs, 90)
    assert.equal(report.summary.modified, 2)
    assert.equal(report.summary.filesWithChangedDependencies, 1)
    assert.ok(report.durationMs >= 0)
  })
})

test('specs track destructured values, classes and the source and export of used imports', async () => {
  const src = `import {law,expect,domain} from '@bytewaveco/pudding'
import {one as choice, one as unused} from './a.ts'
import type {Input} from './a.ts'
const {nested:[expected]}={nested:[1n]}
class Table { static value = 1n }
law('pattern',domain<bigint>(),x=>expect(x).toBe(expected))
law('class',domain<bigint>(),x=>expect(x).toBe(Table.value))
law('function',domain<bigint>(),x=>expect(x).toBe(choice()))
law('type',domain<Input>(),x=>expect(x).toBe(x))`
  const dep = 'export type Input = bigint; export const one=()=>1n, two=()=>2n'
  const repo = makeRepo({ 'a.ts': dep, 'b.ts': dep, 'a.law.ts': src })
  writeFiles(repo, {
    'a.law.ts': src
      .replace('[1n]', '[2n]')
      .replace('value = 1n', 'value = 2n')
      .replace('one as choice', 'two as choice')
      .replace("Input} from './a.ts'", "Input} from './b.ts'"),
  })
  const report = await computeDiff(repo, 'HEAD')
  assert.deepEqual(report.files[0]?.specs.map((s) => s.name).sort(), [
    'class',
    'function',
    'pattern',
    'type',
  ])
  assert.match(formatDiff(report, { color: false }), /two/)
  writeFiles(repo, { 'a.law.ts': src.replace('one as unused', 'two as unused') })
  assert.equal((await computeDiff(repo, 'HEAD')).summary.modified, 0)
})

test('warns about nested registrations and dependencies renamed away from a live import', async () => {
  const repo = makeRepo({
    'dep.ts': 'export const x = 1n',
    'dynamic.law.ts': `import {law,expect,domain} from '@bytewaveco/pudding'
import {x} from './dep.ts'
function register(){law('hidden',domain<bigint>(),y=>expect(y).toBe(x))}
register()
law('visible',domain<bigint>(),y=>expect(y).toBe(x))`,
  })
  git(repo, ['mv', 'dep.ts', 'moved.ts'])
  const file = (await computeDiff(repo, 'HEAD')).files[0]!
  assert.ok(file.caveats.some((c) => c.includes('dynamic or conditional')))
  assert.equal(file.changedDependencies[0]?.gitStatus, 'renamed')
  assert.deepEqual(file.changedDependencies[0]?.affectedSpecs, ['visible'])
})
