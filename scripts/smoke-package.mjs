import { execFileSync, spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

import { locateLean } from '../dist/runner.js'

const root = dirname(dirname(fileURLToPath(import.meta.url)))
const { devDependencies } = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'))
const older = {
  devDependencies: { typescript: '6.0.3' },
  overrides: { '@bytewaveco/pudding': { typescript: '$typescript' } },
}
const projects = [
  {
    name: 'typescript',
    install: [`typescript@${devDependencies.typescript}`],
    compiler: /^TypeScript 7\./,
  },
  { name: 'tsrs', manifest: older, install: [`tsrs@${devDependencies.tsrs}`], compiler: /^tsrs / },
  { name: 'none', manifest: older, install: [], error: /no TypeScript 7 compiler was found/ },
]
const work = mkdtempSync(join(tmpdir(), 'pudding-smoke-'))
const problems = []

try {
  const tarball = execFileSync('npm', ['pack', '--silent', '--pack-destination', work], {
    cwd: root,
    encoding: 'utf8',
  })
    .trim()
    .split('\n')
    .at(-1)
  const lean = locateLean({}, root)

  for (const { name, manifest, install, compiler, error } of projects) {
    const project = join(work, name)
    mkdirSync(join(project, 'src'), { recursive: true })
    writeFileSync(
      join(project, 'package.json'),
      JSON.stringify({ name: 'smoke', private: true, type: 'module', ...manifest }),
    )
    execFileSync(
      'npm',
      ['install', '--silent', '--no-audit', '--no-fund', join(work, tarball), ...install],
      { cwd: project, stdio: 'inherit' },
    )
    writeFileSync(
      join(project, 'src', 'cart.ts'),
      `export interface Item { price: bigint; quantity: bigint }
export function subtotal(items: readonly Item[]): bigint {
  let sum = 0n
  for (const item of items) sum += item.price * item.quantity
  return sum
}
`,
    )
    writeFileSync(
      join(project, 'src', 'cart.law.ts'),
      `import { domain, expect, law } from "@bytewaveco/pudding"
import { Item, subtotal } from "./cart"

law("the order of two items does not matter", domain<[Item, Item]>(), ([a, b]) => {
  expect(subtotal([a, b])).toEqual(subtotal([b, a]))
})

law("FALSE: quantity is ignored", domain<Item>(), item => {
  expect(subtotal([item])).toEqual(item.price)
})
`,
    )
    const { PUDDING_COMPILER: _, ...env } = process.env
    const result = spawnSync('npx', ['pudding', '--reporter', 'json'], {
      cwd: project,
      encoding: 'utf8',
      env: { ...env, PUDDING_LEAN: lean },
    })

    if (!result.stdout.trim().startsWith('{'))
      throw new Error(
        `pudding printed no report in the ${name} project (exit ${result.status}):\n${result.stdout}\n${result.stderr}`,
      )

    const report = JSON.parse(result.stdout)
    const fail = (message) => problems.push(`${name} project: ${message}`)

    if (error) {
      if (report.errors.length !== 1 || !error.test(report.errors[0]))
        fail(`errors were ${JSON.stringify(report.errors)}`)

      if (report.laws.length) fail('laws were checked without a compiler')
      continue
    }

    const statuses = Object.fromEntries(report.laws.map((entry) => [entry.name, entry.status]))
    const expected = {
      'the order of two items does not matter': 'proved',
      'FALSE: quantity is ignored': 'failed',
    }

    if (JSON.stringify(statuses) !== JSON.stringify(expected))
      fail(`statuses were ${JSON.stringify(statuses)}`)

    if (report.errors.length || report.warnings.length)
      fail(`errors ${JSON.stringify(report.errors)}, warnings ${JSON.stringify(report.warnings)}`)

    if (!compiler.test(report.compiler)) fail(`the compiler was ${JSON.stringify(report.compiler)}`)

    if (result.status !== 1)
      fail(`exit code was ${result.status}, expected 1 because one law is false`)

    if (name === 'typescript') {
      const skill = spawnSync('npx', ['pudding', 'skill'], { cwd: project, encoding: 'utf8' })

      if (skill.status !== 0 || !/^---\r?\nname: pudding\r?\n/.test(skill.stdout))
        fail(`npx pudding skill failed (exit ${skill.status}): ${skill.stderr}`)

      writeFileSync(
        join(project, 'src', 'types-check.ts'),
        `import { contract, domain, reference, type Config, type Integer } from "@bytewaveco/pudding"
import { assertModel, branch, checkImplementation, checkModel, model, step, type ModelReport, type ModelSpec } from "@bytewaveco/pudding/model"
import { createWatchSession, run, type WatchSession } from "@bytewaveco/pudding/runner"
import { pudding, type PuddingPluginOptions } from "@bytewaveco/pudding/vitest"
export const session: WatchSession = createWatchSession()
export const cfg: Config = { strict: true }
export const pluginOpts: PuddingPluginOptions = { strict: true, lawInclude: ["**/*.law.ts"] }
export const plugin = pudding(pluginOpts)
export type Small = Integer<0, 10>
export const runFn: typeof run = run
export const modelSpec: ModelSpec<{ n: number }> = {
  init: () => ({ n: 0 }),
  actions: { inc: (s) => (s.n < 2 ? branch([step("up", { n: s.n + 1 })]) : undefined) },
  invariants: { nonNeg: (s) => s.n >= 0 },
  fair: undefined,
  strongFair: undefined,
}
export const modelReport: ModelReport<{ n: number }> = checkModel(modelSpec)
export const assertModelFn: typeof assertModel = assertModel
export const modelFn: typeof model = model
function double(x: bigint) { return x * 2n }
contract("double",domain<[bigint]>(),double,{ requires: () => true, ensures: (r,x) => r === x+x })
reference("addition",domain<bigint>(),double,x => x+x,{ using: [double] })
export const replay = checkImplementation(modelSpec, {
  create: (s) => ({ ...s }),
  execute: (impl) => { impl.n++ },
  observe: (impl) => ({ ...impl }),
})
`,
      )
      const check = spawnSync(
        'npx',
        [
          'tsc',
          '--noEmit',
          '--strict',
          '--exactOptionalPropertyTypes',
          '--noUncheckedIndexedAccess',
          '--module',
          'nodenext',
          '--moduleResolution',
          'nodenext',
          '--target',
          'esnext',
          'src/types-check.ts',
        ],
        { cwd: project, encoding: 'utf8' },
      )

      if (check.status !== 0)
        fail(`published .d.ts failed strict tsc check:\n${check.stdout}\n${check.stderr}`)
    }
  }

  if (problems.length) {
    console.error('package smoke test failed:\n  ' + problems.join('\n  '))
    process.exitCode = 1
  } else
    console.log(
      `package smoke test passed: ${tarball} installs and proves laws in fresh projects with ${projects
        .filter((project) => project.compiler)
        .map((project) => project.name)
        .join(' and ')}`,
    )
} finally {
  rmSync(work, { recursive: true, force: true })
}
