import {
  copyFileSync,
  existsSync,
  mkdirSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const root = dirname(dirname(fileURLToPath(import.meta.url)))

function fail(message) {
  console.error(`pack-napi: ${message}`)
  process.exit(1)
}

function defaultLibPath() {
  const name =
    process.platform === 'darwin'
      ? 'libpudding_napi.dylib'
      : process.platform === 'win32'
        ? 'pudding_napi.dll'
        : 'libpudding_napi.so'
  return join(root, 'target', 'release', name)
}

function main() {
  let outDir
  let libPath
  let force = false

  const argv = process.argv.slice(2)

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]

    if (arg === '--lib') {
      if (i + 1 >= argv.length) fail('--lib requires a path')
      libPath = argv[++i]
    } else if (arg === '--force') force = true
    else if (arg.startsWith('--')) fail(`unknown option ${arg}`)
    else if (!outDir) outDir = arg
    else fail(`unexpected argument ${arg}`)
  }

  if (!outDir) fail('usage: node scripts/pack-napi.mjs <output dir> [--lib <path>] [--force]')

  const srcLib = resolve(libPath ?? defaultLibPath())

  if (!existsSync(srcLib))
    fail(`native library not found at ${srcLib}; run cargo build --release -p pudding-napi first`)

  const out = resolve(outDir)

  if (existsSync(out)) {
    if (!force) fail(`${out} already exists (pass --force to replace)`)
    rmSync(out, { recursive: true, force: true })
  }

  mkdirSync(out, { recursive: true })

  const outAddon = join(out, 'pudding_napi.node')
  copyFileSync(srcLib, outAddon)

  const license = join(root, 'LICENSE')
  if (existsSync(license)) copyFileSync(license, join(out, 'LICENSE'))

  const mod = { exports: {} }
  process.dlopen(mod, outAddon)

  if (
    typeof mod.exports.callRpcSync !== 'function' ||
    typeof mod.exports.callRpcAsync !== 'function'
  ) {
    fail('packed addon does not export callRpcSync and callRpcAsync')
  }

  const ping = JSON.parse(
    mod.exports.callRpcSync(JSON.stringify({ method: 'script_problem', script: 'grind' })),
  )

  if (ping.kind !== 'script_problem' || ping.problem !== null) {
    fail(`addon smoke test failed: ${JSON.stringify(ping)}`)
  }

  const pudding = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'))
  const pkgName = `${pudding.name}-core-${process.platform}-${process.arch}`
  writeFileSync(
    join(out, 'package.json'),
    JSON.stringify(
      {
        name: pkgName,
        version: pudding.version,
        description: `Native Rust pudding-core Node-API addon for ${process.platform} ${process.arch}`,
        license: pudding.license,
        repository: pudding.repository,
        os: [process.platform],
        cpu: [process.arch],
        ...(process.platform === 'linux' ? { libc: ['glibc'] } : {}),
        ...(pudding.publishConfig ? { publishConfig: pudding.publishConfig } : {}),
        main: 'pudding_napi.node',
        preferUnplugged: true,
        files: ['pudding_napi.node', 'LICENSE'],
      },
      null,
      2,
    ) + '\n',
  )

  const mb = (statSync(outAddon).size / 1e6).toFixed(2)
  console.log(`packed ${pkgName}@${pudding.version} (${mb} MB) into ${out}`)
}

main()
