import { readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { minifySync } from 'rolldown/utils'

const dir = new URL('../dist/', import.meta.url)

for (const name of readdirSync(dir)) {
  if (!name.endsWith('.js')) continue
  const file = new URL(name, dir)
  const result = minifySync(name, readFileSync(file, 'utf8'), {
    module: true,
    compress: false,
    mangle: false,
  })

  if (result.errors?.length) throw new AggregateError(result.errors, name)
  writeFileSync(file, result.code)
}
