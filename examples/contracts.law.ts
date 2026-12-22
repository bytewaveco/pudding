import { contract, domain, expect, law, reference } from '@bytewaveco/pudding'

import { abs, clamp } from './money.ts'

reference('absolute value agrees with the larger of both signs', domain<bigint>(), abs, (x) =>
  x > -x ? x : -x,
)

contract('ordered clamp bounds', domain<[bigint, bigint, bigint]>(), clamp, {
  requires: (_, lo, hi) => lo <= hi,
  ensures: (result, _, lo, hi) => lo <= result && result <= hi,
})

law(
  'two clamped shares stay within the budget',
  domain<[bigint, bigint]>(),
  ([a, b]) => {
    expect(clamp(a, 0n, 40n) + clamp(b, 0n, 60n) <= 100n).toBe(true)
  },
  { using: [clamp] },
)
