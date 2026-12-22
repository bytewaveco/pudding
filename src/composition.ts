import * as ir from './ir.ts'

import type { Binder, Expr, Obligation } from './ir.ts'
import type { Law, LawInstance } from './translate.ts'

export interface Contract {
  law: Law
  arity: number
  requires: Expr
  ensures: Expr
  result: Expr
}

export class Composition {
  private readonly results = new Map<string, Expr>()
  private readonly binders: Binder[] = []
  private readonly steps: { at: number; fact: Expr; precondition: Obligation }[] = []

  apply(spec: Contract, args: Expr[], instance: LawInstance, precondition: Obligation): Expr {
    const inputs = new Map(args.map((arg, i) => [`x${i}`, arg]))
    const name = `result${this.steps.length}`
    const result = ir.variable(name, 'int')
    const concreteInputs = this.results.size
      ? new Map(args.map((arg, i) => [`x${i}`, ir.substitute(arg, this.results)]))
      : inputs
    this.results.set(name, ir.substitute(spec.result, concreteInputs))
    this.binders.push({ name, label: name, ty: 'int' })
    precondition.claim = ir.substitute(spec.requires, inputs)
    inputs.set('result', result)
    const post = ir.substitute(spec.ensures, inputs)
    this.steps.push({
      at: instance.obligations.length,
      precondition,
      fact: ir.or(ir.not(precondition.guard), ir.and(precondition.claim, post)),
    })
    return result
  }

  finish(instance: LawInstance) {
    const memo = new Map<Expr, Expr>()
    const concrete = (e: Expr) => ir.substitute(e, this.results, memo)
    let facts = ir.TRUE
    let valid = ir.TRUE
    let next = 0
    const abstract: Obligation[] = []

    const append = (o: Obligation) => {
      abstract.push({ ...o, guard: ir.and(facts, o.guard) })
      o.guard = ir.and(valid, concrete(o.guard))
      o.claim = concrete(o.claim)

      if (o.sides)
        o.sides = {
          ...o.sides,
          actual: concrete(o.sides.actual),
          expected: concrete(o.sides.expected),
        }

      instance.obligations.push(o)
    }

    const original = instance.obligations
    instance.obligations = []

    for (let i = 0; i <= original.length; i++) {
      while (this.steps[next]?.at === i) {
        const { precondition, fact } = this.steps[next++]!

        // WARNING: A call cannot use its own guarantee to prove its precondition.
        if (precondition.guard.t === 'lit' && precondition.guard.value === false) continue

        if (precondition.claim.t !== 'lit' || precondition.claim.value !== true) {
          const guard = concrete(precondition.guard)
          append(precondition)
          valid = ir.and(valid, ir.or(ir.not(guard), precondition.claim))
        }

        facts = ir.and(facts, fact)
      }

      if (i < original.length) append(original[i]!)
    }

    if (next !== this.steps.length) throw new Error('contract call lost during translation')
    instance.composed = { abstract, binders: [...instance.binders, ...this.binders] }
  }
}
