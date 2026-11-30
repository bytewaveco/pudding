import { model } from '@bytewaveco/pudding/model'

import { canMove, isTerminal, ship, type Order } from './orders.ts'

model<Order>('order lifecycle', {
  init: () => ({ status: 'draft', paid: false }),
  actions: {
    pay: (s) => (s.status === 'draft' && !s.paid ? { ...s, paid: true } : undefined),
    place: (s) => (s.status === 'draft' ? { ...s, status: 'placed' } : undefined),
    ship: (s) => (s.status === 'placed' && s.paid ? ship(s) : undefined),
    cancel: (s) => (canMove(s.status, 'cancelled') ? { ...s, status: 'cancelled' } : undefined),
  },
  invariants: {
    'shipped orders are always paid': (s) => s.status !== 'shipped' || s.paid,
  },
  transitions: {
    'terminal orders never change': (prev) => !isTerminal(prev.status),
  },
  reachable: {
    'an order can be shipped': (s) => s.status === 'shipped',
    'an order can be cancelled': (s) => s.status === 'cancelled',
  },
  terminal: (s) => isTerminal(s.status),
  eventually: {
    'every order eventually reaches a terminal state': (s) => isTerminal(s.status),
  },
})
