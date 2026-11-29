import { cancel, type JobState } from '../examples/jobs.ts'
import { canMove, isTerminal, ship, type Order } from '../examples/orders.ts'
import { branch, model, step } from '../src/model.ts'

model<Order>('order lifecycle (examples/orders.ts)', {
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
    'terminal orders never transition': (prev) => !isTerminal(prev.status),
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

interface JobModelState {
  status: JobState
  attempts: number
}

model<JobModelState>('job lifecycle with bounded retries (examples/jobs.ts)', {
  init: () => ({ status: 'queued', attempts: 0 }),
  actions: {
    start: (s) =>
      s.status === 'queued' ? { status: 'running', attempts: s.attempts + 1 } : undefined,
    succeed: (s) => (s.status === 'running' ? { ...s, status: 'finished' } : undefined),
    retry: (s) =>
      s.status === 'running' && s.attempts < 2 ? { ...s, status: 'queued' } : undefined,
    cancel: (s) =>
      s.status !== 'finished' && s.status !== 'cancelled'
        ? { ...s, status: cancel(s.status) }
        : undefined,
  },
  invariants: {
    'attempts stay within retry budget': (s) => s.attempts >= 0 && s.attempts <= 2,
    'finished jobs ran at least once': (s) => s.status !== 'finished' || s.attempts >= 1,
  },
  transitions: {
    'attempt count never decreases': (prev, next) => next.attempts >= prev.attempts,
  },
  canReach: {
    'a queued job can always finish': {
      from: (s) => s.status === 'queued',
      to: (s) => s.status === 'finished',
    },
  },
  terminal: (s) => s.status === 'finished' || s.status === 'cancelled',
  eventually: {
    'every job finishes or cancels': (s) => s.status === 'finished' || s.status === 'cancelled',
  },
})

type WebhookEvent = 'authorized' | 'captured' | 'refunded'

interface PaymentState {
  stage: 'pending' | 'authorized' | 'captured' | 'refunded'
  balanceCents: number
  inFlight: readonly WebhookEvent[]
  processed: ReadonlySet<WebhookEvent>
  emitted: ReadonlySet<WebhookEvent>
}

function applyWebhook(state: PaymentState, event: WebhookEvent): PaymentState {
  if (state.processed.has(event)) return state
  const processed = new Set(state.processed)

  if (event === 'authorized' && state.stage === 'pending') {
    processed.add('authorized')
    return { ...state, stage: 'authorized', processed }
  }

  if (event === 'captured' && state.stage === 'authorized') {
    processed.add('captured')
    return { ...state, stage: 'captured', balanceCents: state.balanceCents + 100, processed }
  }

  if (event === 'refunded' && state.stage === 'captured') {
    processed.add('refunded')
    return { ...state, stage: 'refunded', balanceCents: state.balanceCents - 100, processed }
  }

  return state
}

model<PaymentState>('idempotent payment webhook delivery', {
  init: () => ({
    stage: 'pending',
    balanceCents: 0,
    inFlight: ['authorized'],
    processed: new Set(),
    emitted: new Set<WebhookEvent>(['authorized']),
  }),
  actions: {
    emitNext: (s) => {
      if (s.stage === 'authorized' && !s.emitted.has('captured')) {
        const emitted = new Set(s.emitted).add('captured')
        return { ...s, inFlight: [...s.inFlight, 'captured'], emitted }
      }

      if (s.stage === 'captured' && !s.emitted.has('refunded')) {
        const emitted = new Set(s.emitted).add('refunded')
        return { ...s, inFlight: [...s.inFlight, 'refunded'], emitted }
      }

      return undefined
    },
    deliver: (s) =>
      branch(
        s.inFlight.map((event, idx) => {
          const remaining = s.inFlight.filter((_, i) => i !== idx)
          return step(event, applyWebhook({ ...s, inFlight: remaining }, event))
        }),
      ),
    duplicate: (s) =>
      s.inFlight.length < 2
        ? branch(s.inFlight.map((event) => step(event, { ...s, inFlight: [...s.inFlight, event] })))
        : undefined,
  },
  invariants: {
    'balance is never negative and never double-charged': (s) =>
      s.balanceCents === 0 || s.balanceCents === 100,
    'captured stage matches 100 cent balance': (s) =>
      (s.stage === 'captured') === (s.balanceCents === 100),
    'refunded stage always returns balance to zero': (s) =>
      s.stage !== 'refunded' || s.balanceCents === 0,
  },
  terminal: (s) => s.stage === 'refunded' && s.inFlight.length === 0,
  fair: ['deliver', 'emitNext'],
  leadsTo: {
    'an authorized payment eventually completes through refund': {
      from: (s) => s.stage === 'authorized',
      to: (s) => s.stage === 'refunded',
    },
  },
})

type ClientId = 'a' | 'b'

interface LeaseState {
  leaseHolder: ClientId | null
  currentToken: number
  storageToken: number
  clients: Record<ClientId, { holding: boolean; token: number }>
}

const CLIENTS: readonly ClientId[] = ['a', 'b']

model<LeaseState>('fenced distributed lease prevents stale overwrites', {
  init: () => ({
    leaseHolder: null,
    currentToken: 0,
    storageToken: 0,
    clients: {
      a: { holding: false, token: 0 },
      b: { holding: false, token: 0 },
    },
  }),
  actions: {
    acquire: (s) => {
      if (s.leaseHolder !== null || s.currentToken >= 2) return undefined
      return branch(
        CLIENTS.filter((c) => !s.clients[c].holding).map((client) => {
          const token = s.currentToken + 1
          return step(client, {
            ...s,
            leaseHolder: client,
            currentToken: token,
            clients: { ...s.clients, [client]: { holding: true, token } },
          })
        }),
      )
    },
    expireLease: (s) => (s.leaseHolder !== null ? { ...s, leaseHolder: null } : undefined),
    write: (s) =>
      branch(
        CLIENTS.filter((c) => s.clients[c].holding).map((client) => {
          const clientToken = s.clients[client].token
          const accepted = clientToken >= s.storageToken
          return step(`${client}@tok${clientToken}`, {
            ...s,
            storageToken: accepted ? clientToken : s.storageToken,
            clients: { ...s.clients, [client]: { holding: false, token: 0 } },
            leaseHolder: s.leaseHolder === client ? null : s.leaseHolder,
          })
        }),
      ),
  },
  invariants: {
    'storage token never exceeds coordinator token': (s) => s.storageToken <= s.currentToken,
  },
  transitions: {
    'storage token is monotonically non-decreasing': (prev, next) =>
      next.storageToken >= prev.storageToken,
  },
  reachable: {
    'two clients can overlap holding stale and fresh leases': (s) =>
      s.clients.a.holding && s.clients.b.holding,
  },
})
