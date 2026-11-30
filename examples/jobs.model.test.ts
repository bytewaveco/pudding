import { model } from '@bytewaveco/pudding/model'

import { cancel, type JobState } from './jobs.ts'

interface JobRun {
  status: JobState
  attempts: number
}

model<JobRun>('job lifecycle with bounded retries', {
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
