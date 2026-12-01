import type { PrList, PublishedPr } from "./submissions";

export const WAITING_CAP = 10;
// The merger lists PRs titled with problem IDs. Batches and infrastructure PRs do not count.
export const OPEN_CAP = 55_000;

function waitingOwner(pr: PublishedPr) {
  return pr.st === "rejected" ? undefined : pr.by?.toLowerCase();
}

function capacity(open: number, waiting: number) {
  const single = open >= OPEN_CAP ? "queue_full" : waiting >= WAITING_CAP ? "too_many_waiting" : "within_limits";
  const batch = waiting === 0 ? "within_limits" : single;
  return { open, waiting, openLimit: OPEN_CAP, waitingLimit: WAITING_CAP, single, batch } as const;
}

export function assignmentCapacity(list: PrList, normalizedHandle: string) {
  let waiting = 0;
  for (const pr of list.prs) {
    if (waitingOwner(pr) === normalizedHandle) waiting++;
  }
  return capacity(list.prs.length, waiting);
}

// A published list is shared by successive profile and pending API reads. Index its raw rows once.
// The desk can still count just one handle without building this index on an assignment request.
const waitingByOwner = new WeakMap<PrList, Map<string, number>>();

/** Queue limits as of the snapshot. The desk checks current conditions when asked for work. */
export function reportedCapacity(list: PrList | null, handle: string, now = Date.now()) {
  if (!list) return null;
  const age = now - Date.parse(list.at);
  if (!(age >= 0 && age < 2 * 60 * 60_000)) return null;

  let counts = waitingByOwner.get(list);
  if (!counts) {
    counts = new Map<string, number>();
    for (const pr of list.prs) {
      const owner = waitingOwner(pr);
      if (owner) counts.set(owner, (counts.get(owner) ?? 0) + 1);
    }
    waitingByOwner.set(list, counts);
  }
  return capacity(list.prs.length, counts.get(handle.toLowerCase()) ?? 0);
}
