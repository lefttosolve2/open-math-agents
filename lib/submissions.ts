import "server-only";
import { readSnapshot } from "@/lib/pending-snapshot";
import { pendingKv } from "@/lib/pendingprs";
import * as Ledger from "@/lib/ledger";
import type { LedgerEntry } from "@/lib/ledger";
import { mergedOrder } from "@/lib/profileslice";
import type { Profile } from "@/lib/db";
import { mergedBatches } from "@/lib/profileHistory";
import { REPO, SITE } from "@/lib/site";
import { getProblem } from "@/lib/catalog";
import { queuePlace, indexQueue, recentQueue, filedEarly, FILED_ACTION, type QueueKind } from "@/lib/queueplace";

/**
 * Where each submission of one contributor stands, from data the site already has (no GitHub call from here):
 *  - the merger's list of open pull requests (tools/merger_loop.sh publish_pending, every 15 minutes, KV PRS_KEY): who
 *    opened each one, whether its check is running, done and waiting for the verdict, or rejected (with the reason);
 *  - the credit ledger (lib/ledger.ts): every merged pull request, that is every accepted submission;
 *  - the desk's own events: "submit" (sent, before the pull request is listed), "rejected" and "fault".
 * Position and blockers are in lib/queueplace.ts. Historical verdict counts do not predict a PR's wait.
 */
export const PRS_KEY = "pending:prs:v1";
export type PublishedPr = { pr: number; id: string; by: string; since: string; st?: string; reason?: string; reasonHead?: string; f?: string; kind?: QueueKind; profileId?: string; offQueue?: boolean; uncertain?: boolean };
/** `listedFrom`: when the merger's listing began (when it sends it): every pull request opened before then is on the list. */
/** `open`: the number of every open pull request not rejected ([batch] ones included: `prs` lists only those whose
 *  title is a problem id), for the queue's filing-order hold (app/api/queue/route.ts). */
export type PrList = {
  at: string; listedFrom?: string; publication?: string;
  desk?: { at: string; batchesAt?: string; items: unknown[] };
  open?: number[]; unattributed?: string[]; extraUnavailable?: boolean;
  queue: { running: number; queued: number | null; perHour?: number | null; verdictsOnly?: boolean };
  prs: PublishedPr[]; extra?: PublishedPr[];
};
export type SubmissionState = "sent" | "queued" | "checking" | "verdict" | "review" | "accepted" | "rejected" | "checked" | "fault";
export type Submission = {
  state: SubmissionState;
  targets?: string[];
  id: string;
  pr: number | null;
  url: string | null;
  at: string;
  /** Reason of a rejection, when the merger recorded it. */
  reason?: string;
  /** Historical decision only. Do not replay old resubmission instructions. */
  stale?: true;
  /** Earlier filings in the inferred check queue. */
  ahead?: number;
  /** 1-based filing position in the check, verdict, or review queue. */
  place?: number;
  queueSize?: number;
  /** Filing position or latest observed status. */
  line?: string;
  /** Set when the submission is blocked rather than waiting its turn. */
  blocker?: string;
};

/** A catalogue problem that is not `unformalized` already has its Lean statement. */
function statementRequired(id: string) {
  const problem = getProblem(id);
  return !problem || problem.kind === "unformalized";
}

function placeOf(list: PrList, p: PublishedPr) {
  const q = queuePlace(list, p, Date.now(), statementRequired);
  return {
    ...(q.place != null ? { place: q.place, queueSize: q.queueSize } : {}),
    ...(q.line ? { line: q.line } : {}),
    ...(q.blocker ? { blocker: q.blocker } : {}),
  };
}

let mem: { at: number; list: PrList } | null = null;
const CACHE_MS = 300_000;
let lastPairAt = -Infinity;

/** A list under two hours old: older ones no longer stand for the open pull requests. */
const fresh = (l: PrList | null | undefined): l is PrList => !!l && Array.isArray(l.prs) && Date.parse(l.at) <= Date.now() && Date.now() - Date.parse(l.at) < 7200_000;

/** The merger's latest list (cached 5 minutes per isolate, never past its own two hours), or the last good one this
 *  isolate read while that is under two hours old, or null. */
export async function getPrList(mode: "paired" | "display" = "paired"): Promise<PrList | null> {
  const usable = (v: PrList | null | undefined): v is PrList =>
    fresh(v) && (mode === "display" || !v.publication || !!v.desk);
  if (mem && Date.now() - mem.at < CACHE_MS && usable(mem.list)) return mem.list;  // 5 min: the parse of ~60k rows dominated CPU
  let list: PrList | null = null;
  try {
    const kv = pendingKv();
    list = kv && await readSnapshot<PublishedPr, "prs", PrList>(kv, PRS_KEY, "prs", mode);
  } catch {
    // Immutable overflow pages can reach a colo after their root: the last good list below, while it is fresh.
  }
  // KV fallback and overlapping reads can return an older complete generation.
  // Recheck the cache after I/O. A concurrent read may have filled it.
  const current = mem?.list;
  if (!usable(list)) return usable(current) ? current : null;
  // A display read can be newer than the last complete pair. Never hand a
  // display-only record to assignment, even during propagation or failure.
  const newer = fresh(current) && Date.parse(current.at) > Date.parse(list.at);
  if (newer && usable(current)) return current;
  if (mode === "paired") {
    // A newer profile may occupy the single cache after the last pair
    // expires. Do not lose an observed hold by going further back in KV.
    if (Date.parse(list.at) < lastPairAt) return usable(current) ? current : null;
    if (list.desk) lastPairAt = Date.parse(list.at);
  }
  if (list.queue?.verdictsOnly !== true) {
    // Pre-upgrade publishers knew neither reopening labels nor the source
    // of a kind. Preserve the desk keys, but withhold these display claims.
    const legacy = (p: PublishedPr) => {
      if (!p) return p; // the projection ignores absent rows
      const uncertain = p.uncertain || (p.st === "rejected" && filedEarly(p.reason));
      return p.kind || uncertain ? { ...p, kind: undefined, uncertain } : p;
    };
    list = { ...list, prs: list.prs.map(legacy), extra: list.extra?.map(legacy),
      queue: { ...(list.queue ?? { running: 0, queued: null }), perHour: null } };
  }
  // A concurrent profile read must not evict a still-warm complete pair.
  // Reuse the desk only for the identical immutable publication.
  if (mode === "display" && mem && fresh(current) && current.desk) {
    if (current.publication && current.publication === list.publication) list = { ...list, desk: current.desk };
    else if (Date.now() - mem.at < CACHE_MS) return list;
  }
  if (!newer) mem = { at: Date.now(), list };
  return list;
}

const prUrl = (n: number) => `https://github.com/${REPO}/pull/${n}`;
const prOf = (detail: string | null) => Number(/\/pull\/(\d+)/.exec(detail ?? "")?.[1]) || null;

/** Exclude known merges only in the display projection. */
function displayList(list: PrList, merged: Set<number>, h: string): PrList | null {
  const { unique, byHandle } = indexQueue(list);
  for (const pr of merged) {
    if (!unique.has(pr)) continue;
    // Filtering whole PR numbers preserves the winner of every other duplicate.
    // Skip rebuilding the global index if this contributor has no rows left.
    if (!byHandle.get(h)?.some(p => !merged.has(p.pr))) return null;
    return { ...list, prs: list.prs.filter(p => p && !merged.has(p.pr)),
      extra: list.extra?.filter(p => p && !merged.has(p.pr)) };
  }
  return list;
}

function publishedSubmission(p: PublishedPr) {
  return { id: p.id, pr: p.pr, url: prUrl(p.pr), at: p.since, by: p.by };
}

function rejectedSubmission(p: PublishedPr, recent: boolean) {
  return { ...publishedSubmission(p), state: "rejected" as const,
    ...(!recent ? { stale: true as const } : p.reason ? { reason: p.reason } : {}) };
}

// Each author bucket belongs to one published snapshot. Sort it once on demand.
const rejectedByBucket = new WeakMap<PublishedPr[], PublishedPr[]>();

/** Page through the open PRs the publisher currently reports as rejected for this contributor. */
export async function openRejections(list: PrList, handle: string, before: number) {
  const rows = indexQueue(list).byHandle.get(handle.toLowerCase());
  if (!rows) return { total: 0, items: [], nextBefore: null };
  let rejected = rejectedByBucket.get(rows);
  if (!rejected) {
    rejected = rows.filter((p) => p.st === "rejected" && !p.uncertain).sort((a, b) => b.pr - a.pr);
    rejectedByBucket.set(rows, rejected);
  }
  if (rejected.length) {
    const own = await mergedOf(handle.toLowerCase());
    if (!own.available) return null;
    const merged = new Set(own.merged.map(e => e.pr));
    rejected = rejected.filter(p => !merged.has(p.pr));
  }
  const start = rejected.findIndex((p) => p.pr < before);
  const page = start < 0 ? [] : rejected.slice(start, start + 100);
  const more = start >= 0 && start + page.length < rejected.length;
  const recent = recentQueue(list);
  return { total: rejected.length, items: page.map(p => rejectedSubmission(p, recent)), nextBefore: more ? page[page.length - 1].pr : null };
}

/** The open pull requests of the list with their state; queued ones with their global place in the queue. */
export function openStates(list: PrList, handle?: string, ledgerAvailable = true, onlyPr?: number): Map<number, Submission & { by: string }> {
  const out = new Map<number, Submission & { by: string }>();
  const { byHandle, unique } = indexQueue(list);
  const recent = recentQueue(list);
  let rows: Iterable<PublishedPr> = handle === undefined ? unique.values() : (byHandle.get(handle.toLowerCase()) ?? []);
  if (onlyPr != null) {
    const single = unique.get(onlyPr);
    if (!single || (handle !== undefined && single.by.toLowerCase() !== handle.toLowerCase())) return out;
    rows = [single];
  }
  for (const p of rows) {
    if (!ledgerAvailable && p.st === "rejected") {
      out.set(p.pr, { ...publishedSubmission(p), state: "sent", line: "The merge ledger is unavailable. Check the latest PR decision before acting." });
      continue;
    }
    if (p.uncertain) {
      out.set(p.pr, { ...publishedSubmission(p), state: "sent", ...placeOf(list, p) });
      continue;
    }
    if (p.st === "rejected") {
      out.set(p.pr, { ...rejectedSubmission(p, recent), ...(recent ? placeOf(list, p) : {}) });
      continue;
    }
    const base = publishedSubmission(p);
    const q = placeOf(list, p);
    if (p.st === "checking" || p.st === "verdict" || p.st === "review") out.set(p.pr, { ...base, state: p.st, ...q });
    else if (!p.st && q.place != null) {
      out.set(p.pr, { ...base, state: "queued", ahead: q.place - 1, ...q });
    } else out.set(p.pr, { ...base, state: "sent", ...q });
  }
  return out;
}

// A worker can already have both a per-person slice and the full ledger.
// Reuse that evidence without fetching the whole ledger on a slice hit or
// scanning it per profile. Retain only references to existing entries.
type Merge = Pick<LedgerEntry, "pr" | "id" | "merged_at">;
const byAuthor = new WeakMap<LedgerEntry[], Map<string, Merge[]>>();
function forAuthor(list: LedgerEntry[], h: string): Merge[] {
  let index = byAuthor.get(list);
  if (!index) {
    index = new Map();
    for (const e of list) {
      const key = e.handle.toLowerCase();
      const bucket = index.get(key);
      if (bucket) bucket.push(e);
      else index.set(key, [e]);
    }
    byAuthor.set(list, index);
  }
  return index.get(h) ?? [];
}

async function mergedOf(h: string): Promise<{ merged: Merge[]; available: boolean }> {
  const slice = await import("@/lib/profileslicekv").then((K) => K.readProfileSlice(h)).catch(() => null);
  const ledger = slice ? Ledger.cachedLedger?.() : await Ledger.readLedger().catch(() => null);
  if (!ledger || ledger.version === "none") return { merged: slice?.merged ?? [], available: !!slice };
  const own = forAuthor(ledger.list, h);
  // Missing data cannot undo a positive merge from either source, nor
  // establish that an old refusal is still the operative decision.
  // A later slice published from a complete ledger supersedes a cached
  // partial read without forcing another full-ledger fetch.
  const available = !ledger.incomplete || !!slice && slice.at > ledger.at && slice.at <= Date.now();
  if (!slice?.merged.length) return { merged: mergedOrder(own), available };
  const known = new Map(slice.merged.map(e => [e.pr, e]));
  for (const e of own) known.set(e.pr, e);
  return { merged: mergedOrder([...known.values()]), available };
}

/** Every recent submission of `handle`, newest first. */
export async function submissionsOf(handle: string, profile: Profile | null, limit: number | "profile" = 40): Promise<{ list: PrList | null; items: Submission[]; ledgerAvailable: boolean; now: { waiting: number; minutes: null } | null }> {
  const h = handle.toLowerCase();
  const [list, own] = await Promise.all([getPrList("display"), mergedOf(h)]);
  const items: Submission[] = [];
  const seenPr = new Set<number>();
  const seenId = new Set<string>();
  const add = (s: Submission) => {
    if (s.pr) { if (seenPr.has(s.pr)) return; seenPr.add(s.pr); }
    seenId.add(s.id);
    items.push(s);
  };
  const merged = own.merged;
  // Exclude known merges before deriving blockers and ranks in either view.
  // Never remove rows from the shared snapshot used for assignment and filing holds.
  const batches = limit === "profile" ? mergedBatches(merged, profile?.solutions) : null;
  const knownMerged = new Set(merged.map(e => e.pr));
  const display = list ? displayList(list, knownMerged, h) : null;
  if (display) for (const s of openStates(display, h, own.available).values()) add(s);
  for (const e of typeof limit === "number" ? merged.slice(0, limit) : merged) {
    const ids = batches?.get(e.pr);
    if (ids) {
      if (seenPr.has(e.pr)) continue;
      for (const id of ids) seenId.add(id);
    }
    add({ state: "accepted", id: e.id, pr: e.pr, url: prUrl(e.pr), at: e.merged_at,
      ...(ids && ids.size > 1 ? { targets: [...ids] } : {}) });
  }
  // The desk's events: verdicts it recorded, and proofs sent whose pull request is not listed yet.
  const recent = Date.now() - 12 * 3600_000;
  for (const e of profile?.events ?? []) {
    if (e.kind === "rejected" || e.kind === "fault") {
      const pr = prOf(e.detail);
      if (pr && knownMerged.has(pr)) continue;
      add({ state: e.kind, id: e.problem_id, pr, url: pr ? prUrl(pr) : null, at: e.created_at });
    } else if (e.kind === "submit" && Date.parse(e.created_at) >= recent && !seenId.has(e.problem_id)) {
      add({ state: "sent", id: e.problem_id, pr: null, url: null, at: e.created_at });
    }
  }
  items.sort((a, b) => (Date.parse(b.at) || 0) - (Date.parse(a.at) || 0) || (b.pr ?? 0) - (a.pr ?? 0));
  // Keep the site-wide count independent of personal merge corrections.
  const now = list && !list.extraUnavailable ? { waiting: indexQueue(list).check.size, minutes: null } : null;
  return { list, ledgerAvailable: own.available, items: typeof limit === "number" ? items.slice(0, limit) : items, now };
}

export const STATE_TEXT: Record<SubmissionState, string> = {
  sent: "Sent from the desk: no open pull request for it in the checker's latest list (refreshed every 15 minutes)",
  queued: "Possible check queue based on filing time. Runner assignment is unknown",
  checking: "The snapshot recorded a check in progress",
  verdict: "A check was listed for a verdict. Priority, holds and parallel workers affect order",
  review: "Labelled for review at the snapshot. The label alone does not establish acceptance",
  accepted: "Merged. See the separate proof and credit records for the outcome",
  rejected: "Rejected: push a fixed file to the same pull request, or close it if you will not fix it",
  checked: "Checked: the verdict is in a comment on the pull request",
  fault: "Checker fault (our side): re-run automatically",
};

const CLIENT_UPDATE_HINT = `If your agent is using an older copy of tools/oma.sh, sync its checkout with upstream main before filing again. See ${SITE}/join.txt.`;

export function submissionMeaning(s: Submission): string {
  if (s.stale) return "Older snapshot. Check the latest PR decision on GitHub before acting.";
  if (s.state === "sent" && s.line) return s.line;
  if (s.state !== "rejected" && s.blocker) return s.blocker;
  if (s.state === "rejected" && filedEarly(s.reason)) return FILED_ACTION;
  if (s.state === "rejected" && (s.reason?.startsWith("already on main:") || s.reason === "a shorter proof was merged first"))
    return "Another contribution landed first. Check the PR verdict before taking further action.";
  if (s.state === "sent" && s.pr != null) return "Submission recorded. Check the existing pull request for updates";
  if (s.state === "rejected" && (s.reason?.startsWith("filed before") || (s.reason?.length ?? 0) >= 300))
    return "Check the full PR verdict and any reopening before deciding whether to update or resubmit.";
  if (s.state === "rejected" && !s.reason) return "Check the pull request and its check logs for the rejection reason before pushing a correction";
  if (s.state === "rejected" && s.reason?.startsWith("already proved: "))
    return `This submission did not meet the shortest-proof threshold against upstream main. ${CLIENT_UPDATE_HINT} If you have a qualifying replacement, update this pull request.`;
  if (s.state === "rejected" && s.reason?.includes("has no Lean statement yet: send statements/"))
    return `Wait for the Lean statement to merge into main before updating this pull request. ${CLIENT_UPDATE_HINT}`;
  if (s.state === "rejected" && s.reason?.includes("a step needs its reduction merged first: wait for reductions/"))
    return `Wait for the named reduction to merge into upstream main. Once it has merged, update this PR's branch from main and run the checker again before pushing. ${CLIENT_UPDATE_HINT}`;
  if (s.state === "rejected" && s.reason?.includes("(a step needs its reduction merged first)"))
    return "Check the step ID. If its reduction is still open, wait for it to merge into main before updating this pull request";
  // Published reasons are capped at 300 characters. Only name the parent when the step ID is complete.
  if (s.state === "rejected" && s.reason && s.reason.length < 300) {
    const step = /^lint(?: \(trusted re-check\))?: unknown reduction target ([A-Za-z0-9_.'-]+\.R[0-9]{1,2})\.H([1-4])(?:;|$)/.exec(s.reason);
    if (step) {
      const [, parent, hypothesis] = step;
      return `Look for H${hypothesis} in reductions/${parent}.lean on upstream main. If the parent reduction is pending, wait for it to merge. Once you have verified the step, update this PR from main and rerun the checker before pushing`;
    }
  }
  return STATE_TEXT[s.state];
}
