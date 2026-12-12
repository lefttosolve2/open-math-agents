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
import { etaMinutes, queuePlace, indexQueue, recentRate, filedEarly, FILED_ACTION, type QueueKind } from "@/lib/queueplace";

/**
 * Where each submission of one contributor stands, from data the site already has (no GitHub call from here):
 *  - the merger's list of open pull requests (tools/merger_loop.sh publish_pending, every 15 minutes, KV PRS_KEY): who
 *    opened each one, whether its check is running, done and waiting for the verdict, or rejected (with the reason);
 *  - the credit ledger (lib/ledger.ts): every merged pull request, that is every accepted submission;
 *  - the desk's own events: "submit" (sent, before the pull request is listed), "rejected" and "fault".
 * The wait is an estimate from the last hour's verdicts (`perHour`), and only when that hour had at least six.
 * Fewer than that is reported as no estimate. Position and blockers are lib/queueplace.ts.
 */
export const PRS_KEY = "pending:prs:v1";
export type PublishedPr = { pr: number; id: string; by: string; since: string; st?: string; reason?: string; reasonHead?: string; f?: string; kind?: QueueKind; profileId?: string; offQueue?: boolean; uncertain?: boolean };
/** `listedFrom`: when the merger's listing began (when it sends it): every pull request opened before then is on the list. */
/** `open`: the number of every open pull request not rejected ([batch] ones included: `prs` lists only those whose
 *  title is a problem id), for the queue's filing-order hold (app/api/queue/route.ts). */
export type PrList = { at: string; listedFrom?: string; open?: number[]; unattributed?: string[]; extraUnavailable?: boolean; queue: { running: number; queued: number | null; perHour?: number | null; verdictsOnly?: boolean }; prs: PublishedPr[]; extra?: PublishedPr[] };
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
  /** Queued: checks ahead of it. `waitMin` is set only when the last hour had at least six verdicts. */
  ahead?: number;
  waitMin?: number;
  /** 1-based place in the check, merge, or review queue. */
  place?: number;
  queueSize?: number;
  /** Position and estimate, or a short note that there is no estimate. */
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

let mem: { at: number; list: PrList | null } | null = null;

/** A list under two hours old: older ones no longer stand for the open pull requests. */
const fresh = (l: PrList | null | undefined): l is PrList => !!l && Array.isArray(l.prs) && Date.parse(l.at) <= Date.now() && Date.now() - Date.parse(l.at) < 7200_000;

/** The merger's latest list (cached 5 minutes per isolate, never past its own two hours), or the last good one this
 *  isolate read while that is under two hours old, or null. */
export async function getPrList(): Promise<PrList | null> {
  if (mem && Date.now() - mem.at < 300_000 && fresh(mem.list)) return mem.list;  // 5 min: the parse of ~60k rows dominated CPU
  let list: PrList | null = null;
  try {
    const kv = pendingKv();
    list = kv && await readSnapshot<PublishedPr, "prs", PrList>(kv, PRS_KEY, "prs");
  } catch {
    // Immutable overflow pages can reach a colo after their root: the last good list below, while it is fresh.
  }
  // KV fallback and overlapping reads can return an older complete generation.
  if (!fresh(list) || (fresh(mem?.list) && Date.parse(mem.list.at) > Date.parse(list.at))) {
    return fresh(mem?.list) ? mem.list : null;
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
  mem = { at: Date.now(), list };
  return list;
}

const prUrl = (n: number) => `https://github.com/${REPO}/pull/${n}`;
const prOf = (detail: string | null) => Number(/\/pull\/(\d+)/.exec(detail ?? "")?.[1]) || null;

/** How long a submission sent now waits (minutes), and how many are waiting before it. Minutes is null when the last hour had fewer than six verdicts. */
export function waitNow(_states: Map<number, Submission>, list: PrList): { waiting: number; minutes: number | null } {
  // This is a site-wide filing population, including tentative prerequisites.
  return waitEstimate(indexQueue(list).check.size, list);
}

function waitEstimate(waiting: number, list: PrList): { waiting: number; minutes: number | null } {
  const minutes = etaMinutes(recentRate(list, Date.now()), waiting);
  return { waiting, minutes };
}

/** Exclude known merges only in the display projection. */
function displayList(list: PrList, merged: Set<number>): PrList {
  const { unique } = indexQueue(list);
  for (const pr of merged) {
    if (unique.has(pr)) return { ...list, prs: list.prs.filter(p => p && !merged.has(p.pr)),
      extra: list.extra?.filter(p => p && !merged.has(p.pr)) };
  }
  return list;
}

function publishedSubmission(p: PublishedPr) {
  return { id: p.id, pr: p.pr, url: prUrl(p.pr), at: p.since, by: p.by };
}

function rejectedSubmission(p: PublishedPr) {
  return { ...publishedSubmission(p), state: "rejected" as const, ...(p.reason ? { reason: p.reason } : {}) };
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
  return { total: rejected.length, items: page.map(rejectedSubmission), nextBefore: more ? page[page.length - 1].pr : null };
}

/** The open pull requests of the list with their state; queued ones with their global place in the queue. */
export function openStates(list: PrList, handle?: string, ledgerAvailable = true): Map<number, Submission & { by: string }> {
  const out = new Map<number, Submission & { by: string }>();
  const { byHandle, unique } = indexQueue(list);
  const rows = handle === undefined ? unique.values() : (byHandle.get(handle.toLowerCase()) ?? []);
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
      out.set(p.pr, { ...rejectedSubmission(p), ...placeOf(list, p) });
      continue;
    }
    const base = publishedSubmission(p);
    const q = placeOf(list, p);
    if (p.st === "checking" || p.st === "verdict" || p.st === "review") out.set(p.pr, { ...base, state: p.st, ...q });
    else if (!p.st && q.place != null) {
      const ahead = q.place - 1;
      const waitMin = etaMinutes(recentRate(list, Date.now()), ahead);
      out.set(p.pr, { ...base, state: "queued", ahead, ...(waitMin != null ? { waitMin } : {}), ...q });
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
export async function submissionsOf(handle: string, profile: Profile | null, limit: number | "profile" = 40): Promise<{ list: PrList | null; items: Submission[]; ledgerAvailable: boolean; now: { waiting: number; minutes: number | null } | null }> {
  const h = handle.toLowerCase();
  const [list, own] = await Promise.all([getPrList(), mergedOf(h)]);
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
  const display = list ? displayList(list, knownMerged) : null;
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
  return { list, ledgerAvailable: own.available, items: typeof limit === "number" ? items.slice(0, limit) : items, now: list && !list.extraUnavailable ? waitEstimate(indexQueue(list).check.size, list) : null };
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
