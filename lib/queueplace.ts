/** Filing order within a published snapshot. This is not a dispatch or credit order. */
export type QueueKind = "proof" | "disproof" | "statement" | "reduction" | "step";

export type QueuePr = {
  pr: number;
  id: string;
  by: string;
  since: string;
  st?: string;
  reason?: string;
  f?: string;
  kind?: QueueKind;
  profileId?: string;
  offQueue?: boolean;
  uncertain?: boolean;
};

export type QueueList = {
  at: string;
  queue: { running: number; perHour?: number | null };
  prs: QueuePr[];
  extra?: QueuePr[];
  extraUnavailable?: boolean;
};

export type QueuePlace = {
  /** 1-based position in `lane`, when this pull request is waiting in one. */
  place?: number;
  queueSize?: number;
  lane?: "check" | "verdict" | "review";
  /** Observed status or filing position at the snapshot. */
  line?: string;
  /** Set when the submission is not simply waiting its turn. */
  blocker?: string;
};

const KIND_RE = /^(statements|reductions|proofs)\/([^/]+)\.lean$/;

export function kindOf(p: QueuePr): QueueKind | null {
  if (!p.f) return p.kind ?? null;
  const m = KIND_RE.exec(p.f);
  if (!m) return null;
  if (m[1] === "statements") return "statement";
  if (m[1] === "reductions") return "reduction";
  return /\.R[0-9]{1,2}\.H[1-4]$/.test(m[2]) ? "step" : "proof";
}

/** The tracker marks the observation stale after two nominal publication cycles. */
export const SNAPSHOT_FRESH_MS = 30 * 60_000;
export function recentQueue(list: Pick<QueueList, "at">, now = Date.now()) {
  const age = now - Date.parse(list.at);
  return age >= 0 && age < SNAPSHOT_FRESH_MS;
}

export function pendingFor(since: string, now: number): string | null {
  const t = Date.parse(since);
  if (!Number.isFinite(t) || t > now) return null;
  const ms = Math.max(0, now - t);
  const days = Math.floor(ms / 86_400_000);
  if (days >= 1) return `${days} day${days === 1 ? "" : "s"}`;
  const hours = Math.floor(ms / 3_600_000);
  if (hours >= 1) return `${hours} hour${hours === 1 ? "" : "s"}`;
  const mins = Math.max(1, Math.floor(ms / 60_000));
  return `${mins} min`;
}

/** A full hour after publication even the end of the observation window is out of date. */
export function recentRate(list: QueueList, now: number) {
  const age = now - Date.parse(list.at);
  const count = list.queue?.perHour;
  return age >= 0 && age < 3600_000 && count != null && Number.isSafeInteger(count) && count >= 0 ? count : null;
}

type Indexed = {
  at: number;
  check: Map<number, number>;
  merge: Map<number, number>;
  review: Map<number, number>;
  unique: Map<number, QueuePr>;
  byHandle: Map<string, QueuePr[]>;
  // null means competing candidates. A title alone cannot select a winner.
  parents: Record<"statement" | "reduction", Map<string, QueuePr | null>>;
};

const indexes = new WeakMap<QueueList, Indexed>();

/** One shared index per immutable list. Resolve repeated rows before computing any boundary or rank. */
export function indexQueue(list: QueueList): Indexed {
  const cached = indexes.get(list);
  if (cached) return cached;
  const unique = new Map<number, QueuePr>();
  for (const p of list.prs) {
    if (p && Number.isSafeInteger(p.pr) && p.pr > 0) unique.set(p.pr, p);
  }
  for (const p of list.extra ?? []) {
    if (p && Number.isSafeInteger(p.pr) && p.pr > 0 && !unique.has(p.pr)) unique.set(p.pr, p);
  }
  const byHandle = new Map<string, QueuePr[]>();
  // Keep the two namespaces separate without allocating a prefixed string for every candidate.
  const parents: Indexed["parents"] = { statement: new Map(), reduction: new Map() };
  type Filing = { pr: number; time: number };
  const running: number[] = [];
  const waiting: Filing[] = [], merge: Filing[] = [], review: Filing[] = [];
  const at = Date.parse(list.at);
  for (const [pr, raw] of unique) {
    if (raw.offQueue || !raw.by || !raw.id || typeof raw.by !== "string" || typeof raw.id !== "string") {
      unique.delete(pr);
      continue;
    }
    const resolved = typeof raw.profileId === "string" && raw.profileId ? { ...raw, id: raw.profileId } : raw;
    const p = resolved.reason != null && typeof resolved.reason !== "string"
      ? { ...resolved, reason: undefined, uncertain: true } : resolved;
    if (p !== raw) unique.set(pr, p);
    const handle = p.by.toLowerCase();
    const bucket = byHandle.get(handle);
    if (bucket) bucket.push(p);
    else byHandle.set(handle, [p]);
    if (p.uncertain || p.st === "rejected") continue;
    const time = Date.parse(p.since);
    if (!Number.isFinite(time) || time > at) continue;
    if (!p.st) waiting.push({ pr, time });
    else if (p.st === "checking") running.push(time);
    else if (p.st === "verdict") merge.push({ pr, time });
    else if (p.st === "review") review.push({ pr, time });
    else continue;
    const k = kindOf(p);
    if (k === "statement" || k === "reduction") {
      const candidates = parents[k];
      candidates.set(p.id, candidates.has(p.id) ? null : p);
    }
  }
  running.sort((a,b) => a-b);
  const head = running.length ? running[Math.floor(running.length / 2)]! : at - 3 * 3600_000;
  function rank(rows: Filing[]) {
    // Carry the parsed instant through the sort instead of looking it up on every comparison.
    rows.sort((a, b) => a.time - b.time || a.pr - b.pr);
    const ranks = new Map<number, number>();
    for (const row of rows) ranks.set(row.pr, ranks.size);
    return ranks;
  }
  const indexed = {
    at, check: rank(waiting.filter(row => row.time >= head)), merge: rank(merge),
    review: rank(review), unique, byHandle, parents,
  };
  indexes.set(list, indexed);
  return indexed;
}

// tools/lint.py describe_target resolves a hypothesis through the reduction declaring it.
// A proof of that hypothesis is never the prerequisite of a nested reduction.
function prerequisite(p: QueuePr, statementRequired: (id: string) => boolean, parents: Indexed["parents"]) {
  const kind = kindOf(p);
  if (!kind || kind === "statement") return null;
  const target = kind === "reduction" ? /^(.+)\.R(?!0+$)[0-9]{1,2}$/.exec(p.id)?.[1] : p.id;
  if (!target) return null;
  const step = /^(.+\.R[0-9]{1,2})\.H[1-4]$/.exec(target);
  if (step) return parents.reduction.get(step[1]);
  if (kind === "step" || !statementRequired(target)) return null;
  return parents.statement.get(target);
}

// Both forms emitted by verdict_one.sh, including an existing filed-early label.
// Incidental or truncated text is insufficient evidence of a permanent decision.
export function filedEarly(reason?: string) {
  return /^filed before its (?:prerequisite `(?:statements|reductions)\/[A-Za-z0-9_.'-]+\.lean` )?statement\/reduction was merged; open a new pull request once it is on main$/.test(reason ?? "");
}
export const FILED_ACTION = "Check for reopening first. If the rejection still stands, follow this instruction from the verdict. Open a new pull request once the prerequisite is on main.";

export function queuePlace(
  list: QueueList,
  p: QueuePr,
  now = Date.now(),
  statementRequired: (id: string) => boolean = () => true,
): QueuePlace {
  const prior = indexes.get(list);
  const age = now - (prior?.at ?? Date.parse(list.at));
  if (!(age >= 0 && age < 7200_000)) return {};
  const idx = prior ?? indexQueue(list);
  const row = idx.unique.get(p.pr);
  if (!row || row.st !== p.st || row.by !== p.by || row.since !== p.since) return {};
  p = row;
  if (p.uncertain) return { line: "The snapshot cannot confirm the current status. Check the PR and its latest verdict before acting." };
  if (p.st === "checking") return { line: "A check was in progress at the last snapshot. This is not a verdict." };
  const rejected = p.st === "rejected";
  const early = rejected && filedEarly(p.reason);
  const missing = rejected && /has no Lean statement yet: send statements\/|a step needs its reduction merged first/.test(p.reason ?? "");
  if (!rejected || early || missing) {
    const parent = prerequisite(p, statementRequired, idx.parents);
    const decision = early ? `Rejected because this pull request was filed before its prerequisite merged. ${FILED_ACTION}` : "";
    if (parent && parent.pr !== p.pr) {
      const label = kindOf(parent) === "reduction" ? "reduction" : "Lean statement";
      const elapsed = pendingFor(parent.since, idx.at);
      const where = parent.st === "review" ? "labelled for manual review" : parent.st === "checking" ? "check in progress"
        : parent.st === "verdict" ? "awaiting a verdict" : "open";
      const hint = `Possible prerequisite · ${label} PR #${parent.pr}${elapsed ? ", open for "+elapsed : ""} (${where} at the snapshot). Check main for the required file.`;
      return { blocker: decision ? decision + " " + hint : hint };
    }
    if (early) return { blocker: decision };
    if (missing) return { blocker: "The checker reported a missing prerequisite. The snapshot identifies no open pull request with certainty. Check the required file on main and the PR verdict." };
  }
  if (list.extraUnavailable) return { line: "The snapshot is incomplete. Filing position is unavailable." };
  if (p.st === "review") {
    const ahead = idx.review.get(p.pr);
    if (ahead == null) return {};
    return { lane: "review", place: ahead + 1, queueSize: idx.review.size,
      line: `Review queue approx. #${ahead+1} of ${idx.review.size} by filing time among labelled PRs in this snapshot. Confirmed statements can move ahead of filing order. No automatic time estimate.` };
  }
  if (p.st === "verdict") {
    const ahead = idx.merge.get(p.pr);
    if (ahead == null) return {};
    return { lane: "verdict", place: ahead + 1, queueSize: idx.merge.size,
      line: `Verdict queue approx. #${ahead+1} of ${idx.merge.size} by filing time in this snapshot. Failed checks, priority and parallel workers can change processing order.` };
  }
  const ahead = idx.check.get(p.pr);
  if (!p.st && ahead != null) {
    return { lane: "check", place: ahead + 1, queueSize: idx.check.size,
      line: `Check queue approx. #${ahead+1} of ${idx.check.size} by filing time among recent unmarked PRs in this snapshot. Actual check order and eligibility are unknown.` };
  }
  return {};
}
