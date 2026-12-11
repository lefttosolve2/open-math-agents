/**
 * Filing order on the site (tools/filing_order.py): the merger's published list of open pull requests, read for the
 * batch job (tools/batch_pr.sh) and the site's lanes (tools/site_batch.sh) by GET /api/pending?view=earliest. Pure
 * functions (no imports), so tests/filing-order-route.test.mjs runs them as they are.
 */
/** A row of the merger's list. Filing order: `f` the single pull request's file, `h` the head a first-sighting
 * `since` is for, `x` not a submission into main (holds nothing back), `u` its files not read yet (unresolved). */
export type PublishedPr = { pr: number; id: string; by: string; since: string; st?: string; reason?: string; reasonHead?: string; f?: string; h?: string; x?: true; u?: true };

const ID_RE = /^[A-Za-z0-9_.'-]{1,200}$/;
const HEAD_RE = /^[0-9a-f]{40}$/;
const STATES = new Set(["checking", "verdict", "rejected", "review"]);
export const SUBMISSION_PATH_RE = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]{1,200}\.lean$/;

/**
 * One row the merger posts (prs[]), checked, or null. A row whose title is not a problem id is kept when it carries
 * the filing order's own data: its file (`f`: the problem id comes from it), or `h`/`u`/`x` (a [batch] pull request,
 * or one whose files are not read yet). Those keep id "": the contributor pages and the desk skip them, as before.
 */
export function publishedRow(raw: unknown, handleRe: RegExp): PublishedPr | null {
  const x = raw as { pr?: unknown; id?: unknown; by?: unknown; since?: unknown; st?: unknown; reason?: unknown; reasonHead?: unknown; f?: unknown; h?: unknown; x?: unknown; u?: unknown };
  if (!x || !Number.isInteger(x.pr) || typeof x.id !== "string" || typeof x.by !== "string" || !handleRe.test(x.by.replace(/\[bot\]$/, ""))) return null;
  const f = typeof x.f === "string" && SUBMISSION_PATH_RE.test(x.f) ? x.f : undefined;
  const h = typeof x.h === "string" && HEAD_RE.test(x.h) ? x.h : undefined;
  const id = ID_RE.test(x.id) ? x.id : f ? f.slice(f.indexOf("/") + 1, -5) : "";
  if (!id && !h && !x.u && !x.x) return null;
  return {
    pr: x.pr as number, id, by: x.by, since: typeof x.since === "string" ? x.since.slice(0, 25) : "",
    ...(typeof x.st === "string" && STATES.has(x.st) ? { st: x.st } : {}),
    ...(x.st === "rejected" && typeof x.reason === "string" && x.reason &&
      typeof x.reasonHead === "string" && HEAD_RE.test(x.reasonHead) ? { reasonHead: x.reasonHead } : {}),
    ...(typeof x.reason === "string" && x.reason ? { reason: x.reason.replace(/\s+/g, " ").slice(0, 300) } : {}),
    // the submitted file, when the merger sends it: view=earliest matches by it instead of the title
    ...(f ? { f } : {}),
    ...(h ? { h } : {}),
    ...(x.x ? { x: true as const } : {}),
    ...(x.u ? { u: true as const } : {}),
  };
}

/** Whether a published row is a submission the contributor pages and the desk show (a problem id). */
export const shown = (p: PublishedPr) => p.id !== "";

export type Earliest = {
  earliest: Record<string, { pr: number; by: string; since: string }>;
  unresolved: { pr: number; by: string; since: string }[];
  mine?: { since: string; h?: string };
};

/**
 * For each path, the earliest open pull request (by its filing time, "since", then number) still in the running (not
 * rejected, not out of main) from an author other than `by`, matched by its file when the merger publishes one, else
 * by its title (the problem id, case-insensitively). `unresolved`: the open pull requests from other authors whose
 * files the merger has not read yet, oldest first (at most 200): any of them may hold one of these files. `mine`: the
 * row of pull request `me`, if asked (its filing time, and the head a first-sighting time is for).
 */
export function earliestFor(prs: PublishedPr[], paths: string[], by: string, me?: number): Earliest {
  const byPath = new Set(paths), byId = new Map<string, string[]>();
  for (const x of paths) {
    const id = x.slice(x.indexOf("/") + 1, -5).toLowerCase();
    byId.set(id, [...(byId.get(id) ?? []), x]);
  }
  // a total order: filing time (none: last), then number
  const key = (x: { since: string }) => x.since || "\uffff";
  const before = (a: { pr: number; since: string }, b: { pr: number; since: string }) =>
    key(a) !== key(b) ? key(a) < key(b) : a.pr < b.pr;
  const earliest: Earliest["earliest"] = {};
  const unresolved: Earliest["unresolved"] = [];
  let mine: Earliest["mine"];
  for (const p of prs) {
    if (me !== undefined && p.pr === me) mine = { since: p.since, ...(p.h ? { h: p.h } : {}) };
    if (p.x || p.st === "rejected" || (p.by ?? "").toLowerCase() === by) continue;
    if (p.u) unresolved.push({ pr: p.pr, by: p.by, since: p.since });   // (and still matched by its title below)
    const hits = typeof p.f === "string" ? (byPath.has(p.f) ? [p.f] : []) : p.id ? (byId.get(p.id.toLowerCase()) ?? []) : [];
    for (const x of hits) {
      const e = earliest[x];
      if (!e || before(p, e)) earliest[x] = { pr: p.pr, by: p.by, since: p.since };
    }
  }
  unresolved.sort((a, b) => (before(a, b) ? -1 : before(b, a) ? 1 : 0));
  return { earliest, unresolved: unresolved.slice(0, 200), ...(mine ? { mine } : {}) };
}
