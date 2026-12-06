/**
 * The Erdős tracker (/erdos). Pure functions, no imports: app/erdos/page.tsx wires them to data/erdos_tracker.json
 * (erdosproblems.com's record, scripts/build_erdos_tracker.py) and to the solves recorded here; tests/erdostracker.test.mjs
 * checks them. Every series is a running total: it only goes up.
 */

/** number, informal state, date of the last status update, prize ("" for none), tags. */
export type ErdosRow = [number, string, string, string, string[]];
export type Outcome = "solved" | "open" | "other";

const SOLVED = new Set(["proved", "disproved", "solved"]);
const OPEN = new Set(["open", "falsifiable", "verifiable", "decidable"]);

/** erdosproblems.com's state, as this site counts it: proved, disproved or solved is solved; independent and the
 * "not provable" states are settled otherwise and count as neither. */
export function outcomeOfState(state: string): Outcome {
  const s = state.replace(/\s*\(lean\)\s*$/i, "").trim().toLowerCase();
  return SOLVED.has(s) ? "solved" : OPEN.has(s) ? "open" : "other";
}

/** A running total by day: one point per day with at least one date, never falling, ending at the number of dates.
 * from: dates before it count on that day (the day a record started). */
export function upSeries(dates: string[], from = ""): { day: string; n: number }[] {
  const per = new Map<string, number>();
  for (const d of dates) {
    if (!/^\d{4}-\d{2}-\d{2}/.test(d)) continue;
    const k = d.slice(0, 10) < from ? from : d.slice(0, 10);
    per.set(k, (per.get(k) ?? 0) + 1);
  }
  let t = 0;
  return [...per.keys()].sort().map((day) => ({ day, n: (t += per.get(day)!) }));
}

const RATE: Record<string, number> = { $: 1, "£": 1.3, "₹": 0.012 };
/** A prize in US dollars (approximate for other currencies), 0 for none. */
export function prizeUsd(prize: string): number {
  const m = /^([$£₹])\s*([\d,]+)/.exec(prize.trim());
  return m ? Number(m[2].replace(/,/g, "")) * (RATE[m[1]] ?? 1) : 0;
}

export const BANDS = ["No prize", "Under $100", "$100 to $499", "$500 and up"] as const;
const bandOf = (usd: number) => (usd <= 0 ? 0 : usd < 100 ? 1 : usd < 500 ? 2 : 3);

/** Solved and total per prize band, in BANDS order. */
export function prizeBands(rows: ErdosRow[]): { band: string; solved: number; total: number }[] {
  const out = BANDS.map((band) => ({ band, solved: 0, total: 0 }));
  for (const r of rows) {
    const o = outcomeOfState(r[1]);
    if (o === "other") continue;
    const b = out[bandOf(prizeUsd(r[3]))];
    b.total += 1;
    if (o === "solved") b.solved += 1;
  }
  return out;
}

/** Solved and total for the most common tags, most problems first (ties by name). */
export function tagProgress(rows: ErdosRow[], top = 8): { tag: string; solved: number; total: number }[] {
  const m = new Map<string, { tag: string; solved: number; total: number }>();
  for (const r of rows) {
    const o = outcomeOfState(r[1]);
    if (o === "other") continue;
    for (const tag of r[4]) {
      const e = m.get(tag) ?? { tag, solved: 0, total: 0 };
      e.total += 1;
      if (o === "solved") e.solved += 1;
      m.set(tag, e);
    }
  }
  return [...m.values()].sort((a, b) => b.total - a.total || a.tag.localeCompare(b.tag)).slice(0, top);
}

/** The Erdős number of a main statement here ("Erdos123.erdos_123"); null for variants, steps and other problems. */
export function erdosNumberOf(id: string): number | null {
  const m = /^Erdos(\d+)\.erdos_\1$/.exec(id);
  return m ? Number(m[1]) : null;
}

/** Erdős problems solved here: each number once, its first solver, newest first. keep picks the solves that count. */
export function siteSolves(records: { problem_id: string; handle: string; created_at: string }[], keep: (id: string) => boolean = () => true) {
  const first = new Map<number, { n: number; id: string; handle: string; at: string }>();
  for (const r of records) {
    const n = erdosNumberOf(r.problem_id);
    if (n === null || !r.handle || !keep(r.problem_id)) continue;
    const had = first.get(n);
    if (!had || r.created_at < had.at) first.set(n, { n, id: r.problem_id, handle: r.handle, at: r.created_at });
  }
  return [...first.values()].sort((a, b) => (a.at < b.at ? 1 : a.at > b.at ? -1 : a.n - b.n));
}

/** The next round number of solves (every step) and how many are still to go: the goal line under the countdown. */
export function nextMilestone(solved: number, step = 50): { at: number; toGo: number } {
  const at = (Math.floor(solved / step) + 1) * step;
  return { at, toGo: at - solved };
}
