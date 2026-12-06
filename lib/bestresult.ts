/**
 * The "Best result" block (components/BestResult.tsx) on a profile and on a solved problem's page: one rule for the
 * most notable solve and one text builder for the post on X. Pure functions, no imports; tests/bestresult.test.mjs.
 *
 * Rule: a problem a professor proposed (lib/universities.ts, "direct") comes first; else the hardest by level. Equal
 * candidates go to the hardest, then the earliest. Only checked results count: an open problem whose statement was
 * checked, a known result or a warm-up; nothing still being verified, mis-stated or a reduction step.
 */

export type Proposer = { by: string; mark: string; short: string; name: string; slug: string };
export type Solve = { id: string; title: string; level: number; at: string; outcome: string; disproof?: boolean; proposed: Proposer | null };

const COUNTED = new Set(["open", "known", "warmup"]);

export function bestResult(solves: Solve[]): Solve | null {
  const ok = solves.filter((s) => COUNTED.has(s.outcome));
  const pool = ok.some((s) => s.proposed) ? ok.filter((s) => s.proposed) : ok;
  return [...pool].sort((a, b) => b.level - a.level || (a.at < b.at ? -1 : a.at > b.at ? 1 : 0) || a.id.localeCompare(b.id))[0] ?? null;
}

/** What was solved, in words: "an open problem posed at MIT", or the title and level. */
export function solvedWhat(s: Solve): string {
  const kind = s.outcome === "open" ? "an open problem" : "a known result";
  if (s.proposed) return `${kind} posed at ${s.proposed.short}`;
  return `${s.outcome === "open" ? "the open problem" : "the known result"} "${s.title}" (difficulty ${s.level}/100)`;
}

/** The post on X for a best result (the restrained wording): "I solved an open problem posed at MIT, checked by Lean." */
export function postText(s: Solve): string {
  return `I solved ${solvedWhat(s)}, checked by Lean.`;
}

/** The line under the best result: "MIT problem solved · Proposed by Yufei Zhao, Massachusetts Institute of Technology". */
export function bestLine(s: Solve): string {
  return s.proposed ? `${s.proposed.short} problem solved · Proposed by ${s.proposed.by}, ${s.proposed.name}` : `Difficulty ${s.level}/100`;
}
