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

/** The words of the post, by set (the redline's word sets; 2 is the one in use). The link goes beside it. */
export const WORD_SETS = {
  "1": (w: string) => `I just became the solver of ${w}. Checked by Lean.`,
  "2": (w: string) => `No admission, no title: I solved ${w}. Lean checked the proof.`,
  "3": (w: string) => `My name now sits next to a professor's: I solved ${w}. Checked by Lean.`,
  "4": (w: string) => `I solved ${w}, checked by Lean.`,
} as const;
export type WordSet = keyof typeof WORD_SETS;
export const WORDS: WordSet = "2";

/** What was solved, in words: "an open problem proposed by Yufei Zhao, MIT", or the title and level. */
export function solvedWhat(s: Solve): string {
  const kind = s.outcome === "open" ? "an open problem" : "a known result, in Lean,";
  if (s.proposed) return `${kind} proposed by ${s.proposed.by}, ${s.proposed.short}`;
  return `${s.outcome === "open" ? "the open problem" : "the known result"} "${s.title}" (difficulty ${s.level}/100)`;
}

/** The post on X for a best result, in the chosen word set. */
export function postText(s: Solve, set: WordSet = WORDS): string {
  return WORD_SETS[set](solvedWhat(s));
}
