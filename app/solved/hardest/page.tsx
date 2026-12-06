import type { Metadata } from "next";
import Link from "@/components/Link";
import Title from "@/components/Title";
import UniChip from "@/components/UniChip";
import MERGED from "@/data/merged_proofs.json";
import { getSolvedForPage } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { hardestSolved, withMergedProofs } from "@/lib/levelcore";
import { outcomeOf, type Outcome } from "@/lib/outcome";
import { uniFor } from "@/lib/universities";

export const revalidate = 300;
export const metadata: Metadata = {
  title: "Hardest problems solved",
  description: "The hardest problems solved here so far, ranked by each problem's difficulty level, with solver and date.",
};

const SHOWN = 100;
const day = (iso: string) => (iso ? iso.slice(0, 10) : "—");
const RESULT: Partial<Record<Outcome, string>> = { open: "Open problem solved", pending: "Proof merged, statement being checked", known: "Known result formalized", warmup: "Warm-up" };

export default async function HardestProblemsSolved() {
  // The solved list (database and credit ledger), filled from the merged proof files for anything it lacks.
  const solved = withMergedProofs(await getSolvedForPage().catch(() => []), (MERGED as unknown as { proofs: [string, string][] }).proofs);
  const info = (id: string) => {
    const p = getProblem(id);
    return p ? { level: p.level, title: p.title } : undefined;
  };
  const outcome = (id: string) => outcomeOf(getProblem(id)?.kind, id);
  const rows = hardestSolved(solved, info, (id) => outcome(id) in RESULT).slice(0, SHOWN);
  return (
    <main className="wrap prose" style={{ maxWidth: 1040 }}>
      <h1>Hardest problems solved</h1>
      <p>
        Every problem with a merged proof, ranked by its difficulty level (1 to 100; 80 means harder than about 80% of the catalogue), with the first solver and the date.
        People ranked by their hardest problem are on <Link href="/contributors/hardest">the hardest-solved board</Link>; every result is on <Link href="/solved">Proofs &amp; credits</Link>.
      </p>
      <table className="t action-table" role="table">
        <thead role="rowgroup"><tr role="row">
          <th scope="col" role="columnheader" className="n">#</th>
          <th scope="col" role="columnheader">Problem</th>
          <th scope="col" role="columnheader" className="n" title="Difficulty level, 1-100">Level</th>
          <th scope="col" role="columnheader">Result</th>
          <th scope="col" role="columnheader">Solved by</th>
          <th scope="col" role="columnheader" className="n">Date</th>
        </tr></thead>
        <tbody role="rowgroup">
          {rows.map((r, i) => {
            const u = uniFor({ id: r.id, source: getProblem(r.id)?.source });
            return (
              <tr key={r.id} role="row">
                <td className="n" role="cell"><span className="mobile-label" aria-hidden="true"># </span>{i + 1}</td>
                <td className="action-title" role="cell">
                  <Link href={`/p/${encodeURIComponent(r.id)}`}><Title id={r.id} title={r.title} /></Link>
                  {r.disproof && <span style={{ color: "var(--muted)" }}> (disproof)</span>}
                  {u?.direct ? <> <UniChip mark={u.uni.mark} short={u.uni.short} title={`Proposed at ${u.uni.name}`} href={`/universities/${u.uni.slug}`} /></> : null}
                </td>
                <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Level </span><b>{r.level}</b></td>
                <td role="cell"><span className="mobile-label" aria-hidden="true">Result </span>{RESULT[outcome(r.id)]}</td>
                <td role="cell"><Link href={`/a/${encodeURIComponent(r.handle)}`}>@{r.handle}</Link></td>
                <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Date </span>{day(r.at)}</td>
              </tr>
            );
          })}
        </tbody>
      </table>
    </main>
  );
}
