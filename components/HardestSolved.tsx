import Link from "@/components/Link";
import Title from "@/components/Title";
import UniChip from "@/components/UniChip";
import MERGED from "@/data/merged_proofs.json";
import { getProblem } from "@/lib/catalog";
import { hardestBy, type HardestSolved, type SolvedLike } from "@/lib/levelcore";
import { outcomeOf, type Outcome } from "@/lib/outcome";
import { uniFor } from "@/lib/universities";

const RESULT: Partial<Record<Outcome, string>> = { open: "Open problem solved", pending: "Proof merged, statement being checked", known: "Known result formalized", warmup: "Warm-up" };
const outcome = (id: string) => outcomeOf(getProblem(id)?.kind, id);
const day = (iso: string) => (iso ? iso.slice(0, 10) : "—");

/** One person's hardest solved problems, ranked by level (lib/levelcore.ts hardestBy): the solved list, filled from the
 * merged proof files (data/merged_proofs.json) credited to them; checked results and proofs awaiting the statement check. */
export function hardestOf(handle: string, records: SolvedLike[]): HardestSolved[] {
  return hardestBy(handle, records, (MERGED as unknown as { proofs: [string, string][] }).proofs, (id) => {
    const p = getProblem(id);
    return p ? { level: p.level, title: p.title } : undefined;
  }, (id) => outcome(id) in RESULT);
}

/** The table on the profile (top rows) and on /a/<handle>/hardest (all rows): rank, result, problem, level, date. */
export default function HardestTable({ rows }: { rows: HardestSolved[] }) {
  return (
    <table className="t action-table" role="table">
      <thead role="rowgroup"><tr role="row">
        <th scope="col" role="columnheader" className="n">#</th>
        <th scope="col" role="columnheader">Result</th>
        <th scope="col" role="columnheader">Problem</th>
        <th scope="col" role="columnheader" className="n" title="Difficulty level, 1-100">Level</th>
        <th scope="col" role="columnheader" className="n">Date</th>
      </tr></thead>
      <tbody role="rowgroup">
        {rows.map((r, i) => {
          const u = uniFor({ id: r.id, source: getProblem(r.id)?.source });
          return (
            <tr key={r.id} role="row">
              <td className="n" role="cell"><span className="mobile-label" aria-hidden="true"># </span>{i + 1}</td>
              <td role="cell"><span className="mobile-label" aria-hidden="true">Result </span>{RESULT[outcome(r.id)]}</td>
              <td className="action-title" role="cell">
                <Link href={`/p/${encodeURIComponent(r.id)}`}><Title id={r.id} title={r.title} /></Link>
                {r.disproof && <span style={{ color: "var(--muted)" }}> (disproof)</span>}
                {u?.direct ? <> <UniChip mark={u.uni.mark} short={u.uni.short} title={`Proposed at ${u.uni.name}`} href={`/universities/${u.uni.slug}`} /></> : null}
              </td>
              <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Level </span><b>{r.level}</b></td>
              <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Date </span>{day(r.at)}</td>
            </tr>
          );
        })}
      </tbody>
    </table>
  );
}
