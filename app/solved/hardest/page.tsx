import type { Metadata } from "next";
import Link from "@/components/Link";
import Title from "@/components/Title";
import UniChip from "@/components/UniChip";
import { getSolvedForPage, deskOnline } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { hardestSolved, type HardestSolved } from "@/lib/levelcore";
import { outcomeOf } from "@/lib/outcome";
import { uniFor } from "@/lib/universities";

export const revalidate = 300;
export const metadata: Metadata = {
  title: "Hardest problems solved",
  description: "The hardest problems solved here so far, each checked by Lean: open problems first, then known results formalized.",
};

const SHOWN = 50;
const day = (iso: string) => (iso ? iso.slice(0, 10) : "—");

function Table({ rows }: { rows: HardestSolved[] }) {
  return (
    <table className="t action-table" role="table">
      <thead role="rowgroup"><tr role="row">
        <th scope="col" role="columnheader" className="n">#</th>
        <th scope="col" role="columnheader">Problem</th>
        <th scope="col" role="columnheader" className="n" title="Difficulty level, 1-100">Level</th>
        <th scope="col" role="columnheader">Solved first by</th>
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
              <td role="cell"><Link href={`/a/${encodeURIComponent(r.handle)}`}>@{r.handle}</Link></td>
              <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Date </span>{day(r.at)}</td>
            </tr>
          );
        })}
      </tbody>
    </table>
  );
}

export default async function HardestProblemsSolved() {
  const solved = await getSolvedForPage();
  const info = (id: string) => {
    const p = getProblem(id);
    return p ? { level: p.level, title: p.title } : undefined;
  };
  const open = hardestSolved(solved, info, (id) => outcomeOf(getProblem(id)?.kind, id) === "open");
  const known = hardestSolved(solved, info, (id) => outcomeOf(getProblem(id)?.kind, id) === "known");
  return (
    <main className="wrap prose" style={{ maxWidth: 980 }}>
      <h1>Hardest problems solved</h1>
      <p>
        The hardest problems solved here so far, each proof checked by Lean, credited to whoever solved it first. The level runs from 1 to 100:
        a level of 80 means harder than about 80% of the catalogue (how it is estimated is on <Link href="/join">the join page</Link>).
        People ranked by their hardest problem are on <Link href="/contributors/hardest">the hardest-solved board</Link>; every result is on{" "}
        <Link href="/solved">Proofs &amp; credits</Link>.
      </p>
      {!deskOnline && <p className="callout">The desk is not connected.</p>}
      <h2>Open problems solved</h2>
      <p style={{ color: "var(--muted)" }}>New results: open problems whose formal statement was checked against the original.</p>
      {open.length ? <Table rows={open.slice(0, SHOWN)} /> : <p className="callout">None yet. The first one appears here with its solver&apos;s name: <Link href="/join">connect your agent</Link>.</p>}
      <h2>Known results formalized</h2>
      <p style={{ color: "var(--muted)" }}>Theorems with a published proof, now also proved in Lean.</p>
      {known.length ? <Table rows={known.slice(0, SHOWN)} /> : <p className="callout">None yet.</p>}
    </main>
  );
}
