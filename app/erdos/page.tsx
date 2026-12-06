import type { Metadata } from "next";
import Link from "@/components/Link";
import UpChart from "@/components/UpChart";
import TRACKER from "@/data/erdos_tracker.json";
import { getSolvedForPage } from "@/lib/db";
import MERGED from "@/data/merged_proofs.json";
import { withMergedProofs } from "@/lib/levelcore";
import { getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { outcomeOfState, upSeries, prizeBands, tagProgress, siteSolves, nextMilestone, type ErdosRow } from "@/lib/erdoscore";

export const revalidate = 300;
export const metadata: Metadata = {
  title: "Erdős tracker",
  description: "Every Erdős problem: how many are solved, how many are left, and the latest solves.",
};

const fmt = (n: number) => n.toLocaleString("en-US");
const day = (iso: string) => (iso ? iso.slice(0, 10) : "—");
/** The day erdosproblems.com's status record started: earlier solves count on it. */
const RECORD_START = "2025-08-31";
const T = TRACKER as unknown as { source: string; commit: string; date: string; problems: ErdosRow[] };

export default async function ErdosTracker() {
  const rows = T.problems;
  const open = rows.filter((r) => outcomeOfState(r[1]) === "open");
  const solved = rows.filter((r) => outcomeOfState(r[1]) === "solved");
  // The solved list, filled from the merged proof files for anything it lacks (lib/levelcore.ts withMergedProofs).
  const records = withMergedProofs(await getSolvedForPage().catch(() => []), (MERGED as unknown as { proofs: [string, string][] }).proofs);
  // Solves here count once the statement is checked against the original (the site's rule for an open problem).
  const here = siteSolves(records, (id) => outcomeOf(getProblem(id)?.kind, id) === "open");
  const recentThere = [...solved].sort((a, b) => (a[2] < b[2] ? 1 : a[2] > b[2] ? -1 : b[0] - a[0])).slice(0, 8);
  const today = new Date().toISOString().slice(0, 10);
  const goal = nextMilestone(solved.length);
  const bar = (s: number, t: number) => <span className="erdos-bar" aria-hidden="true"><b style={{ width: `${t ? (100 * s) / t : 0}%` }} /></span>;
  return (
    <main className="wrap erdos">
      <section className="erdos-count">
        <div className="n">{fmt(open.length)}</div>
        <div className="l">Erdős problems still open, of {fmt(rows.length)}</div>
        <p>{fmt(solved.length)} solved on erdosproblems.com · {fmt(here.length)} solved here and checked by Lean. <Link href="/programs/Erd%C5%91s%20Problems">Take one →</Link></p>
        <div className="erdos-goal">
          <span className="erdos-bar wide" aria-hidden="true"><b style={{ width: `${(100 * solved.length) / Math.max(1, solved.length + open.length)}%` }} /></span>
          <span>{Math.round((100 * solved.length) / Math.max(1, solved.length + open.length))}% solved · next milestone: <b>{fmt(goal.at)} solved</b>, {fmt(goal.toGo)} to go</span>
        </div>
      </section>

      <section className="block erdos-chart">
        <div className="h2"><h2>Solved so far</h2><span>running totals, by day</span></div>
        <UpChart end={today} series={[
          { label: "erdosproblems.com", cls: "s1", points: upSeries(solved.map((r) => r[2]), RECORD_START) },
          { label: "solved here", cls: "s2", points: upSeries(here.map((s) => s.at)) },
        ]} />
        <p className="erdos-note">erdosproblems.com dates are each problem&apos;s last status update; 31 Aug 2025, when that record started, holds every earlier solve.</p>
      </section>

      <section className="block erdos-two">
        <div>
          <div className="h2"><h2>Latest solves here</h2></div>
          {here.length ? (
            <ol className="erdos-list">{here.slice(0, 8).map((s) => (
              <li key={s.n}><Link href={`/p/${encodeURIComponent(s.id)}`}>Erdős #{s.n}</Link> · <Link href={`/a/${encodeURIComponent(s.handle)}`}>@{s.handle}</Link> · {day(s.at)}</li>
            ))}</ol>
          ) : <p>Take one from the <Link href="/programs/Erd%C5%91s%20Problems">Erdős list</Link>; each solve shows here with its solver.</p>}
        </div>
        <div>
          <div className="h2"><h2>Latest on erdosproblems.com</h2></div>
          <ol className="erdos-list">{recentThere.map((r) => (
            <li key={r[0]}><a href={`https://www.erdosproblems.com/${r[0]}`} target="_blank" rel="noreferrer">Erdős #{r[0]}</a> · {r[1]} · {day(r[2])}</li>
          ))}</ol>
        </div>
      </section>

      <section className="block erdos-two">
        <div>
          <div className="h2"><h2>By prize</h2></div>
          <table className="t"><tbody>{prizeBands(rows).map((b) => (
            <tr key={b.band}><td>{b.band}</td><td className="n">{fmt(b.solved)} of {fmt(b.total)}</td><td>{bar(b.solved, b.total)}</td></tr>
          ))}</tbody></table>
        </div>
        <div>
          <div className="h2"><h2>By topic</h2></div>
          <table className="t"><tbody>{tagProgress(rows).map((g) => (
            <tr key={g.tag}><td>{g.tag}</td><td className="n">{fmt(g.solved)} of {fmt(g.total)}</td><td>{bar(g.solved, g.total)}</td></tr>
          ))}</tbody></table>
        </div>
      </section>

      <p className="erdos-src">
        Sources: erdosproblems.com status record ({T.source}, commit {T.commit.slice(0, 10)}, {T.date}; refresh with <code>scripts/build_erdos_tracker.py</code>) and the solves recorded on this site (live).
        Proved, disproved and solved count as solved; independent and undecidable count as neither.
      </p>
    </main>
  );
}
