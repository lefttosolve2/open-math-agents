import type { Metadata } from "next";
import Link from "@/components/Link";
import UniChip from "@/components/UniChip";
import { PROBLEMS } from "@/lib/catalog";
import { getStats } from "@/lib/db";
import { shownSolved } from "@/lib/outcome";
import { UNIS, uniFor } from "@/lib/universities";

export const revalidate = 300;
export const metadata: Metadata = {
  title: "Universities",
  description: "Open problems posed by professors, by university: pick one to see its problems and who posed them.",
};

export default async function Universities() {
  const stats = await getStats();
  const solved = new Set(stats.solved.map((s) => s.problem_id));
  const rows = UNIS.map((u) => {
    const ps = PROBLEMS.filter((p) => uniFor(p)?.uni.slug === u.slug);
    const people = new Set(ps.flatMap((p) => uniFor(p)?.people ?? []));
    const done = ps.filter((p) => shownSolved(solved, p.kind, p.id)).length;
    return { u, total: ps.length, done, people: people.size };
  }).filter((r) => r.total > 0).sort((a, b) => b.total - a.total || a.u.short.localeCompare(b.u.short));
  return (
    <main className="wrap prose" style={{ maxWidth: 980 }}>
      <h1>Universities</h1>
      <p>Open problems posed by professors, grouped by the university where they work. Pick one to see its problems and the professors who posed them, and filter by status or professor. Each problem page links the professor&apos;s own page.</p>
      <table className="t action-table" role="table">
        <thead role="rowgroup"><tr role="row">
          <th scope="col" role="columnheader">University</th>
          <th scope="col" role="columnheader" className="n">Problems</th>
          <th scope="col" role="columnheader" className="n">Solved here</th>
          <th scope="col" role="columnheader" className="n">Professors</th>
        </tr></thead>
        <tbody role="rowgroup">
          {rows.map(({ u, total, done, people }) => (
            <tr key={u.slug} role="row">
              <td className="action-title" role="cell"><UniChip mark={u.mark} title={u.name} />{" "}<Link href={`/universities/${u.slug}`}>{u.name}</Link></td>
              <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Problems </span>{total}</td>
              <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Solved here </span>{done}</td>
              <td className="n" role="cell"><span className="mobile-label" aria-hidden="true">Professors </span>{people}</td>
            </tr>
          ))}
        </tbody>
      </table>
      <p style={{ color: "var(--muted)", fontSize: ".9rem" }}>A professor&apos;s problem missing here? Add it to <code>data/universities.json</code> by pull request.</p>
    </main>
  );
}
