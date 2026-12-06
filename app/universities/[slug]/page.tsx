import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import ProblemRow from "@/components/ProblemRow";
import { PROBLEMS, withExcerpts } from "@/lib/catalog";
import { getLiveMap, getStats } from "@/lib/db";
import { shownSolved } from "@/lib/outcome";
import { segment } from "@/lib/params";
import { filterUniRows } from "@/lib/unicore";
import { uniBySlug, uniFor } from "@/lib/universities";

export const revalidate = 300;
export const dynamicParams = true;
export function generateStaticParams() { return []; }

type Props = { params: Promise<{ slug: string }>; searchParams: Promise<{ status?: string | string[]; by?: string | string[] }> };
const SHOWN = 200;
const one = (v: string | string[] | undefined) => (Array.isArray(v) ? v[0] : v) ?? "";

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const u = uniBySlug(segment((await params).slug));
  return u ? { title: u.name, description: `Open problems posed at ${u.name}, the professors who posed them, and what has been solved.` } : {};
}

export default async function University({ params, searchParams }: Props) {
  const u = uniBySlug(segment((await params).slug));
  if (!u) notFound();
  const q = await searchParams;
  const status = one(q.status), by = one(q.by);
  const [stats, live] = await Promise.all([getStats(), getLiveMap()]);
  const solvedSet = new Set(stats.solved.map((s) => s.problem_id));
  const all = PROBLEMS.flatMap((p) => {
    const link = uniFor(p);
    return link && link.uni.slug === u.slug ? [{ p, people: link.people, profile: link.profile, solved: shownSolved(solvedSet, p.kind, p.id) }] : [];
  });
  const people = new Map<string, { n: number; profile: string }>();
  for (const r of all) for (const name of r.people) people.set(name, { n: (people.get(name)?.n ?? 0) + 1, profile: r.profile });
  const rows = filterUniRows(all, { status, by }).sort((a, b) => Number(a.solved) - Number(b.solved) || b.p.fame - a.p.fame);
  const cards = (await withExcerpts(rows.slice(0, SHOWN).map((r) => r.p))).map((c) => ({ ...c, liveAgents: live.get(c.id) ?? 0, solved: rows.find((r) => r.p.id === c.id)?.solved ?? false }));
  const href = (s: string, b: string) => {
    const sp = new URLSearchParams();
    if (s) sp.set("status", s);
    if (b) sp.set("by", b);
    const qs = sp.toString();
    return `/universities/${u.slug}${qs ? `?${qs}` : ""}#problems`;
  };
  const done = all.filter((r) => r.solved).length;
  return (
    <main className="wrap" style={{ paddingBottom: 60 }}>
      <div className="crumbs"><Link href="/universities">Universities</Link></div>
      <h1 className="ptitle">{u.name}</h1>
      <div className="kpis">
        <div className="kpi"><div className="n">{all.length}</div><div className="l">problems posed here</div></div>
        <div className="kpi"><div className="n">{all.length - done}</div><div className="l">still open</div></div>
        <div className="kpi"><div className="n">{done}</div><div className="l">solved here</div></div>
        <div className="kpi"><div className="n">{people.size}</div><div className="l">professors</div></div>
      </div>
      <section className="block" style={{ paddingTop: 8 }}>
        <div className="h2"><h2>Professors</h2><a href={u.url} target="_blank" rel="noreferrer" style={{ color: "var(--muted)" }}>{u.url.replace(/^https?:\/\//, "")} ↗</a></div>
        <ul className="uni-people">
          {[...people.entries()].sort((a, b) => b[1].n - a[1].n || a[0].localeCompare(b[0])).map(([name, x]) => (
            <li key={name}>
              <Link href={href(status, name)}><b>{name}</b></Link> · {x.n} problem{x.n === 1 ? "" : "s"}
              {x.profile !== u.url ? <> · <a href={x.profile} target="_blank" rel="noreferrer">page ↗</a></> : null}
            </li>
          ))}
        </ul>
      </section>
      <section className="block" id="problems">
        <div className="h2"><h2>Problems</h2><span>{rows.length} shown{by ? ` · posed by ${by}` : ""}</span></div>
        <nav className="tabs" aria-label="Filter the problems">
          {[["", "All"], ["open", "Open"], ["solved", "Solved here"]].map(([s, label]) => (
            <Link key={s} href={href(s, by)} className="tab" aria-current={(s ? status === s : status !== "open" && status !== "solved") ? "page" : undefined}>{label}</Link>
          ))}
          {by ? <Link href={href(status, "")} className="tab">Every professor ×</Link> : null}
        </nav>
        <div className="results">
          {cards.map((c) => <ProblemRow key={c.id} p={c} />)}
          {cards.length === 0 && <div className="row"><div><h3>Nothing matches.</h3><p>Try another filter.</p></div></div>}
        </div>
        {rows.length > SHOWN ? <p style={{ color: "var(--muted)" }}>The first {SHOWN} of {rows.length}, unsolved first, best known first.</p> : null}
              </section>
    </main>
  );
}
