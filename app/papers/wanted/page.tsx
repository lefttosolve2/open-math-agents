import Link from "@/components/Link";
import MathTitle from "@/components/MathTitle";
import WriteupActions from "@/components/WriteupActions";
import { writeupsWanted } from "@/lib/writeups";

export const metadata = { title: "Write-ups wanted", description: "Every machine-checked, review-confirmed result still waiting for a human exposition." };

const PAGE_SIZE = 40;
type Props = { searchParams: Promise<{ q?: string | string[]; page?: string | string[] }> };

function searchable(s: string) {
  return s.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase();
}

export default async function Wanted({ searchParams }: Props) {
  const { q, page } = await searchParams;
  const query = typeof q === "string" ? q.trim() : "";
  const term = searchable(query);
  const all = writeupsWanted();
  const matches = term ? all.filter(({ problem }) =>
    [problem.title, problem.id, problem.source].some((value) => searchable(value).includes(term))
  ) : all;
  const pages = Math.max(1, Math.ceil(matches.length / PAGE_SIZE));
  const current = typeof page === "string" && /^[1-9]\d*$/.test(page) ? Math.min(Number(page), pages) : 1;
  const start = (current - 1) * PAGE_SIZE;
  const visible = matches.slice(start, start + PAGE_SIZE);

  function pageUrl(n: number) {
    const params = new URLSearchParams();
    if (query) params.set("q", query);
    if (n > 1) params.set("page", String(n));
    return params.size ? `/papers/wanted?${params}` : "/papers/wanted";
  }
  return (
    <main className="wrap prose" style={{ maxWidth: 1000 }}>
      <div className="crumbs"><Link href="/papers">Papers</Link></div>
      <h1>Write-ups wanted</h1>
      <p>
        {all.filter((w) => !w.paper).length} results proved in Lean and confirmed by statement review, still without a paper, most notable first.
        Look for an open draft before volunteering. The volunteer issue is where you can coordinate with the solver and other writers.{" "}
        <Link href="/papers/how">How write-ups are made</Link>.
      </p>
      <form action="/papers/wanted" method="get" role="search">
        <label htmlFor="wanted-q">Search by title, problem ID or source</label>
        <div className="list-pagination">
          <input key={query} id="wanted-q" className="input" style={{ flex: "1 1 15rem", minWidth: 0 }} type="search" name="q" defaultValue={query} />
          <button className="btn" type="submit">Search</button>
          {query && <Link href="/papers/wanted">Clear search</Link>}
        </div>
      </form>
      {visible.length === 0 ? <p>No matching results.</p> : <>
        <p className="count">Showing {start + 1}–{start + visible.length} of {matches.length} results</p>
        <table className="t action-table" role="table">
          <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader">Result</th><th scope="col" role="columnheader">Source</th><th scope="col" role="columnheader">Review note</th><th scope="col" role="columnheader">Links</th></tr></thead>
          <tbody role="rowgroup">
            {visible.map((w) => (
              <tr role="row" key={w.problem.id}>
                <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(w.problem.id)}`}><MathTitle text={w.problem.title} /></Link></td>
                <td role="cell">{w.problem.source}</td>
                <td role="cell" style={{ color: "var(--muted)", fontSize: ".85rem" }}>{w.note}</td>
                <td role="cell" className="action-links">
                  <a href={w.proofUrl} target="_blank" rel="noreferrer">proof</a>
                  {w.paper ? <Link href={`/papers/${w.paper}`}>paper</Link> : <WriteupActions id={w.problem.id} volunteerUrl={w.volunteerUrl} />}
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </>}
      {pages > 1 && <nav className="list-pagination" aria-label="Write-up pages">
        {current > 1 && <Link className="btn" href={pageUrl(current - 1)}>Previous</Link>}
        <span>Page {current} of {pages}</span>
        {current < pages && <Link className="btn" href={pageUrl(current + 1)}>Next</Link>}
      </nav>}
    </main>
  );
}
