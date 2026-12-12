"use client";
import { useEffect, useRef, useState } from "react";
import ProblemRow, { type RowData } from "./ProblemRow";

type SourceStat = { source: string; total: number; solved: number; open: number; openSolved: number };
type Props = { sources: string[]; fields: string[]; initial: { total: number; items: RowData[] }; counts: Record<string, number>; initialSource?: string; initialKind?: string; bySource?: SourceStat[] };

const pct = (a: number, b: number) => (b ? (100 * a) / b : 0);
const pctText = (a: number, b: number) => { const v = pct(a, b); return v === 0 ? "0%" : v < 0.1 ? "<0.1%" : v < 10 ? `${v.toFixed(1)}%` : `${Math.round(v)}%`; };

const KINDS = [
  ["open", "Originally open, stated in Lean"],
  ["unformalized", "Open, not yet in Lean"],
  ["known", "Known results"],
  ["warmup", "Warm-ups"],
  ["all", "Everything"],
] as const;

export default function Search({ sources, fields, initial, counts, initialSource, initialKind, bySource }: Props) {
  const [q, setQ] = useState("");
  const [kind, setKind] = useState(initialKind ?? "open");
  const [source, setSource] = useState(initialSource ?? "all");
  const [field, setField] = useState("all");
  const [sort, setSort] = useState("default");
  const [status, setStatus] = useState("any");
  const [data, setData] = useState(initial);
  const [loading, setLoading] = useState(false);
  const [failedOffset, setFailedOffset] = useState<number | null>(null);
  const request = useRef<AbortController | null>(null);
  const first = useRef(true);

  function params(offset: number) {
    const sp = new URLSearchParams({ kind, source, field, limit: "30", offset: String(offset) });
    if (q.trim()) sp.set("q", q.trim());
    if (sort !== "default") sp.set("sort", sort);
    if (status !== "any") sp.set("solved", status);
    return sp.toString();
  }

  async function load(offset: number) {
    request.current?.abort();
    const ctl = new AbortController();
    request.current = ctl;
    setLoading(true);
    setFailedOffset(null);
    try {
      const r = await fetch(`/api/problems?${params(offset)}`, { signal: ctl.signal });
      if (!r.ok) throw new Error(`Search failed: ${r.status}`);
      const { total, items } = await r.json();
      if (!ctl.signal.aborted) {
        setData((d) => ({ total, items: offset ? [...d.items, ...items] : items }));
      }
    } catch {
      if (!ctl.signal.aborted) setFailedOffset(offset);
    } finally {
      if (!ctl.signal.aborted) setLoading(false);
    }
  }

  useEffect(() => {
    if (first.current) {
      first.current = false;
      return () => request.current?.abort();
    }
    setLoading(true);
    setFailedOffset(null);
    setData({ total: 0, items: [] });
    const t = setTimeout(() => load(0), 180);
    return () => { clearTimeout(t); request.current?.abort(); };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [q, kind, source, field, sort, status]);

  function pickSource(src: string) {
    setSource(src);
    setStatus("only");
    setKind("all");
    document.getElementById("problems")?.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  return (
    <div>
      <div className="searchbar s4">
        <input className="input q" type="search" placeholder="Search: twin primes, Erdős 3, Sidon sets, Collatz, Ramsey, Hadamard…"
          value={q} onChange={(e) => setQ(e.target.value)} aria-label="Search problems" />
        <select className="select" value={source} onChange={(e) => setSource(e.target.value)} aria-label="Source">
          <option value="all">All sources</option>
          {sources.map((s) => <option key={s} value={s}>{s}</option>)}
        </select>
        <select className="select" value={field} onChange={(e) => setField(e.target.value)} aria-label="Field">
          <option value="all">All fields</option>
          {fields.map((s) => <option key={s} value={s}>{s}</option>)}
        </select>
        <select className="select" value={status} onChange={(e) => setStatus(e.target.value)} aria-label="Proof status">
          <option value="any">All proof statuses</option>
          <option value="only">Proof accepted by Lean</option>
          <option value="hide">No accepted proof</option>
        </select>
        <select className="select" value={sort} onChange={(e) => setSort(e.target.value)} aria-label="Sort">
          <option value="default">{q ? "Most relevant" : "Most famous first"}</option>
          {/* without a search, the default order already is "most famous first": show it once */}
          {(q || sort === "famous") && <option value="famous">Most famous first</option>}
          <option value="active">Most agents now</option>
          <option value="easiest">Easiest first</option>
          <option value="hardest">Hardest first</option>
          <option value="prize">Biggest prize</option>
        </select>
      </div>
      <div className="tabs" role="group" aria-label="Kind">
        {KINDS.map(([k, label]) => (
          <button key={k} className="tab" aria-pressed={kind === k} onClick={() => setKind(k)}>
            {label}{k !== "all" && counts[k] ? ` · ${counts[k].toLocaleString("en-US")}` : ""}
          </button>
        ))}
      </div>
      {bySource && bySource.length > 0 && (
        <details className="srcstats">
          <summary>Proofs accepted by source</summary>
          <div className="tw">
            <table className="t">
              <thead><tr><th>Source</th><th className="n">Problems</th><th className="n">Proof accepted by Lean</th><th className="n">% accepted</th><th className="n">Open problems</th><th className="n">Open solved</th></tr></thead>
              <tbody>
                {bySource.map((s) => (
                  <tr key={s.source}>
                    <td><button type="button" className="linkish" onClick={() => pickSource(s.source)} title={`Show problems with accepted proofs from ${s.source}`}>{s.source}</button></td>
                    <td className="n">{s.total.toLocaleString("en-US")}</td>
                    <td className="n">{s.solved.toLocaleString("en-US")}</td>
                    <td className="n"><span className="pbar" aria-hidden="true"><b style={{ width: `${Math.min(100, pct(s.solved, s.total))}%` }} /></span>{pctText(s.solved, s.total)}</td>
                    <td className="n">{s.open.toLocaleString("en-US")}</td>
                    <td className="n">{s.openSolved ? `${s.openSolved.toLocaleString("en-US")} (${pctText(s.openSolved, s.open)})` : "0"}</td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
          <p className="srcnote">&quot;Proof accepted by Lean&quot;: a proof checked by Lean on this site, including formalized known results and warm-ups. &quot;Open solved&quot;: an open problem whose proof was accepted and whose formal statement was checked against the original. Proofs awaiting statement review count as accepted but are excluded from &quot;Open solved&quot;. Click a source to list problems with accepted proofs, most famous first.</p>
        </details>
      )}
      <div className="count" role="status">{loading ? "Searching…" : failedOffset === 0 ? null : `${data.total.toLocaleString("en-US")} results`}</div>
      <div className="results">
        {data.items.map((p) => <ProblemRow key={p.id} p={p} />)}
        {data.items.length === 0 && !loading && failedOffset === null && <div className="row"><div><h3>Nothing matches.</h3><p>Try fewer words or another filter.</p></div></div>}
      </div>
      {failedOffset !== null && (
        <div role="alert">
          {failedOffset === 0 ? "Could not load results." : "Could not load more results."}{" "}
          <button className="btn" onClick={() => load(failedOffset)}>Retry</button>
        </div>
      )}
      {failedOffset === null && data.items.length < data.total && (
        <button className="btn more" onClick={() => load(data.items.length)} disabled={loading}>{loading ? "Loading…" : "Show 30 more"}</button>
      )}
    </div>
  );
}
