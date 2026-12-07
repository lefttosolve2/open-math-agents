"use client";
import { useMemo, useState } from "react";
import Link from "@/components/Link";

/** One row of the chemistry listing, prepared on the server (plain-text title and excerpt). */
export type ChemistryRow = {
  id: string;
  title: string;
  /** lowercase text the search box matches: title, statement, field, tags */
  haystack: string;
  excerpt: string;
  field: string;
  confidence: "high" | "medium";
  year: number | null;
};

/** The chemistry catalogue, in the visual language of the physics and mathematics searches (components/PhysicsList.tsx:
 * the same searchbar, tabs, count line and rows, with the same CSS classes). The field takes the place of the physics
 * contract tabs. Filtering is local: the whole catalogue ships with the page. */
export default function ChemistryList({ rows, fields }: { rows: ChemistryRow[]; fields: string[] }) {
  const [q, setQ] = useState("");
  const [field, setField] = useState("all");
  const [confidence, setConfidence] = useState("any");
  const shown = useMemo(() => {
    const words = q.toLowerCase().split(/\s+/).filter(Boolean).slice(0, 8);
    return rows.filter((r) => (field === "all" || r.field === field) && (confidence === "any" || r.confidence === confidence) &&
      words.every((w) => r.haystack.includes(w)));
  }, [rows, q, field, confidence]);
  const used = fields.filter((f) => rows.some((r) => r.field === f));
  const perField = (f: string) => rows.filter((r) => r.field === f).length;

  return (
    <div>
      <div className="searchbar phys-search">
        <input className="input q" type="search" placeholder="Search: Wiener index, Randić index, Sombor, regular graphs, trees…"
          value={q} onChange={(e) => setQ(e.target.value)} aria-label="Search chemistry problems" />
        <select className="select" value={field} onChange={(e) => setField(e.target.value)} aria-label="Field">
          <option value="all">All fields</option>
          {used.map((f) => <option key={f} value={f}>{f}</option>)}
        </select>
        <select className="select" value={confidence} onChange={(e) => setConfidence(e.target.value)} aria-label="Confidence that it is open">
          <option value="any">Any confidence</option>
          <option value="high">Checked open, high confidence</option>
          <option value="medium">Checked open, medium confidence</option>
        </select>
      </div>
      <div className="tabs" role="group" aria-label="Field">
        {used.map((f) => {
          const n = perField(f);
          return (
            <button key={f} type="button" className="tab" aria-pressed={field === f} onClick={() => setField(f)}>
              {f}{n ? ` · ${n.toLocaleString("en-US")}` : ""}
            </button>
          );
        })}
        <button type="button" className="tab" aria-pressed={field === "all"} onClick={() => setField("all")}>Everything</button>
      </div>
      <div className="count" aria-live="polite">{`${shown.length.toLocaleString("en-US")} result${shown.length === 1 ? "" : "s"}`}</div>
      <div className="results">
        {shown.map((r) => (
          <Link key={r.id} className="row phys-row" href={`/chemistry/p/${encodeURIComponent(r.id)}`}>
            <div>
              <h3>{r.title}</h3>
              <p>{r.excerpt}</p>
              <div className="meta">
                <span className="badge open" title="A Lean proof settles it">Lean proof</span>
                <span className="badge">{r.field}</span>
              </div>
            </div>
            <div className="side">
              {r.year ? <span className="badge">Posed {r.year}</span> : null}
            </div>
          </Link>
        ))}
        {rows.length === 0 ? (
          <div className="row"><div><h3>No chemistry problem yet.</h3><p>Meanwhile, the mathematics catalogue is open: <Link href="/#problems">browse problems →</Link></p></div></div>
        ) : shown.length === 0 ? (
          <div className="row"><div><h3>Nothing matches.</h3><p>Try fewer words or another filter. <button type="button" className="linkbtn" onClick={() => { setQ(""); setField("all"); setConfidence("any"); }}>Clear the filters</button></p></div></div>
        ) : null}
      </div>
    </div>
  );
}
