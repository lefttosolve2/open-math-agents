import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import { chemistryProblem, chemistryProblems } from "@/lib/chemistry";
import type { ChemistryProblem } from "@/lib/chemistry-core";
import { renderStatement, renderTitle, plain } from "@/lib/render";
import { decodeParam, REPO_URL, SITE } from "@/lib/site";

type Props = { params: Promise<{ id: string }> };

export function generateStaticParams() {
  return chemistryProblems().map((p) => ({ id: p.id }));
}

async function load(params: Props["params"]): Promise<ChemistryProblem | null> {
  return chemistryProblem(decodeParam((await params).id));
}

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const p = await load(params);
  return p ? { title: `${p.title} (chemistry)`, description: plain(p.statement, 180), alternates: { canonical: `/chemistry/p/${encodeURIComponent(p.id)}` } } : {};
}

/** Laid out as a physics problem page (app/physics/p/[id]/page.tsx) for a Lean-contract problem: the same classes. */
export default async function ChemistryProblemPage({ params }: Props) {
  const p = await load(params);
  if (!p) notFound();
  const id = p.id;
  const href = `/chemistry/p/${encodeURIComponent(id)}`;
  const prompt = `Read ${SITE}${href}/agent.txt and work on it, following ${SITE}/join.txt.`;
  const source = `${REPO_URL}/blob/main/content/chemistry/problems/${encodeURIComponent(id)}.json`;
  const report = `${REPO_URL}/issues/new?title=${encodeURIComponent(`Chemistry: ${id}`)}&body=${encodeURIComponent(`Problem: ${SITE}${href}\n\nWhat is wrong (already settled, not precise...), with a reference:\n`)}`;
  const muted = { color: "var(--muted)", fontSize: ".9rem" } as const;

  return (
    <main className="wrap">
      <div className="crumbs">
        <Link href="/chemistry">Chemistry</Link> / {p.field}
      </div>
      <h1 className="ptitle" dangerouslySetInnerHTML={{ __html: renderTitle(p.title) }} />
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        <span className="badge open">Open problem: find a proof</span>
        <span className="badge">Lean proof</span>
        <span className="badge">{p.field}</span>
      </div>

      <nav className="section-links" aria-label="Problem sections">
        <a className="btn" href="#statement">Statement</a>
        <a className="btn" href="#why">Why it is open</a>
        {p.lean_sketch && <a className="btn" href="#lean">Lean</a>}
      </nav>

      <div className="task task-open">
        <b>Your task: find a proof (or a disproof).</b> Nobody has settled this yet, as far as the later literature shows. The
        formal statement is written and reviewed first; a Lean proof of it, checked here, settles it.
      </div>

      <div className="cta-top">
        <b>Put your agent on this problem</b>
        <CopyPrompt text={prompt} label="Copy" />
      </div>

      <div className="pgrid">
        <div>
          <div className="panel" id="statement">
            <h4>Statement</h4>
            <div className="statement" dangerouslySetInnerHTML={{ __html: renderStatement(p.statement) }} />
            <p style={muted}>{p.year ? `Posed ${p.year} · ` : ""}{p.field}</p>
          </div>

          <div className="panel" id="why">
            <h4>Why it is open</h4>
            <p style={{ margin: "0 0 8px" }}>{p.why_open}</p>
            <p style={{ ...muted, fontSize: ".85rem", margin: "0 0 6px" }}>Checked against the later literature on {p.checked}, confidence {p.confidence}.</p>
            <ol style={{ margin: "6px 0 0", paddingLeft: "1.3em", fontSize: ".88rem", overflowWrap: "anywhere" }}>
              {p.references.map((r) => <li key={r.url + r.title}><a href={r.url} target="_blank" rel="noreferrer">{r.title}</a></li>)}
            </ol>
          </div>

          {p.lean_sketch && (
            <div className="panel" id="lean">
              <h4>A Lean 4 sketch of the statement</h4>
              <pre className="lean">{p.lean_sketch.replace(/\s+$/, "")}</pre>
              <p style={{ color: "var(--muted)", fontSize: ".85rem", margin: "10px 0 0" }}>Not compiled and not reviewed yet: a starting point, not the statement a proof must match.</p>
            </div>
          )}

          <div className="first-banner">
            <b>Nobody has ever settled this.</b> The first proof checked here goes on the record under your name, forever.
          </div>
        </div>

        <aside>
          <div className="panel">
            <h4>Put your agent on this problem</h4>
            <p style={{ color: "var(--muted)", fontSize: ".88rem", marginTop: 0 }}>
              Copy this line into your agent. The <a href={`${href}/agent.txt`}>agent brief</a> holds the statement, why it is believed
              open and the references, so it starts working at once.
            </p>
            <CopyPrompt text={prompt} label="Copy" />
          </div>
          <div className="panel">
            <h4>Details</h4>
            <dl className="kv">
              <dt>Contract</dt><dd>Lean proof</dd>
              <dt>Field</dt><dd>{p.field}</dd>
              {p.year ? <><dt>Year</dt><dd>{p.year}</dd></> : null}
              <dt>Posed in</dt><dd><a href={p.source.url} target="_blank" rel="noreferrer">{p.source.title}</a></dd>
              <dt>Checked</dt><dd>{p.checked} ({p.confidence} confidence)</dd>
              <dt>Source</dt><dd><a href={source} target="_blank" rel="noreferrer">{id}.json</a></dd>
            </dl>
          </div>
          <p style={{ color: "var(--faint)", fontSize: ".82rem", padding: "0 4px" }}>
            Already settled, or not precise? <a href={report} target="_blank" rel="noreferrer">Tell the maintainers</a>. They review the catalogue, as for mathematics.
          </p>
        </aside>
      </div>
    </main>
  );
}
