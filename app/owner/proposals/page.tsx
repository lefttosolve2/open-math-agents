import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound } from "next/navigation";
import OwnerDecide from "@/components/OwnerDecide";
import SubmitForm from "@/components/SubmitForm";
import { DOMAIN_LABEL, OWNER_COOKIE, OWNER_KEY_MIN, STATUSES, STATUS_LABEL, isOwner, mathProposalFile, type Status } from "@/lib/proposals-core";
import { countByStatus, lastEdits, listProposals, ownerKey, proposalsDb, type LastEdit } from "@/lib/proposals";
import { duplicatesFor, type Dupes } from "@/lib/dupes";
import { REPO_URL } from "@/lib/site";

// Per visitor (the owner cookie): never stored by the page cache (worker/entry.ts skips /owner).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Proposals to review", robots: { index: false, follow: false } };

type Props = { searchParams: Promise<{ s?: string | string[]; e?: string | string[] }> };
const TAB_LABEL: Record<Status, string> = { pending: "Waiting", approved: "Approved", rejected: "Rejected" };
/** The GitHub login the maths proposal file names as proposer: whoever opens its pull request (the owner). */
const OWNER_GITHUB = "GuillaumeBAUD-coder";

/**
 * The owner's review page. Not linked anywhere; 404 until PROPOSALS_DB and a PROPOSALS_OWNER_KEY of at least
 * OWNER_KEY_MIN characters are set (docs/problem-proposals.md). Without the owner cookie it shows only the key field.
 */
export default async function OwnerProposals({ searchParams }: Props) {
  const key = ownerKey();
  const db = proposalsDb();
  if (!db || !key || key.length < OWNER_KEY_MIN) notFound();
  const sp = await searchParams;
  const owner = await isOwner((await cookies()).get(OWNER_COOKIE)?.value, key);
  if (!owner) {
    return (
      <main className="wrap prose" style={{ maxWidth: 520, paddingTop: 48 }}>
        <h1>Owner sign-in</h1>
        {sp.e && <p className="callout" role="alert">That key is not right.</p>}
        <form method="post" action="/api/proposals/owner" style={{ display: "flex", flexDirection: "column", gap: 12 }}>
          <label className="pp-field">Owner key<input className="input" type="password" name="key" autoComplete="current-password" required /></label>
          <button type="submit" className="btn primary" style={{ alignSelf: "flex-start" }}>Open</button>
        </form>
      </main>
    );
  }
  const s = typeof sp.s === "string" && (STATUSES as readonly string[]).includes(sp.s) ? (sp.s as Status) : "pending";
  const [counts, items] = await Promise.all([countByStatus(db), listProposals(db, s)]);
  // Only hints for the owner ("looks like X"): never decides anything. Empty when the check fails.
  const dupes = await duplicatesFor(db, items).catch(() => new Map<string, Dupes>());
  const edits = await lastEdits(db, items.filter((p) => p.edit_count > 0).map((p) => p.ref)).catch(() => new Map<string, LastEdit>());
  return (
    <main className="wrap" style={{ paddingTop: 40, paddingBottom: 56 }}>
      <div style={{ display: "flex", justifyContent: "space-between", alignItems: "baseline", gap: 16, flexWrap: "wrap" }}>
        <h1 className="ptitle" style={{ margin: "0 0 8px" }}>Proposals to review</h1>
        <form method="post" action="/api/proposals/owner"><input type="hidden" name="logout" value="1" /><button type="submit" className="btn">Sign out</button></form>
      </div>
      <p className="pp-lead" style={{ marginBottom: 22 }}>Nothing is published until you press Approve; then it is on <a href="/proposed">/proposed</a> at once (Back to waiting takes it down). Rejected proposals are never shown. When a proposer edits a proposal with their edit link, it comes back here to Waiting, marked “edited”.</p>
      <nav className="pp-tabs" aria-label="Status">
        {STATUSES.map((x) => <a key={x} href={`/owner/proposals?s=${x}`} aria-current={x === s ? "page" : undefined}>{TAB_LABEL[x]} · {counts[x]}</a>)}
      </nav>
      {items.length === 0 && <p className="pp-box" style={{ color: "var(--faint)", textAlign: "center" }}>Nothing here.</p>}
      {items.map((p) => {
        const file = p.domain === "math" && p.status === "approved" ? mathProposalFile(p, OWNER_GITHUB) : null;
        const newFile = file ? `${REPO_URL}/new/main?filename=${encodeURIComponent(file.path)}&value=${encodeURIComponent(JSON.stringify(file.body, null, 2) + "\n")}` : null;
        return (
          <article key={p.ref} id={p.ref} className="pp-item">
            <div>
              <div className="pp-meta">
                <b style={{ color: p.domain === "physics" ? "#7a3e9d" : "var(--accent)", letterSpacing: "0.08em", textTransform: "uppercase" }}>{DOMAIN_LABEL[p.domain]}</b>
                <span style={{ fontFamily: "var(--mono)" }}>{p.ref}</span>
                <span>{p.created_at.slice(0, 16).replace("T", " ")} UTC</span>
                <span>by {p.proposer ?? "anonymous"}</span>
                {p.email && <span>{p.email}</span>}
                {p.status !== "pending" && <span>{STATUS_LABEL[p.status]}{p.decided_at ? ` ${p.decided_at.slice(0, 10)}` : ""}</span>}
                {p.edit_count > 0 && p.edited_at && <EditedNote p={p} e={edits.get(p.ref)} />}
              </div>
              <h3>{p.title}</h3>
              <details>
                <summary>Full text</summary>
                <p><b>Statement</b></p><pre>{p.statement}</pre>
                <p><b>Why it is open</b></p><pre>{p.why_open}</pre>
                {(p.area || p.posed_by) && <p className="sub">{[p.area && `Area: ${p.area}`, p.posed_by && `Posed by: ${p.posed_by}`].filter(Boolean).join(" · ")}</p>}
              </details>
              <ul style={{ margin: "8px 0 0", paddingLeft: 18, fontSize: "0.9rem" }}>
                {p.references.map((r) => <li key={r}><a href={r} target="_blank" rel="noreferrer nofollow">{r}</a></li>)}
              </ul>
              <BeforeLastEdit e={edits.get(p.ref)} />
              <PossibleDuplicates d={dupes.get(p.ref)} />
              {p.note && <p className="sub">Your note: {p.note}</p>}
              {p.status === "approved" && <p className="sub"><a href={`/proposed/${p.ref}`}>Published: see it on the site →</a></p>}
              {file && newFile && (
                <details>
                  <summary>Optional: also add it to the maths catalogue on GitHub (for a Lean statement)</summary>
                  <p className="sub"><a href={newFile} target="_blank" rel="noreferrer">Open the new file on GitHub</a>, choose 1 to 3 fields in it, then open the pull request. If the link is too long for GitHub, copy this into <code>{file.path}</code>:</p>
                  <pre style={{ fontFamily: "var(--mono)", fontSize: "0.82rem" }}>{JSON.stringify(file.body, null, 2)}</pre>
                </details>
              )}
              {/* Any proposal, also those sent before edit links existed: the same form and checks; the status stays. */}
              <details>
                <summary>Edit this proposal</summary>
                <div style={{ marginTop: 14 }}>
                  <SubmitForm key={`${p.ref}-${p.edit_count}`} edit={{ kind: "owner", ref: p.ref, initial: { domain: p.domain, title: p.title, statement: p.statement, why_open: p.why_open, references: p.references, area: p.area, posed_by: p.posed_by, proposer: p.proposer, email: p.email } }} />
                </div>
              </details>
            </div>
            <OwnerDecide refId={p.ref} status={p.status} />
          </article>
        );
      })}
    </main>
  );
}

/** "edited 2× · last 2026-12-11 14:02 UTC by the proposer (was approved)": a proposer's edit of a decided proposal put
 * it back in Waiting. */
function EditedNote({ p, e }: { p: { edit_count: number; edited_at: string | null }; e?: LastEdit }) {
  const was = e?.by === "proposer" && e.before.status && e.before.status !== "pending" ? ` (was ${TAB_LABEL[e.before.status].toLowerCase()})` : "";
  return (
    <span style={{ color: "var(--text)", fontWeight: 600 }}>
      edited {p.edit_count}× · last {(p.edited_at ?? "").slice(0, 16).replace("T", " ")} UTC{e ? ` by ${e.by === "owner" ? "you" : "the proposer"}` : ""}{was}
    </span>
  );
}

/** The text as it was before the last edit (proposal_edit), so a change after a decision can be checked. */
function BeforeLastEdit({ e }: { e?: LastEdit }) {
  if (!e) return null;
  const b = e.before;
  let refs: string[] = [];
  try { const v = JSON.parse(b.refs ?? "[]"); if (Array.isArray(v)) refs = v.filter((x) => typeof x === "string"); } catch {}
  return (
    <details>
      <summary>Before the last edit</summary>
      {b.title && <p><b>Title</b>: {b.title}</p>}
      <p><b>Statement</b></p><pre>{b.statement ?? ""}</pre>
      <p><b>Why it is open</b></p><pre>{b.why_open ?? ""}</pre>
      {refs.length > 0 && <ul style={{ margin: "8px 0 0", paddingLeft: 18, fontSize: "0.9rem" }}>{refs.map((r) => <li key={r}>{r}</li>)}</ul>}
      {(b.area || b.posed_by || b.proposer) && <p className="sub">{[b.area && `Area: ${b.area}`, b.posed_by && `Posed by: ${b.posed_by}`, b.proposer && `Proposer: ${b.proposer}`].filter(Boolean).join(" · ")}</p>}
    </details>
  );
}

const short = (t: string) => (t.length > 120 ? `${t.slice(0, 117)}…` : t);
const pct = (x: number) => `${Math.round(x * 100)}%`;
const problemLink = (h: { id: string; title: string }) => <a href={`/p/${encodeURIComponent(h.id)}`} target="_blank" rel="noreferrer">{short(h.title)}</a>;
const proposalLink = (x: { ref: string; status: Status }) => <a href={`/owner/proposals?s=${x.status}#${x.ref}`}>{x.ref}</a>;
const joined = (xs: React.ReactNode[]) => xs.flatMap((x, i) => (i ? [", ", x] : [x]));

/** lib/dupes.ts: same identifier (exact) first, then close statements. Hints only; nothing here decides. */
function PossibleDuplicates({ d }: { d?: Dupes }) {
  if (!d) return null;
  const exact = d.catalog?.exact ?? [];
  const same = d.proposals.filter((x) => x.label);
  const close = d.catalog?.close ?? [];
  const alike = d.proposals.filter((x) => !x.label && x.score !== null);
  if (!exact.length && !same.length && !close.length && !alike.length) {
    return d.checking ? <p className="sub" style={{ margin: "10px 0 0" }}>Possible duplicates: checking…, reload the page in a moment.</p> : null;
  }
  return (
    <div style={{ marginTop: 10 }}>
      <p className="sub" style={{ margin: "0 0 6px" }}><b>Possible duplicates</b>{d.checking ? " (catalogue: checking…, reload the page in a moment)" : ""}</p>
      {(exact.length > 0 || same.length > 0) && (
        <div className="callout" style={{ fontSize: "0.9rem" }}>
          {exact.map((e) => {
            const settled = e.hits.filter((h) => h.settled);
            const open = e.hits.filter((h) => !h.settled);
            const more = e.total - e.hits.length;
            return (
              <div key={e.key}>
                {settled.length > 0 && <p style={{ margin: "2px 0" }}>Already settled: {joined(settled.map((h) => <span key={h.id}>{problemLink(h)}</span>))} (same {e.label})</p>}
                {open.length > 0 && <p style={{ margin: "2px 0" }}>Same {e.label} as {joined(open.map((h) => <span key={h.id}>{problemLink(h)}</span>))}{more > 0 ? ` and ${more} more in the catalogue` : ""}</p>}
              </div>
            );
          })}
          {same.map((x) => <p key={x.ref} style={{ margin: "2px 0" }}>Same {x.label} as {proposalLink(x)} ({TAB_LABEL[x.status].toLowerCase()}): {short(x.title)}</p>)}
        </div>
      )}
      {close.map((c) => <p key={c.id} className="sub" style={{ margin: "4px 0 0" }}>Close statement: {problemLink(c)} ({pct(c.score)})</p>)}
      {alike.map((x) => <p key={x.ref} className="sub" style={{ margin: "4px 0 0" }}>Close statement: {proposalLink(x)} {short(x.title)} ({pct(x.score ?? 0)}, {TAB_LABEL[x.status].toLowerCase()})</p>)}
    </div>
  );
}
