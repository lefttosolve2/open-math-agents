import type { Metadata } from "next";
import { notFound } from "next/navigation";
import SubmitForm from "@/components/SubmitForm";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { EDIT_RE, REF_RE } from "@/lib/proposals-core";
import { proposalForEditor, proposalsDb } from "@/lib/proposals";

// Per proposal and per token: never stored by the page cache (worker/entry.ts skips /submit). The token is in the
// address: no Referer leaves this page.
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Edit your proposal", robots: { index: false, follow: false }, referrer: "no-referrer" };

type Props = { params: Promise<{ ref: string }>; searchParams: Promise<{ t?: string | string[] }> };

/** The proposer's private edit link, /submit/P-0142/edit?t=<token>: the same form, filled with the proposal. */
export default async function EditProposal({ params, searchParams }: Props) {
  if (!SUBMIT_ENABLED) notFound();
  const ref = decodeURIComponent((await params).ref);
  const t = (await searchParams).t;
  const token = typeof t === "string" ? t : "";
  const db = proposalsDb();
  if (!db || !REF_RE.test(ref) || !EDIT_RE.test(token)) notFound();
  const p = await proposalForEditor(db, ref, token);
  if (!p) notFound();
  const notice = p.status === "approved"
    ? "This problem is already accepted. If you save changes, it leaves the public list until the maintainer accepts the new text."
    : p.status === "rejected"
      ? "This problem was not accepted. If you save changes, the maintainer reads it again."
      : undefined;
  const initial = { domain: p.domain, title: p.title, statement: p.statement, why_open: p.why_open, references: p.references, area: p.area, posed_by: p.posed_by, proposer: p.proposer };
  return (
    <main className="wrap pp">
      <SubmitForm edit={{ kind: "proposer", ref: p.ref, token, initial, notice }} />
      <aside className="pp-aside">
        <div className="pp-box grey">
          <h2>What happens next</h2>
          <ol>
            <li><b>Your changes replace the text</b> of <span style={{ fontFamily: "var(--mono)", whiteSpace: "nowrap" }}>{p.ref}</span> at once.</li>
            <li><b>The maintainer reads it again.</b> Nothing new goes on the site before that.</li>
            <li><b>Keep this page&apos;s link private.</b> Anyone with it can change your proposal.</li>
          </ol>
        </div>
        <div className="pp-box">
          <p style={{ margin: 0 }}><a href={`/submit/${p.ref}?k=${p.key}`}>See the status of your proposal →</a></p>
          <p className="sub" style={{ margin: "10px 0 0" }}>The field and the email can be changed by the maintainer only.</p>
        </div>
      </aside>
    </main>
  );
}
