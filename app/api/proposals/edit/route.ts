import { NextResponse } from "next/server";
import { sameOrigin } from "@/lib/authcore";
import { clientIpOf } from "@/lib/deskthrottle";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { EDIT_RE, MAX_BODY, REF_RE, addressHash, validateEdit } from "@/lib/proposals-core";
import { editProposal, ipSalt, proposalForEditor, proposalsDb } from "@/lib/proposals";

/**
 * POST /api/proposals/edit { ref, t, title, statement, why_open, references, area, posed_by, proposer, license }: the
 * proposer's correction through the private edit link (/submit/<ref>/edit?t=<t>, components/SubmitForm.tsx). Same
 * guards and checks as a new proposal (same-origin, MAX_BODY, validateProposal, honeypot), at most
 * EDITS_PER_ADDRESS_PER_DAY per address and EDITS_PER_PROPOSAL_PER_DAY per proposal. The proposal goes back to waiting
 * (an accepted one leaves /proposed until the owner approves it again). Answers { ok, ref, key } (back to the status
 * link) or { error, errors? }.
 */
const out = (body: unknown, status = 200) => NextResponse.json(body, { status, headers: { "Cache-Control": "no-store" } });
const GONE = { error: "not_found", message: "This edit link is not valid. Ask the maintainer to correct your proposal." };

export async function POST(req: Request) {
  if (!SUBMIT_ENABLED) return out({ error: "not_found" }, 404);
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return out({ error: "forbidden" }, 403);
  const db = proposalsDb();
  if (!db) return out({ error: "not_set_up", message: "Proposals are not open yet. Please try again later." }, 503);
  const len = Number(req.headers.get("content-length") ?? "0");
  if (len > MAX_BODY) return out({ error: "too_large", message: "The proposal is too long." }, 413);
  let text: string;
  try { text = await req.text(); } catch { return out({ error: "bad_request" }, 400); }
  if (text.length > MAX_BODY) return out({ error: "too_large", message: "The proposal is too long." }, 413);
  let body: Record<string, unknown>;
  try { body = JSON.parse(text); } catch { return out({ error: "bad_request" }, 400); }
  if (!body || typeof body !== "object" || Array.isArray(body)) return out({ error: "bad_request" }, 400);

  const ref = String(body.ref ?? "");
  const token = String(body.t ?? "");
  if (!REF_RE.test(ref) || !EDIT_RE.test(token)) return out(GONE, 404);
  try {
    const cur = await proposalForEditor(db, ref, token);
    if (!cur) return out(GONE, 404);
    const v = validateEdit(body, cur.domain);
    // A bot that filled the hidden field gets a normal-looking answer, and nothing is changed.
    if (!v.ok && v.bot) return out({ ok: true, ref, key: cur.key });
    if (!v.ok) return out({ error: "invalid", errors: v.errors }, 400);
    const r = await editProposal(db, ref, v.value, { by: "proposer", token, ipHash: await addressHash(clientIpOf(req.headers), ipSalt()) });
    if (!r.ok) {
      if (r.error === "not_found") return out(GONE, 404);
      const message = r.error === "too_many_from_you"
        ? "You have made many changes today. Please wait a day before changing more."
        : "This proposal was changed many times today. Please wait a day before changing it again.";
      return out({ error: r.error, message }, 429);
    }
    return out({ ok: true, ref, key: r.key });
  } catch (e) {
    console.error("proposals: edit failed", e);
    return out({ error: "unavailable", message: "Nothing was changed. Please try again in a minute." }, 503);
  }
}
