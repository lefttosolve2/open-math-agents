import { NextResponse } from "next/server";
import { sameOrigin } from "@/lib/authcore";
import { MAX_BODY, REF_RE, isOwner, ownerCookieOf, validateProposal } from "@/lib/proposals-core";
import { editProposal, ownerKey, proposalsDb } from "@/lib/proposals";

/**
 * POST /api/proposals/owner-edit { ref, domain, title, statement, why_open, references, area, posed_by, proposer, email }:
 * the owner's correction of any proposal, from /owner/proposals only (the owner cookie and a same-origin request), for
 * example one sent before edit links existed. Same checks as a new proposal; the status does not change. Each edit is
 * kept in proposal_edit with the text before it.
 */
const out = (body: unknown, status = 200) => NextResponse.json(body, { status, headers: { "Cache-Control": "no-store" } });

export async function POST(req: Request) {
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return out({ error: "forbidden" }, 403);
  if (!(await isOwner(ownerCookieOf(req), ownerKey()))) return out({ error: "forbidden" }, 403);
  const db = proposalsDb();
  if (!db) return out({ error: "not_set_up" }, 503);
  let text: string;
  try { text = await req.text(); } catch { return out({ error: "bad_request" }, 400); }
  if (text.length > MAX_BODY) return out({ error: "too_large", message: "The proposal is too long." }, 413);
  let body: Record<string, unknown>;
  try { body = JSON.parse(text); } catch { return out({ error: "bad_request" }, 400); }
  if (!body || typeof body !== "object" || Array.isArray(body)) return out({ error: "bad_request" }, 400);
  const ref = String(body.ref ?? "");
  if (!REF_RE.test(ref)) return out({ error: "bad_request" }, 400);
  // The proposer accepted the licence when sending it; the honeypot is for the public form only.
  const v = validateProposal({ ...body, website: "", license: true });
  if (!v.ok) return out({ error: "invalid", errors: v.errors }, 400);
  try {
    const r = await editProposal(db, ref, v.value, { by: "owner" });
    return r.ok ? out({ ok: true, ref, status: r.status }) : out({ error: "not_found" }, 404);
  } catch (e) {
    console.error("proposals: owner edit failed", e);
    return out({ error: "unavailable", message: "Not saved. Try again." }, 503);
  }
}
