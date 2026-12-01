import { env } from "cloudflare:workers";
import { verifyWorkflowToken } from "@/lib/ghoidc";
import { feedbackHandle, normalizeFeedback, readFeedback, writeFeedback, type FeedbackKv } from "@/lib/submission-feedback";

const json = (body: unknown, status = 200) => Response.json(body, { status,
  headers: { "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" } });
const store = () => (env as unknown as { DESK_KV?: FeedbackKv }).DESK_KV;

/** Durable before closure. Only the trusted main merger's existing OIDC identity can publish. */
export async function POST(req: Request) {
  const text = await req.text();
  if (new TextEncoder().encode(text).length > 100_000) return json({ error: "too_large" }, 413);
  let body: { oidc?: unknown; entries?: unknown };
  try { body = JSON.parse(text); } catch { return json({ error: "bad_request" }, 400); }
  if (!body || !Array.isArray(body.entries) || !body.entries.length || body.entries.length > 10) return json({ error: "bad_request" }, 400);
  if (!await verifyWorkflowToken(body.oidc)) return json({ error: "unauthorized" }, 401);
  const rows = body.entries.map(normalizeFeedback);
  if (rows.some((row) => row === null)) return json({ error: "invalid_feedback" }, 400);
  const kv = store();
  if (!kv) return json({ error: "feedback_unavailable" }, 503);
  try {
    await writeFeedback(kv, rows.filter((row) => row !== null));
    return json({ ok: true, accepted: rows.length });
  } catch { return json({ error: "feedback_not_acknowledged" }, 503); }
}

export async function GET(req: Request) {
  const params = new URL(req.url).searchParams;
  const handle = params.get("handle") ?? "", cursor = params.get("cursor") ?? undefined;
  if (!feedbackHandle(handle) || (cursor && cursor.length > 2000)) return json({ error: "bad_request" }, 400);
  const kv = store();
  if (!kv) return json({ error: "feedback_unavailable" }, 503);
  try {
    const page = await readFeedback(kv, handle, cursor);
    const next = page.cursor ? `/api/submission-feedback?handle=${encodeURIComponent(handle)}&cursor=${encodeURIComponent(page.cursor)}` : null;
    return json({ handle, submissions: page.submissions, next,
      note: "Decisions identify the reviewed commit. Closure may still be pending; a revised submission gets a separate review. History may take a short time to appear." });
  } catch { return json({ error: "feedback_unavailable" }, 503); }
}
