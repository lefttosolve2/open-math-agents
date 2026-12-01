import { batchHandle, batchPage, batchRun, parseReceipt, saveReceipt } from "@/lib/batch-receipts";
import { verifyWorkflowToken } from "@/lib/ghoidc";
import { pendingKv } from "@/lib/pendingprs";

export async function POST(req: Request) {
  const auth = req.headers.get("Authorization") ?? "";
  const run = auth.startsWith("Bearer ") && batchRun(await verifyWorkflowToken(auth.slice(7)));
  if (!run) return Response.json({ error: "unauthorized" }, { status: 401 });
  const limit = 512_000;
  if (Number(req.headers.get("content-length")) > limit) return Response.json({ error: "bad_size" }, { status: 413 });
  const reader = req.body?.getReader();
  if (!reader) return Response.json({ error: "bad_receipt" }, { status: 400 });
  const decoder = new TextDecoder();
  let bytes = 0, text = "";
  for (;;) {
    const { value, done } = await reader.read();
    if (done) break;
    bytes += value.byteLength;
    if (bytes > limit) {
      await reader.cancel();
      return Response.json({ error: "bad_size" }, { status: 413 });
    }
    text += decoder.decode(value, { stream: true });
  }
  let raw: unknown;
  try { raw = JSON.parse(text + decoder.decode()); }
  catch { return Response.json({ error: "bad_receipt" }, { status: 400 }); }
  const entry = parseReceipt(raw, run, Date.now());
  if (!entry) return Response.json({ error: "bad_receipt" }, { status: 400 });
  const kv = pendingKv();
  if (!kv) return Response.json({ error: "kv_unavailable" }, { status: 503 });
  await saveReceipt(kv, entry);
  return Response.json({ ok: true });
}

export async function GET(req: Request) {
  const params = new URL(req.url).searchParams, handle = params.get("handle") ?? "", cursor = params.get("cursor");
  if (!batchHandle.test(handle) || (cursor !== null && (!cursor.length || cursor.length > 2048))) {
    return Response.json({ error: "bad_request" }, { status: 400 });
  }
  const kv = pendingKv();
  if (!kv) return Response.json({ error: "kv_unavailable" }, { status: 503 });
  const page = await batchPage(kv, handle, 8, cursor ?? undefined);
  return Response.json(page, { headers: { "Cache-Control": "public, s-maxage=60", "Access-Control-Allow-Origin": "*" } });
}
