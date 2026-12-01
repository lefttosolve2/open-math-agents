import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";


const repo = "lefttosolve2/open-math-agents";
const claims = { repository: repo, workflow_ref: repo + "/.github/workflows/batch-pr.yml@refs/heads/main", run_id: "22", run_attempt: "2" };
const head = "a".repeat(40);
const at = new Date().toISOString();
const receipt = { by: "Alice", pr: 14, head, at, phase: "checked", files: [
  { path: "proofs/p.lean", state: "passed" }, { path: "reductions/p.lean", state: "rejected", reason: "Earlier PR #12" },
] };
const rows = new Map();
const kv = {
  async put(k, value, { expirationTtl }) { assert.equal(expirationTtl, 604800); rows.set(k, value); },
  async get(k) { return rows.has(k) ? JSON.parse(rows.get(k)) : null; },
  async list({ prefix, limit, cursor = "0" }) {
    const all = [...rows.keys()].filter(k => k.startsWith(prefix)).sort();
    const keys = all.slice(Number(cursor), Number(cursor) + limit).map(name => ({ name }));
    const next = Number(cursor) + keys.length;
    return { keys, list_complete: next === all.length, cursor: String(next) };
  },
};
globalThis.receiptRouteFixture = { kv, claims };
const modules = {
  "@/lib/batch-receipts": new URL("../lib/batch-receipts.ts", import.meta.url).href,
  "@/lib/site": new URL("../lib/site.ts", import.meta.url).href,
  "@/lib/ghoidc": 'export async function verifyWorkflowToken(t){return t==="fixture" ? globalThis.receiptRouteFixture.claims : null}',
  "@/lib/pendingprs": 'export function pendingKv(){return globalThis.receiptRouteFixture.kv}',
};
registerHooks({ resolve(spec, ctx, next) {
  const value = modules[spec];
  if (!value) return next(spec, ctx);
  return { url: value.startsWith("file:") ? value : "data:text/javascript," + encodeURIComponent(value), shortCircuit: true };
} });
const { batchRun, parseReceipt } = await import("../lib/batch-receipts.ts");
const { GET, POST } = await import("../app/api/pending/batches/route.ts");
function request(data, auth = "Bearer fixture", size) {
  const body = JSON.stringify(data);
  return new Request("https://example.test/api/pending/batches", { method: "POST", body,
    headers: { authorization: auth, "content-length": String(size ?? Buffer.byteLength(body)) } });
}
const get = q => GET(new Request("https://example.test/api/pending/batches?" + q));

test("the writer requires a verified batch workflow on main and a bounded report", async () => {
  assert.equal((await POST(request(receipt, "Bearer bad"))).status, 401);
  for (const workflow of ["backlog.yml@refs/heads/main", "batch-pr.yml@refs/heads/test"]) {
    assert.equal(batchRun({ ...claims, workflow_ref: repo + "/.github/workflows/" + workflow }), null);
  }
  assert.equal((await POST(request(receipt, "Bearer fixture", 512001))).status, 413);
  const chunked = new Request("https://example.test/api/pending/batches", { method: "POST", body: " ".repeat(512001), headers: { authorization: "Bearer fixture" } });
  assert.equal((await POST(chunked)).status, 413);
  for (const fields of [
    { head: "main" }, { files: [receipt.files[0], receipt.files[0]] },
    { files: [{ path: "../p", state: "passed" }] }, { files: [{ path: "proofs/p.lean", state: "credited" }] },
    { files: [{ path: "proofs/p.lean", state: "merged" }] }, { merge: head }, { by: "Alice:Bob" },
  ]) assert.equal((await POST(request({ ...receipt, ...fields }))).status, 400);
  assert.equal(parseReceipt({ ...receipt, at: "2000-01-01T00:00:00.000Z" }, batchRun(claims), Date.now()), null);
});

test("one contributor can see multiple files, heads, phases, checker retries and adjacent PRs", async () => {
  rows.clear();
  const intake = { ...receipt, phase: "received", files: [{ path: "proofs/p.lean", state: "received" }] };
  assert.equal((await POST(request(intake))).status, 200);
  const final = { ...receipt, phase: "reported", merge: "b".repeat(40), files: [
    { path: "proofs/p.lean", state: "merged" }, receipt.files[1],
  ] };
  for (const item of [receipt, final, final, { ...receipt, head: "c".repeat(40) }, { ...receipt, pr: 15 },
    { ...receipt, by: "Other" }]) assert.equal((await POST(request(item))).status, 200);
  const page = await (await get("handle=ALICE")).json();
  assert.equal(page.receipts.length, 5);
  assert.ok(page.receipts.every(r => r.run === "22" && r.attempt === "2" && r.by === "Alice"));
  const landed = page.receipts.find(r => r.merge);
  assert.equal(landed.merge, final.merge);
  assert.deepEqual(landed.files.map(({ nextAction, ...f }) => f), final.files);
  assert.equal(landed.runUrl, `https://github.com/${repo}/actions/runs/22/attempts/2`);
  assert.match(landed.files[1].nextAction, /reason/);
  assert.equal((await get("handle=alice:bob")).status, 400);
  for (let pr = 30; pr < 38; pr++) await POST(request({ ...receipt, pr }));
  globalThis.receiptRouteFixture.claims = { ...claims, run_attempt: "3" };
  assert.equal((await POST(request(final))).status, 200);
  globalThis.receiptRouteFixture.claims = claims;
  const first = await (await get("handle=alice")).json();
  const second = await (await get("handle=alice&cursor=" + first.cursor)).json();
  assert.equal(first.receipts.length, 8);
  assert.equal(second.receipts.length, 6);
  assert.ok([...first.receipts, ...second.receipts].some(r => r.attempt === "3"));
  assert.equal(second.cursor, null);
});
