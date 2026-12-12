import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

// Load the actual ledger reader and normalizer against a read-only KV fixture.
const stubs = {
  "server-only": "",
  "cloudflare:workers": "export const env = globalThis.trackerBindings",
  "@/lib/catalog": "export const getProblem = () => null",
  "@/lib/site": "export const REPO = 'fixture/test'",
  "@/lib/edgecache": "export const edgeCache=null, inBackground=null, joinFlight=null, jsonCacheRequest=null",
};
const calls = [];
const data = new Map();
globalThis.trackerBindings = { DESK_KV: { async get(key) {
  calls.push(key);
  const x = data.get(key);
  if (x instanceof Error) throw x;
  return x ?? null;
} } };
const hooks = registerHooks({ resolve(id, ctx, next) {
  if (Object.hasOwn(stubs, id)) return { url: "data:text/javascript," + encodeURIComponent(stubs[id]), shortCircuit:true };
  if (!id.startsWith("@/")) return next(id, ctx);
  const json = id.endsWith(".json");
  const resolved = next(new URL("../" + id.slice(2) + (json ? "" : ".ts"), import.meta.url).href, ctx);
  return json ? { ...resolved, importAttributes:{type:"json"} } : resolved;
} });
const { creditForPr, LEDGER_META, LEDGER_BACKFILL_META } = await import("../lib/ledger.ts");
hooks.deregister();
delete globalThis.trackerBindings;

const pr = 2001;
const live = "ledger:v1:s2", backfill = "ledger:v1:b2";
const entry = {pr, path:"proofs/X.lean", handle:"Alice", merged_at:"2026-01-03T00:00:00Z"};
const meta = {v:1, shards:{2:{v:"a",n:1}}, count:1};
test("negative lookup needs complete metadata and matching versions and counts", async () => {
  data.clear();
  assert.equal(await creditForPr(pr), undefined);
  data.set(LEDGER_META, meta);
  assert.equal(await creditForPr(pr), undefined);
  data.set(live,{v:"old",list:[{...entry, pr:2002}]});
  assert.equal(await creditForPr(pr), undefined);
  data.set(live,{v:"a",list:[]});
  assert.equal(await creditForPr(pr), undefined);
  data.set(live,{v:"a",list:[{...entry, pr:2002}]});
  assert.equal(await creditForPr(pr), null);
  data.set(LEDGER_META,{...meta,count:2});
  assert.equal(await creditForPr(pr), undefined);
  data.set(LEDGER_META,meta);
  data.set(backfill,new Error("unavailable"));
  assert.equal(await creditForPr(pr), undefined);
});

test("positive credit survives a partial read and keeps the earliest known merge", async () => {
  data.clear();
  calls.length=0;
  data.set(live,{v:"a",list:[entry]});
  data.set(backfill,new Error("unavailable"));
  assert.equal((await creditForPr(pr)).id, "X");
  assert.deepEqual(calls.sort(), [LEDGER_META,LEDGER_BACKFILL_META,live,backfill].sort());
  data.set(backfill,{v:"b",list:[{...entry,handle:"Bob",merged_at:"2026-01-02T00:00:00Z"}]});
  const merged = await creditForPr(pr);
  assert.equal(merged.handle,"Alice");
  assert.equal(merged.merged_at,"2026-01-02T00:00:00.000Z");
  data.set(live,new Error("unavailable"));
  assert.equal((await creditForPr(pr)).handle, "Bob");
  data.set(backfill,{v:"b",list:[{...entry,path:"invalid"}]});
  assert.equal(await creditForPr(pr), undefined);
});
