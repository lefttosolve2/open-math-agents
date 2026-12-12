import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import ts from "typescript";
import * as confirmations from "../lib/review-confirmations.ts";
import * as pending from "../lib/pending-snapshot.ts";

const now = Date.parse("2026-11-30T18:00:00Z");
const iso = (time) => new Date(time).toISOString();
const openedAt = iso(now - 25 * 3600_000);
const row = { issue: 106734, problem: "mo-497105", openedAt };
const snapshot = { asOf: iso(now - 60_000), reports: [row] };

function memoryKv() {
  const store = new Map();
  return {
    store,
    async get(key) { return store.get(key) ? JSON.parse(store.get(key).value) : null; },
    async put(key, value, options) { store.set(key, { value, ...options }); },
  };
}

test("validates bounded distinct mature report rows and strict UTC dates", () => {
  assert.deepEqual(confirmations.parseReviewConfirmations(snapshot, now), snapshot);
  for (const reports of [
    [{ ...row, issue: 0 }], [{ ...row, problem: "../bad" }],
    [{ ...row, openedAt: iso(now - 23 * 3600_000) }],
    [{ ...row, openedAt: "2026-11-31T00:00:00Z" }],
    [row, { ...row, problem: "duplicate-issue" }],
    [row, { ...row, issue: 2 }],
    Array.from({ length: 31 }, (_, i) => ({ ...row, issue: i + 1, problem: `p-${i}` })),
  ]) assert.equal(confirmations.parseReviewConfirmations({ ...snapshot, reports }, now), null);
  assert.equal(confirmations.parseReviewConfirmations({ ...snapshot, asOf: iso(now + 1) }, now), null);
  assert.equal(confirmations.parseReviewConfirmations({ ...snapshot, asOf: iso(now - 3600_000) }, now), null);
});

test("KV expiry follows snapshot time, and the reader fails closed", async () => {
  const kv = memoryKv();
  assert.equal(await confirmations.writeReviewConfirmations(kv, snapshot, now), true);
  assert.equal([...kv.store.values()][0].expirationTtl, 3540);
  assert.deepEqual(await confirmations.readReviewConfirmations(kv, now), snapshot);
  assert.equal(await confirmations.readReviewConfirmations(kv, now + 54 * 60_000), null);
  assert.equal(await confirmations.readReviewConfirmations({ get: async () => { throw Error("KV"); } }, now), null);
  assert.equal(await confirmations.readReviewConfirmations(null, now), null);
});

test("a fresh empty shortlist clears a publication and an older retry cannot revive it", async () => {
  const kv = memoryKv();
  await confirmations.writeReviewConfirmations(kv, snapshot, now);
  const empty = { asOf: iso(now), reports: [] };
  assert.equal(await confirmations.writeReviewConfirmations(kv, empty, now), true);
  assert.equal(await confirmations.writeReviewConfirmations(kv, snapshot, now), true);
  assert.equal(await confirmations.writeReviewConfirmations(kv, { ...snapshot, reports: null }, now), false);
  assert.deepEqual(await confirmations.readReviewConfirmations(kv, now), empty);
});

test("the actual authorized POST keeps review storage separate from the contributor feed", async () => {
  const kv = memoryKv();
  const json = (data, status = 200) => Response.json(data, { status });
  const dependencies = {
    "@/lib/pending-snapshot": pending,
    "@/lib/ghoidc": { verifyWorkflowToken: async (token) => token === "trusted" },
    "@/lib/desk": { json },
    "@/lib/pendingprs": { pendingKv: () => kv, PENDING_KEY: "pending:v1" },
    "@/lib/submissions": {
      PRS_KEY: "pending:prs:v1",
      submissionsOf: async () => ({ list: null, items: [], now: null }),
    },
    "@/lib/params": { HANDLE_RE: /^[a-z]+$/ },
    "@/lib/review-confirmations": confirmations,
    "@/lib/otherprs": { OTHERS_KEY: "pending:others:v1" },
    "@/lib/db": { getProfile: async () => null },
    "next/server": { NextResponse: { json: (data, init) => Response.json(data, init) } },
  };
  const source = readFileSync(new URL("../app/api/pending/route.ts", import.meta.url), "utf8");
  const code = ts.transpileModule(source, { compilerOptions: { module: ts.ModuleKind.CommonJS } }).outputText;
  const route = {};
  const require = createRequire(import.meta.url);
  new Function("require", "exports", code)((module) => {
    if (Object.hasOwn(dependencies, module)) return dependencies[module];
    // Load the route's pure helpers as written. Only server dependencies need test doubles.
    assert.match(module, /^@\/lib\/[a-z0-9-]+$/);
    return require(`../${module.slice(2)}.ts`);
  }, route);
  const post = (body) => route.POST(new Request("https://lefttosolve.com/api/pending", {
    method: "POST", body: JSON.stringify(body),
  }));

  const listedFrom = iso(Date.now() - 60_000);
  assert.equal((await post({ oidc: "trusted", items: [], prs: [], listedFrom })).status, 200);
  assert.equal((await kv.get("pending:prs:v1")).listedFrom, listedFrom);
  const contributor = [...kv.store];
  const asOf = Date.now() - 1000;
  const reviewConfirmations = { asOf: iso(asOf), reports: [{ ...row, openedAt: iso(asOf - 25 * 3600_000) }] };
  assert.equal((await post({ oidc: "not-trusted", reviewConfirmations })).status, 401);
  assert.equal((await post({ oidc: "trusted", reviewConfirmations, items: [] })).status, 400);
  assert.equal((await post({ oidc: "trusted", reviewConfirmations, listedFrom })).status, 400);
  assert.equal((await post({ oidc: "trusted", reviewConfirmations, others: [] })).status, 400);
  assert.equal((await post({ oidc: "trusted", reviewConfirmations: null })).status, 400);
  assert.deepEqual([...kv.store], contributor);
  assert.equal((await post({ oidc: "trusted", reviewConfirmations })).status, 200);
  assert.equal(kv.store.size, contributor.length + 1);
  assert.deepEqual([...kv.store].slice(0, contributor.length), contributor);
  assert.deepEqual(await confirmations.readReviewConfirmations(kv), reviewConfirmations);
  const publicFeed = await route.GET(new Request("https://lefttosolve.com/api/pending?handle=account"));
  assert.equal(publicFeed.status, 200);
  assert.equal("reviewConfirmations" in await publicFeed.json(), false);
});
