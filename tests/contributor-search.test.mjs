// node --experimental-strip-types --test tests/contributor-search.test.mjs
import assert from "node:assert/strict";
import { test } from "node:test";
import { directory, findHandles, normalizeSearch } from "../lib/contributorSearch.ts";

const name = (i) => "Member-" + String(i).padStart(6, "0");
const population = Array.from({ length: 50001 }, (_, i) => name(i + 1));
test("search the profile population, not just the board or the current window", () => {
  const handles = directory(population, ["Zero-Point", "No-Recent-Activity", "member-000001"]);
  for (const i of [1, 2, 499, 500, 501, 502, 999, 1000, 5000, 6525, 50001]) {
    assert.equal(findHandles(handles, normalizeSearch(" @" + name(i).toUpperCase() + " ")).handles[0], name(i));
  }
  assert.deepEqual(findHandles(handles, "zero").handles, ["Zero-Point"]);
  assert.deepEqual(findHandles(handles, "recent").handles, ["No-Recent-Activity"]);
  assert.equal(handles.length, population.length + 2);
});

test("exact first, then all substring matches once, even when the exact match would be on a later page", () => {
  const partial = population.slice(0, 125).map((h) => h + "-Ada");
  const handles = directory(["Ada", ...partial, "Ada-x", "Other", "0-Ada"], ["ADA"]);
  const seen = [];
  let after;
  do {
    const page = findHandles(handles, "ada", after);
    assert.ok(page.handles.length <= 25);
    seen.push(...page.handles);
    after = page.next;
    assert.ok(seen.length <= 128);
  } while (after);
  assert.deepEqual(seen, ["Ada", "0-Ada", "Ada-x", ...partial]);
  assert.deepEqual(findHandles([], "missing"), { handles: [], next: null });
});

test("only syntactically valid profile names, literal partials and one optional @", () => {
  assert.deepEqual(directory(["", "a", "a/b", "b".repeat(39), "b".repeat(40), "@private", "x y"], []), ["a", "b".repeat(39)]);
  assert.equal(normalizeSearch(" @A-b "), "a-b");
  assert.equal(normalizeSearch(" @ "), "");
  assert.equal(normalizeSearch("-B"), "-b");
  for (const q of ["@@a", "a b", "a\nb", "%", "_", "*", "ø", "<b>", "a".repeat(40)]) assert.equal(normalizeSearch(q), null);
});

test("two active desk spellings remain reachable, including across a cursor", () => {
  const variants = Array.from({ length: 32 }, (_, i) =>
    Array.from({ length: 5 }, (_, j) => i & (1 << j) ? "A" : "a").join(""));
  const names = directory(["aaaaax", "0aaaaa", ...variants], ["AAAAA"]);
  const first = findHandles(names, "aaaaa");
  const second = findHandles(names, "aaaaa", first.next);
  assert.deepEqual([...first.handles, ...second.handles], [...variants.sort(), "0aaaaa", "aaaaax"]);
  assert.equal(second.next, null);
});

// Exercise the actual route and shared cache without a database or production KV.
test("one snapshot across queries, partial reads never establish absence", async () => {
  const { registerHooks } = await import("node:module");
  const stubs = {
    "cloudflare:workers": "export const env = {};",
    "@/lib/db": "export const deskOnline = true, deskRpc = (...args) => globalThis.desk(...args);",
    "@/lib/profileslicekv": "export const readProfileHandles = async () => globalThis.ledger;",
    "@/lib/compensation": "export const compensationList = () => [];",
  };
  const hooks = registerHooks({
    resolve(s, context, next) {
      if (s in stubs) return { url: "stub:" + s, shortCircuit: true };
      return next(s.startsWith("@/") ? new URL("../" + s.slice(2) + ".ts", import.meta.url).href : s, context);
    },
    load(url, context, next) {
      if (url.startsWith("stub:")) return { format: "module", source: stubs[url.slice(5)], shortCircuit: true };
      return next(url, context);
    },
  });
  const now = Date.now;
  let clock = now();
  Date.now = () => clock;
  try {
    const { GET } = await import("../app/api/contributors/route.ts");
    const get = (params) => GET(new Request("https://example.test/api/contributors?" + params));
    const calls = [];
    globalThis.desk = async (...args) => { calls.push(args); return population; };
    globalThis.ledger = ["Zero-Point"];
    for (const bad of ["", "q=", "q=@@a", "q=%", "q=*", "q=x&q=y", "q=a&limit=1", "q=x&after=z", "q=x&after=", "q=" + "a".repeat(129)]) {
      assert.equal((await get(bad)).status, 400);
    }
    assert.equal(calls.length, 0);
    const [hit, zero, many] = await Promise.all(["q=%20@MEMBER-050001%20", "q=zero", "q=member"].map(get));
    assert.equal(hit.headers.get("cache-control"), "no-store");
    assert.deepEqual(await hit.json(), { handles: [name(50001)], next: null, complete: true });
    assert.deepEqual((await zero.json()).handles, ["Zero-Point"]);
    const first = await many.json();
    assert.equal(first.handles.length, 25);
    assert.equal((await (await get("q=member&after=" + first.next)).json()).handles[0], name(26));
    assert.deepEqual(calls, [["contributor_handles", {}, 4000, "read"]]);
    clock += 121000;
    globalThis.desk = async () => { throw new Error("offline"); };
    assert.deepEqual(await (await get("q=absent")).json(), { handles: [], next: null, complete: false });
    clock += 121000;
    globalThis.ledger = null;
    assert.equal((await get("q=absent")).status, 503);
  } finally {
    Date.now = now;
    hooks.deregister();
    delete globalThis.desk;
    delete globalThis.ledger;
  }
});
