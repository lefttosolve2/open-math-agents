// Run: node --test tests/prize-units.test.mjs (Node 22.15+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

const rows = [
  ["a", 1, "$10000"], ["b", 1, "$10,000"], ["c", 2, "£25"], ["d", 3, "$10"],
  ["e", 4, "£50"], ["c.variants.i", 2, "£25"], ["f", 5, "€50"], ["g", 6, "$5 withdrawn"],
  ["h", 7, "$1.50"], ["i", 8, "about $500"], ["j", 9, "$1,2"], ["k", 10, "$0"],
].map(([id, n, prize]) => [id, id, 0, 0, [], [], 1, 1, prize, 0, n, id, 0]);

const stubs = {
  "server-only": "",
  "@/lib/texplain": "export const texPlain = s => s",
  "@/data/gen/cards.json": `export default {meta:{},sources:["test"],kinds:["open"],rows:${JSON.stringify(rows)}}`,
  "@/data/gen/variant_states.json": "export default {}",
  "@/data/placeholders.json": "export default {}",
  "@/data/status_overrides.json": "export default {entries:[]}",
  "@/content/prizes.json": "export default {prizes:{}}",
  "@/lib/outcome": "export const outcomeOf = () => 'open'",
  "@/lib/levelcore": "export const levels = a => a.map(() => 1)",
  "@/lib/d1": "export const catalogSearch = null, problemDetail = null, problemDetails = null, excerpts = null",
};
registerHooks({
  resolve(s, context, next) {
    return Object.hasOwn(stubs, s) ? {url: "data:text/javascript," + encodeURIComponent(stubs[s]), shortCircuit: true} : next(s, context);
  },
});
const { prizeOf, prizeBoard, getProblem, search, erdosTotals } = await import("../lib/catalog.ts");

test("pounds are listed without treating them as dollars, and each problem counts once", () => {
  const b = prizeBoard();
  assert.equal(prizeOf(getProblem("c")).usd, 0);
  assert.equal(b.erdosCount, 4);
  assert.equal(b.erdosTotal, "$10,010 and £75");
  assert.equal(erdosTotals(b.list.filter(p => p.id !== "c")), "$10,010 and £50");
  assert.equal(erdosTotals([]), "");
});

test("board and search group amounts by currency, excluding variants and ambiguous labels from totals", async () => {
  const expected = ["a", "b", "d", "e", "c"];
  assert.deepEqual(prizeBoard().list.map(p => p.id), expected);
  assert.deepEqual((await search({sort:"prize", limit:5})).items.map(p => p.id), expected);
  assert.equal(prizeOf(getProblem("c.variants.i")).label, "£25 (main problem)");
  assert.equal(prizeOf({...getProblem("c"), kind:"known"}), null);
});

test("conflicting duplicate awards and unsafe sums have no headline", () => {
  const p = getProblem("a");
  assert.equal(erdosTotals([p, {...p, prize: "£500"}]), "");
  assert.equal(erdosTotals([p, {...p, erdos: 5, prize: "$9007199254740991"}]), "");
});

test("the search sort describes grouping by currency", () => {
  const view = readFileSync(new URL("../components/Search.tsx", import.meta.url), "utf8");
  assert.match(view, /value="prize">Prize by currency</);
  assert.doesNotMatch(view, /Biggest prize/);
});
