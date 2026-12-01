import assert from "node:assert/strict";
import { test } from "node:test";
import { createFamousBrowse } from "../lib/famous-browse.ts";

const cards = [
  { id: "z", kind: "open", source: "A", fields: ["algebra"], fame: 7, difficulty: 4 },
  { id: "b", kind: "open", source: "B", fields: ["algebra", "nt"], fame: 9, difficulty: 3 },
  { id: "a", kind: "open", source: "B", fields: ["nt"], fame: 9, difficulty: 3 },
  { id: "x", kind: "known", source: "A", fields: ["nt"], fame: 9, difficulty: 4 },
  { id: "p", kind: "unformalized", source: "A", fields: [], fame: 1, difficulty: 1 },
  { id: "w", kind: "warmup", source: "A", fields: [], fame: 1, difficulty: 2 },
];

// Reference: filter, sort and paginate as the pre-change search() does.
function original(rows, query) {
  let list = rows.slice();
  if (query.kind && query.kind !== "all") list = list.filter((p) => p.kind === query.kind);
  if (query.source && query.source !== "all") list = list.filter((p) => p.source === query.source);
  if (query.field && query.field !== "all") list = list.filter((p) => p.fields.includes(query.field));
  if (query.hideSolved && query.solved) list = list.filter((p) => !query.solved.has(p.id));
  list.sort((a, b) => b.fame - a.fame || b.difficulty - a.difficulty || a.id.localeCompare(b.id));
  const offset = Math.max(0, query.offset ?? 0);
  const limit = Math.min(200, Math.max(1, query.limit ?? 30));
  return { total: list.length, items: list.slice(offset, offset + limit) };
}

test("matches filter, tie-break, total and page semantics", () => {
  const browse = createFamousBrowse(cards);
  const results = [undefined, "all", "open", "known", "warmup", "unformalized", "unknown"];
  for (const kind of results)
    for (const source of [undefined, "all", "A", "B", "absent"])
      for (const field of [undefined, "all", "algebra", "nt", "absent"])
        for (const [offset, limit] of [[undefined, undefined], [1, 1], [3, 2], [-1, 0], [1.5, 2.5], [Infinity, 900]]) {
          const query = { kind, source, field, offset, limit, hideSolved: true, solved: new Set(["x", "b"]) };
          assert.deepEqual(browse(query), original(cards, query));
        }
});

test("page arrays cannot mutate cached ordering and solved state stays fresh", () => {
  const browse = createFamousBrowse(cards);
  const query = { kind: "open", hideSolved: true, solved: new Set() };
  const initial = browse(query);
  assert.deepEqual(initial.items.map((p) => p.id), ["a", "b", "z"]);
  initial.items.reverse().pop();
  query.solved.add("b");
  assert.deepEqual(browse(query).items.map((p) => p.id), ["a", "z"]);
  query.solved.clear();
  assert.deepEqual(browse(query).items.map((p) => p.id), ["a", "b", "z"]);
  assert.deepEqual(cards.map((p) => p.id), ["z", "b", "a", "x", "p", "w"]);
});

test("warm calls do not sort again and an open cold call does not sort unrelated kinds", () => {
  let comparisons = 0;
  const tracked = cards.map((p) => ({ ...p, get fame() {
    assert.equal(p.kind, "open");
    comparisons++;
    return p.fame;
  }}));
  const browse = createFamousBrowse(tracked);
  browse({ kind: "open" });
  assert.ok(comparisons > 0);
  comparisons = 0;
  browse({ kind: "open", source: "A", hideSolved: true, solved: new Set(["a"]) });
  browse({ kind: "open", offset: 1 });
  assert.equal(comparisons, 0);
});
