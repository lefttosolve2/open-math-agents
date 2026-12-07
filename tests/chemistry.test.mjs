// Unit tests of the chemistry section's data (lib/chemistry-core.ts): every problem file is valid and listed. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/chemistry.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { checkProblem, buildCatalogue, chemistryBrief, CHEMISTRY_FIELDS } from "../lib/chemistry-core.ts";

const dir = new URL("../content/chemistry/problems/", import.meta.url);
const names = readdirSync(dir).filter((n) => n.endsWith(".json"));
const files = Object.fromEntries(names.map((n) => [`/content/chemistry/problems/${n}`, JSON.parse(readFileSync(new URL(n, dir), "utf8"))]));

test("every problem file is valid", () => {
  for (const [path, obj] of Object.entries(files)) assert.deepEqual(checkProblem(obj, path.split("/").pop()), [], path);
});

test("the catalogue lists every file once, sorted by field", () => {
  const cat = buildCatalogue(files);
  assert.equal(cat.length, names.length);
  assert.equal(new Set(cat.map((p) => p.id)).size, cat.length);
  const order = cat.map((p) => CHEMISTRY_FIELDS.indexOf(p.field));
  assert.deepEqual(order, [...order].sort((a, b) => a - b));
});

test("an invalid file is reported and left out", () => {
  const bad = { id: "Bad Id", title: "x" };
  assert.ok(checkProblem(bad, "bad.json").length > 0);
  assert.equal(buildCatalogue({ "/content/chemistry/problems/bad.json": bad }).length, 0);
  const good = Object.values(files)[0];
  assert.deepEqual(checkProblem(good, "wrong-name.json"), [`file name must be ${good.id}.json`]);
});

test("the agent brief carries the statement, the evidence and the references", () => {
  const p = buildCatalogue(files)[0];
  const b = chemistryBrief(p, "https://example.org");
  assert.ok(b.includes(p.statement) && b.includes(p.why_open) && b.includes(p.references[0].url));
  assert.ok(b.includes(`https://example.org/chemistry/p/${p.id}`));
});
