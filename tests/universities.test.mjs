// Universities behind the problems (lib/unicore.ts, data/universities.json). No network.
// Run: node --experimental-strip-types --no-warnings --test tests/universities.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import test from "node:test";
import { readFileSync } from "node:fs";

const { uniIndex, filterUniRows, uniTally } = await import("../lib/unicore.ts");
const read = (f) => JSON.parse(readFileSync(new URL(`../data/${f}`, import.meta.url), "utf8"));
const DATA = read("universities.json");

const OX = { slug: "ox", name: "University of Oxford", short: "Oxford", mark: "OX", url: "https://www.ox.ac.uk" };
const MIT = { slug: "mit", name: "MIT", short: "MIT", mark: "MIT", url: "https://www.mit.edu" };
const fake = {
  universities: [OX, MIT],
  sources: { "Green's 100 Open Problems": { uni: "ox", direct: false, people: ["Ben Green"], profile: "https://people.maths.ox.ac.uk/greenbj/" } },
  problems: { "Green12.green_12": { uni: "mit", direct: true, people: ["Someone"], paper: "https://arxiv.org/abs/1" }, "x-1": { uni: "gone" } },
};

test("a problem takes its own row, else its source's university, else none; only a direct one carries the mark", () => {
  const { of } = uniIndex(fake);
  assert.equal(of("Green55.green_55", "Green's 100 Open Problems").uni.slug, "ox");
  assert.equal(of("Green55.green_55", "Green's 100 Open Problems").profile, "https://people.maths.ox.ac.uk/greenbj/");
  const own = of("Green12.green_12", "Green's 100 Open Problems");
  assert.equal(own.uni.slug, "mit");
  assert.equal(own.profile, "https://arxiv.org/abs/1", "no personal page: the paper");
  assert.equal(own.paper, "https://arxiv.org/abs/1");
  assert.equal(own.direct, true, "posed directly: carries the mark");
  assert.equal(of("Green55.green_55", "Green's 100 Open Problems").direct, false, "a collection: no mark");
  assert.equal(of("Erdos1.erdos_1", "Erdős Problems"), null);
  assert.equal(of("x-1", null), null, "a row naming an unlisted university shows nothing");
});

test("every row names a listed university and a problem or source of the catalogue", () => {
  const slugs = DATA.universities.map((u) => u.slug);
  assert.equal(new Set(slugs).size, slugs.length, "slugs are unique");
  assert.equal(new Set(DATA.universities.map((u) => u.mark)).size, slugs.length, "marks are unique");
  for (const u of DATA.universities) {
    assert.match(u.slug, /^[a-z0-9-]+$/);
    assert.match(u.url, /^https:\/\//);
    assert.ok(u.mark.length <= 4 && u.short.length <= 16, u.slug);
  }
  const extra2 = read("extra2.json");
  const ids = new Set([...read("catalog.json").problems, ...read("extra.json").problems].map((p) => p.id).concat(extra2.rows.map((r) => r[0])));
  const sources = new Set([...read("catalog.json").problems, ...read("extra.json").problems].map((p) => p.source).concat(extra2.sources));
  for (const [key, link, known] of [
    ...Object.entries(DATA.sources).map(([k, v]) => [k, v, sources]),
    ...Object.entries(DATA.problems).map(([k, v]) => [k, v, ids]),
  ]) {
    assert.ok(known.has(key), `${key} is in the catalogue`);
    assert.ok(slugs.includes(link.uni), `${key}: ${link.uni} is listed`);
    assert.ok(Array.isArray(link.people) && link.people.length > 0, `${key} names who posed it`);
    assert.equal(typeof link.direct, "boolean", `${key} says whether it carries the mark`);
    for (const u of [link.profile, link.paper].filter(Boolean)) assert.match(u, /^https:\/\//, key);
  }
});

test("a university page filters by status and by professor", () => {
  const rows = [
    { id: "a", solved: false, people: ["Ben Green"] },
    { id: "b", solved: true, people: ["Ben Green", "Other"] },
    { id: "c", solved: false, people: ["Other"] },
  ];
  const ids = (q) => filterUniRows(rows, q).map((r) => r.id).join("");
  assert.equal(ids({}), "abc");
  assert.equal(ids({ status: "open" }), "ac");
  assert.equal(ids({ status: "solved" }), "b");
  assert.equal(ids({ by: "Other" }), "bc");
  assert.equal(ids({ status: "open", by: "Ben Green" }), "a");
  assert.equal(ids({ status: "anything" }), "abc", "an unknown status shows everything");
});

test("a profile counts each solved problem once per university, most first", () => {
  const at = { a: OX, b: OX, c: MIT, d: null };
  const tally = uniTally(["a", "b", "a", "c", "d"], (id) => at[id]);
  assert.deepEqual(tally.map((t) => [t.uni.slug, t.n]), [["ox", 2], ["mit", 1]]);
  assert.deepEqual(uniTally(["c", "a"], (id) => at[id]).map((t) => t.uni.slug), ["mit", "ox"], "a tie goes by name");
});

test("every problem a professor posed (data/sources/professors.json, talks.json) is in the catalogue with its university, marked", () => {
  const papers = read("sources/professors.json");
  const talks = read("sources/talks.json");
  const doc = read("extra2.json");
  const rows = new Map(doc.rows.map((r) => [r[0], r]));
  const slugs = new Set(DATA.universities.map((u) => u.slug));
  const arxiv = /^https:\/\/arxiv\.org\/abs\/\d{4}\.\d{4,5}$/;
  assert.ok(papers.length >= 20 && new Set(papers.map((p) => p.university)).size >= 10, "a first batch across universities");
  for (const [list, source] of [[papers, "Problems posed by professors (not formalized)"], [talks, "Problems from seminar talks (not formalized)"]]) {
    for (const p of list) {
      const r = rows.get(p.id);
      assert.ok(r, `${p.id} is a catalogue row`);
      assert.equal(doc.sources[r[2]], source, `${p.id} sits under its batch's source`);
      assert.equal(r[4], p.statement, `${p.id} keeps the quoted statement`);
      const link = DATA.problems[p.id];
      assert.ok(link && link.direct === true && slugs.has(link.uni) && link.uni === p.university, `${p.id} carries its university's mark`);
      assert.deepEqual(link.people, [p.professor]);
      if (list === papers) assert.match(p.ref, arxiv, `${p.id} links its public paper`);
      else {
        assert.match(p.ref, /^https:\/\/(www\.youtube\.com\/watch\?v=|bimsa\.net\/bimsavideo\.html\?id=)/, `${p.id} links its recorded talk`);
        assert.match(p.talk, /\d{2}:\d{2}:\d{2}$/, `${p.id} names the time in the talk`);
        assert.match(p.paper, arxiv, `${p.id} names the paper behind the talk`);
        assert.equal(link.paper, p.paper);
      }
    }
  }
});
