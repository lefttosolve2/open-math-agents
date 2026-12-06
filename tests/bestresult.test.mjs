// The "Best result" block (lib/bestresult.ts): which solve is shown and the words of the post on X. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/bestresult.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import test from "node:test";

const { bestResult, postText, bestLine } = await import("../lib/bestresult.ts");
const ZHAO = { by: "Yufei Zhao", mark: "MIT", short: "MIT", name: "Massachusetts Institute of Technology", slug: "mit" };
const s = (id, level, at, outcome = "open", proposed = null) => ({ id, title: id.toUpperCase(), level, at, outcome, proposed });

test("a problem a professor proposed comes first, else the hardest; ties go to the earliest; unchecked results never count", () => {
  assert.equal(bestResult([s("hard", 99, "2026-12-01"), s("prof", 40, "2026-12-03", "known", ZHAO)]).id, "prof");
  assert.equal(bestResult([s("a", 70, "2026-12-02"), s("b", 90, "2026-12-03"), s("c", 90, "2026-12-01")]).id, "c");
  assert.equal(bestResult([s("p", 99, "2026-12-01", "pending", ZHAO), s("m", 98, "2026-12-01", "misstated"), s("k", 10, "2026-12-02", "known")]).id, "k");
  assert.equal(bestResult([s("x", 99, "2026-12-01", "step")]), null);
  assert.equal(bestResult([]), null);
});

test("the restrained words: the post and the line name the university, else the problem and its level", () => {
  assert.equal(postText(s("arxiv-1", 80, "2026-12-01", "open", ZHAO)), "I solved an open problem posed at MIT, checked by Lean.");
  assert.equal(postText({ ...s("erdos-5", 64, "2026-12-01"), title: "Erdős Problem 5" }), 'I solved the open problem "Erdős Problem 5" (difficulty 64/100), checked by Lean.');
  assert.equal(postText(s("k", 30, "2026-12-01", "known", ZHAO)), "I solved a known result posed at MIT, checked by Lean.");
  assert.equal(bestLine(s("arxiv-1", 80, "2026-12-01", "open", ZHAO)), "MIT problem solved · Proposed by Yufei Zhao, Massachusetts Institute of Technology");
  assert.equal(bestLine(s("x", 70, "2026-12-01")), "Difficulty 70/100");
});
