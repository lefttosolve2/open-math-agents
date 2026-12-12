// Run: node --test tests/solved-sections.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

const page = readFileSync(new URL("../app/solved/page.tsx", import.meta.url), "utf8");

test("the proofs page never turns pending PRs into accepted proofs", () => {
  // Even a proof-labelled PR can contain rejected files. The snapshot has no file verdicts.
  assert.ok(!/lib\/pending|pendingIds|pendingFor|awaiting-review|awaits review/.test(page));
});

test("full lists still share the page, including real results pending statement review", () => {
  const full = readFileSync(new URL("../app/solved/[kind]/page.tsx", import.meta.url), "utf8");
  assert.match(full, /export \{ default \} from "\.\.\/page"/);
  assert.match(page, /pending: "Statements in review"/);
  assert.match(page, /getSolvedForPage\(\)/);
  assert.match(page, /s\.pr_url/);
});

test("an empty section reports only the displayed results", () => {
  assert.doesNotMatch(page, /No open problem has been solved|The first one will appear|None yet/);
  assert.match(page, /No confirmed open-problem solves are shown in this view/);
});
