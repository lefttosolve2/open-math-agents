import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

// Exercise the production snapshot-to-submission path without a Worker or database.
const offline = new Map([
  ["server-only", ""],
  ["@/lib/catalog", "export const getProblem = () => undefined"],
  ["@/lib/profileslice", "export const mergedOrder = null"],
  ["@/lib/profileHistory", "export const mergedBatches = null"],
  ["@/lib/pending-snapshot", "export const readSnapshot = null"],
  ["@/lib/pendingprs", "export const pendingKv = null"],
  ["@/lib/ledger", "export const readLedger = null"],
]);
registerHooks({
  resolve(id, context, next) {
    if (offline.has(id)) return { url: "data:text/javascript," + encodeURIComponent(offline.get(id)), shortCircuit: true };
    if (id === "@/lib/site" || id === "@/lib/queueplace" || id === "@/lib/pending-matches")
      return next(new URL(`../${id.slice(2)}.ts`, import.meta.url).href, context);
    return next(id, context);
  },
});
const { openStates, submissionMeaning } = await import("../lib/submissions.ts");

function meaning(reason) {
  const row = { pr: 160007, id: "mo-388570", by: "fixture", since: "2026-11-30T12:00:00Z", st: "rejected", reason };
  const list = { at: "2026-11-30T12:05:00Z", queue: { running: 1, queued: 0 }, prs: [row] };
  return submissionMeaning(openStates(list, "fixture").get(row.pr));
}

test("a permanent filed-early verdict directs the contributor to a new proof PR", () => {
  for (const reason of [
    "filed before its prerequisite `statements/mo-388570.lean` statement/reduction was merged; open a new pull request once it is on main",
    "filed before its prerequisite `reductions/Example.R1.lean` statement/reduction was merged; open a new pull request once it is on main",
    "filed before its statement/reduction was merged; open a new pull request once it is on main",
    ("filed before its prerequisite `reductions/" + "Example.R1.H1.".repeat(25)).slice(0, 300),
  ]) {
    const advice = meaning(reason);
    assert.match(advice, /new (proof )?pull request/i);
    assert.match(advice, /prerequisite.*main/i);
    assert.doesNotMatch(advice, /push a fixed file|update this pull request/i);
  }
});

test("legacy missing-prerequisite reasons distinguish a prefiled proof from a stale branch", () => {
  for (const reason of [
    "lint: mo-388570 has no Lean statement yet: send statements/mo-388570.lean first (it must be reviewed and merged)",
    "lint: a step needs its reduction merged first: wait for reductions/Example.R1.lean on main before filing proofs/Example.R1.H1.lean",
    "lint: unknown problem or step id Example.R1.H1 (a step needs its reduction merged first)",
  ]) {
    const advice = meaning(reason);
    assert.match(advice, /new (proof )?pull request/i);
    assert.match(advice, /update this pull request/i);
  }
});

test("other failures retain their own correction paths", () => {
  assert.match(meaning("lint: invalid proof header"), /same pull request/i);
  assert.match(meaning("already proved: proofs/One.lean is on main"), /qualifying replacement/i);
  assert.match(meaning("lint: unknown reduction target Example.R1.H2"), /Look for H2/);
  assert.match(meaning(undefined), /check logs/i);
});
