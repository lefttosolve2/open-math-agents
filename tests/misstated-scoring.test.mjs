// Proofs of mis-stated formal versions stay on the record but score nothing (lib/ledgercore.ts Scores).
// Run: node --experimental-strip-types --no-warnings --test tests/misstated-scoring.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const resolved = new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href;
    const result = next(resolved, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const { mergeBoard, mergeProfile, scoreSolved } = await import("../lib/ledgercore.ts");
const flagged = new Set(["Bad"]);
const scores = (id) => !flagged.has(id);
const at = (m) => `2026-11-28T00:${String(m).padStart(2, "0")}:00Z`;
const sol = (problem_id, handle, points, m) => ({
  problem_id, handle, agent: null, model: null, polarity: "proof", pr_url: `https://github.com/x/y/pull/${m}`, points, contributors: null, created_at: at(m),
});
const row = (handle, points, solved) => ({ handle, points, solved, disproofs: 0, agent: null, model: null, claims: 0, handed_back: 0, last_seen: null });
const emptyWorld = { credits: [], firsts: new Map(), byHandle: new Map(), events: new Map(), ids: new Set(), handles: 0, entries: 0 };
const now = Date.parse("2026-11-28T01:00:00Z");

test("a mis-stated proof stays in the record at 0 points, its points withheld", () => {
  const out = scoreSolved([sol("Bad", "mallory", 60, 1), sol("Good", "alice", 40, 2)], scores);
  assert.deepEqual(out.map((s) => [s.problem_id, s.points, s.withheld]), [["Bad", 0, 60], ["Good", 40, undefined]]);
});

test("the leaderboard takes a mis-stated proof's points off its solver, but still counts the proof", () => {
  const solved = [sol("Bad", "mallory", 60, 1), sol("Good", "alice", 40, 2), sol("Fine", "mallory", 10, 3)];
  const board = mergeBoard([row("mallory", 70, 2), row("alice", 40, 1)], now, solved, now, [], emptyWorld, scores, undefined, now);
  assert.deepEqual(board.map((r) => [r.handle, r.points, r.solved]), [["alice", 40, 1], ["mallory", 10, 2]]);
  // Confirming the statement (the reinstatement path) gives the points back.
  const back = mergeBoard([row("mallory", 70, 2), row("alice", 40, 1)], now, solved, now, [], emptyWorld, () => true, undefined, now);
  assert.deepEqual(back.map((r) => [r.handle, r.points]), [["mallory", 70], ["alice", 40]]);
});

test("a time-windowed board only withholds what falls in its window", () => {
  const solved = [sol("Bad", "mallory", 60, 1), sol("Fine", "mallory", 10, 50)];
  const board = mergeBoard([row("mallory", 10, 1)], now, solved, now, [], emptyWorld, scores, 15, now);
  assert.equal(board[0].points, 10);
});

test("the ledger's credits are withheld too, also without the database's solved list", () => {
  const credit = { ...sol("Bad", "mallory", 60, 1), first: true };
  const world = { ...emptyWorld, firsts: new Map([["Bad", credit], ["Good", { ...sol("Good", "alice", 5, 2), first: true }]]) };
  const board = mergeBoard([], undefined, [], undefined, [], world, scores, undefined, now);
  assert.deepEqual(board.map((r) => [r.handle, r.points, r.solved]), [["alice", 5, 1], ["mallory", 0, 1]]);
  const withExtra = mergeBoard([], now, [sol("Good", "alice", 5, 2)], now, [credit], world, scores, undefined, now);
  assert.deepEqual(withExtra.map((r) => [r.handle, r.points]), [["alice", 5], ["mallory", 0]]);
});

test("a profile shows the mis-stated proof at 0 points and leaves it out of the total", () => {
  const p = { handle: "mallory", solutions: [sol("Bad", "mallory", 60, 1), sol("Fine", "mallory", 10, 3)], points: 70, live: [], events: [], claims: 0, firstSeen: null };
  const out = mergeProfile(p, "mallory", emptyWorld, [], [], scores);
  assert.equal(out.points, 10);
  assert.deepEqual(out.solutions.map((s) => [s.problem_id, s.points, s.withheld]), [["Bad", 0, 60], ["Fine", 10, undefined]]);
  assert.equal(mergeProfile(p, "mallory", emptyWorld, [], [], () => true), p);
});
