// The Erdős tracker (lib/erdoscore.ts, data/erdos_tracker.json). No network.
// Run: node --experimental-strip-types --no-warnings --test tests/erdostracker.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import test from "node:test";
import { readFileSync } from "node:fs";

const { outcomeOfState, upSeries, prizeUsd, prizeBands, tagProgress, erdosNumberOf, siteSolves, nextMilestone } = await import("../lib/erdoscore.ts");
const DATA = JSON.parse(readFileSync(new URL("../data/erdos_tracker.json", import.meta.url), "utf8"));

test("states: proved, disproved and solved are solved; open-like states are open; the rest count as neither", () => {
  for (const s of ["proved", "disproved", "solved", "proved (Lean)", "Disproved"]) assert.equal(outcomeOfState(s), "solved", s);
  for (const s of ["open", "falsifiable", "verifiable", "decidable"]) assert.equal(outcomeOfState(s), "open", s);
  for (const s of ["independent", "not provable", "not disprovable"]) assert.equal(outcomeOfState(s), "other", s);
});

test("a series is a running total by day: it never falls and ends at the count", () => {
  const s = upSeries(["2026-01-02", "2025-08-31", "2025-08-31", "2026-01-02T10:00:00Z", "", "2025-12-01"]);
  assert.deepEqual(s, [{ day: "2025-08-31", n: 2 }, { day: "2025-12-01", n: 3 }, { day: "2026-01-02", n: 5 }]);
  assert.deepEqual(upSeries([]), []);
  assert.deepEqual(upSeries(["2025-02-17", "2025-08-31", "2025-09-01"], "2025-08-31"), [{ day: "2025-08-31", n: 2 }, { day: "2025-09-01", n: 3 }], "earlier dates count on the start day");
});

test("prize bands and topics add up to the problems they count", () => {
  assert.equal(prizeUsd("$1,000"), 1000);
  assert.equal(prizeUsd(""), 0);
  assert.ok(prizeUsd("£25") > 25 && prizeUsd("£25") < 100);
  const rows = [[1, "proved", "2025-08-31", "$500", ["a"]], [2, "open", "2025-08-31", "", ["a", "b"]], [3, "independent", "2025-08-31", "$25", ["b"]], [4, "solved", "2026-01-01", "$25", ["b"]]];
  assert.deepEqual(prizeBands(rows).map((b) => [b.band, b.solved, b.total]), [["No prize", 0, 1], ["Under $100", 1, 1], ["$100 to $499", 0, 0], ["$500 and up", 1, 1]]);
  assert.deepEqual(tagProgress(rows).map((g) => [g.tag, g.solved, g.total]), [["a", 1, 2], ["b", 1, 2]]);
});

test("solves here: main statements only, each number once with its first solver, newest first", () => {
  assert.equal(erdosNumberOf("Erdos12.erdos_12"), 12);
  assert.equal(erdosNumberOf("Erdos12.erdos_12.variants.weak"), null);
  assert.equal(erdosNumberOf("Erdos12.erdos_13"), null);
  const recs = [
    { problem_id: "Erdos5.erdos_5", handle: "late", created_at: "2026-12-03" },
    { problem_id: "Erdos5.erdos_5", handle: "ann", created_at: "2026-12-01" },
    { problem_id: "Erdos7.erdos_7", handle: "bob", created_at: "2026-12-02" },
    { problem_id: "Erdos8.erdos_8", handle: "pending", created_at: "2026-12-04" },
    { problem_id: "Green1.green_1", handle: "x", created_at: "2026-12-05" },
  ];
  assert.deepEqual(siteSolves(recs, (id) => id !== "Erdos8.erdos_8").map((s) => [s.n, s.handle]), [[7, "bob"], [5, "ann"]]);
});

test("the snapshot names its source and date and lists each problem once with a known state", () => {
  assert.match(DATA.source, /teorth\/erdosproblems/);
  assert.match(DATA.date, /^\d{4}-\d{2}-\d{2}$/);
  const ns = DATA.problems.map((r) => r[0]);
  assert.equal(new Set(ns).size, ns.length);
  assert.ok(ns.length > 1000);
  for (const r of DATA.problems) {
    assert.match(r[2], /^\d{4}-\d{2}-\d{2}$/, `#${r[0]} date`);
    assert.ok(Array.isArray(r[4]), `#${r[0]} tags`);
  }
  assert.ok(DATA.problems.some((r) => outcomeOfState(r[1]) === "solved") && DATA.problems.some((r) => outcomeOfState(r[1]) === "open"));
});

test("the next milestone is the next round number above the solves, never the current one", () => {
  assert.deepEqual(nextMilestone(587), { at: 600, toGo: 13 });
  assert.deepEqual(nextMilestone(600), { at: 650, toGo: 50 });
  assert.deepEqual(nextMilestone(0, 10), { at: 10, toGo: 10 });
});
