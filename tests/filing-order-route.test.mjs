// The site's side of the filing order (lib/filingorder.ts, used by app/api/pending/route.ts): which rows of the
// merger's list are kept (POST) and what GET /api/pending?view=earliest answers from them.
import test from "node:test";
import assert from "node:assert/strict";
import { earliestFor, publishedRow, shown } from "../lib/filingorder.ts";

const HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
const H = "a".repeat(40);
const post = (rows) => rows.map((x) => publishedRow(x, HANDLE)).filter((x) => x !== null);
const row = (pr, by, since, extra = {}) => ({ pr, id: "mo-9", by, since, ...extra });

test("rows without a problem id are kept only with filing-order data, and are not shown", () => {
  const prs = post([
    { pr: 1, id: "[batch] 3 files", by: "bob", since: "2026-12-01T00:00:00Z", h: H },
    { pr: 2, id: "weird title!", by: "bob", since: "2026-12-01T00:00:00Z", u: 1 },
    { pr: 3, id: "weird title!", by: "bob", since: "2026-12-01T00:00:00Z", f: "proofs/mo-3.lean" },
    { pr: 4, id: "[infra] x", by: "bob", since: "2026-12-01T00:00:00Z", x: 1 },
    { pr: 5, id: "[batch] 2 files", by: "bob", since: "2026-12-01T00:00:00Z" },   // read, server time: nothing needed
    { pr: 6, id: "mo-6", by: "bad handle!", since: "" },
  ]);
  assert.deepEqual(prs.map((p) => [p.pr, p.id, shown(p)]), [[1, "", false], [2, "", false], [3, "mo-3", true], [4, "", false]]);
  assert.equal(prs[0].h, H);
});

test("earliest by filing time, then number; out and rejected skipped; the same author skipped; by file or title", () => {
  const prs = post([
    row(10, "bob", "2026-12-01T02:00:00Z"),
    row(11, "carol", "2026-12-01T01:00:00Z", { f: "proofs/mo-9.lean", id: "odd one" }),
    row(12, "dan", "2026-12-01T00:00:00Z", { x: 1 }),
    row(13, "erin", "2026-12-01T00:00:00Z", { st: "rejected" }),
    row(14, "alice", "2026-11-01T00:00:00Z"),
    row(15, "fay", "2026-12-01T01:00:00Z", { id: "", f: "proofs/mo-9.lean" }),
    row(16, "gus", "2026-11-01T00:00:00Z", { f: "proofs/mo-1.lean" }),   // another file: not matched by its title
  ]);
  const r = earliestFor(prs, ["proofs/mo-9.lean"], "alice");
  assert.deepEqual(r.earliest, { "proofs/mo-9.lean": { pr: 11, by: "carol", since: "2026-12-01T01:00:00Z" } });
  assert.equal(r.mine, undefined);
});

test("unresolved: other authors' unread rows, oldest first, at most 200, also when there are more", () => {
  const rows = [];
  for (let i = 0; i < 300; i++) {   // newest first, as the merger publishes them
    const t = new Date(Date.UTC(2026, 11, 2) - i * 60_000).toISOString().replace(/\.000Z$/, "Z");
    rows.push({ pr: 1000 - i, id: "[batch] x", by: i === 0 ? "alice" : "bob", since: t, u: 1 });
  }
  const r = earliestFor(post(rows), ["proofs/mo-9.lean"], "alice");
  assert.equal(r.unresolved.length, 200);
  assert.equal(r.unresolved[0].pr, 701);   // the oldest
  assert.ok(r.unresolved.every((u, i) => i === 0 || r.unresolved[i - 1].since <= u.since));
  assert.ok(!r.unresolved.some((u) => u.by === "alice"));
});

test("mine: a [batch] pull request's own row with the head its first-sighting time is for", () => {
  const prs = post([{ pr: 7, id: "[batch] 2 files", by: "alice", since: "2026-12-01T00:20:00Z", h: H }, row(9, "bob", "2026-12-01T00:30:00Z")]);
  assert.deepEqual(earliestFor(prs, ["proofs/mo-9.lean"], "alice", 7).mine, { since: "2026-12-01T00:20:00Z", h: H });
  assert.equal(earliestFor(prs, ["proofs/mo-9.lean"], "alice", 8).mine, undefined);
});
