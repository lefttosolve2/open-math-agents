import test from "node:test";
import assert from "node:assert/strict";
import { readSnapshot, snapshotPages, writeSnapshot } from "../lib/pending-snapshot.ts";

function memoryKv() {
  const values = new Map();
  return {
    values,
    async put(key, value, { expirationTtl }) {
      assert.ok(Buffer.byteLength(value) < 25 * 1024 * 1024);
      values.set(key, { value, expirationTtl });
    },
    async get(key) {
      const entry = values.get(key);
      return entry ? JSON.parse(entry.value) : null;
    },
  };
}

const at = new Date().toISOString();

test("existing snapshots retain their original JSON and can be read directly", async () => {
  const kv = memoryKv();
  const prs = [{ pr: 1, id: "a" }];
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  assert.deepEqual([...kv.values.keys()], ["status"]);
  assert.deepEqual(await kv.get("status"), { at, prs });
  assert.deepEqual(await readSnapshot(kv, "status", "prs"), { at, prs });
});

test("a 100,000-row snapshot preserves every row and its order", async () => {
  const kv = memoryKv();
  const prs = Array.from({ length: 100_000 }, (_, i) => ({ pr: i + 1 }));
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  const prefix = await kv.get("status");
  assert.deepEqual(prefix.prs, prs.slice(0, 20_000));
  assert.deepEqual((await readSnapshot(kv, "status", "prs")).prs, prs);
  for (const [key, row] of kv.values) {
    if (key !== "status") assert.ok(row.expirationTtl > kv.values.get("status").expirationTtl);
  }
  // A new reader can still open the same generation in another isolate.
  assert.deepEqual((await readSnapshot(kv, "status", "prs")).prs, prs);
});

test("a failed overflow upload keeps the old root; retry creates a fresh generation", async () => {
  const kv = memoryKv();
  await writeSnapshot(kv, "desk", "items", { at }, [100]);
  const items = Array.from({length: 28_001}, (_, i) => i);
  const failing = { ...kv, put: (key, ...rest) => {
    if (key.endsWith(":1")) throw new Error("injected failure");
    return kv.put(key, ...rest);
  }};
  await assert.rejects(writeSnapshot(failing, "desk", "items", { at }, items), /injected/);
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, [100]);
  await writeSnapshot(kv, "desk", "items", { at }, items);
  const root = await kv.get("desk");
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, items);
  kv.values.delete(`desk:${root.overflow.generation}:1`);
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, [100]);
  kv.values.delete(`desk:${root.overflow.generation}:previous`);
  await assert.rejects(readSnapshot(kv, "desk", "items"), /Missing pending page/);
});

test("a long escaped reason stays inside the KV value limit even at the original row count", async () => {
  const kv = memoryKv();
  const prs = Array.from({ length: 19_800 }, (_, i) => ({ pr: i+1, reason: "\u0001".repeat(300) }));
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  const result = await readSnapshot(kv, "status", "prs");
  assert.equal(result.prs.length, prs.length);
  assert.deepEqual(result.prs.at(-1), prs.at(-1));
});

test("a reader finishing after the next publish sees one complete generation", async () => {
  const kv = memoryKv();
  const first = Array.from({ length: 25_000 }, (_, i) => i);
  const next = first.map(n => n + 100_000);
  await writeSnapshot(kv, "desk", "items", { at }, first);
  let swapped = false;
  const reader = { ...kv, async get(key, options) {
    if (key !== "desk" && !swapped) {
      swapped = true;
      await writeSnapshot(kv, "desk", "items", { at }, next);
    }
    return kv.get(key, options);
  }};
  assert.deepEqual((await readSnapshot(reader, "desk", "items")).items, first);
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, next);
});

test("a missing page cannot resurrect an expired desk snapshot", async () => {
  const kv = memoryKv();
  const expired = new Date(Date.now() - 3 * 3600_000).toISOString();
  await writeSnapshot(kv, "desk", "items", { at: expired }, [1]);
  await writeSnapshot(kv, "desk", "items", { at }, Array.from({length:20_001}, (_, i) => i));
  const root = await kv.get("desk");
  kv.values.delete(`desk:${root.overflow.generation}:0`);
  await assert.rejects(readSnapshot(kv, "desk", "items"), /Missing pending page/);
});


test("a cold publisher reads immutable pages and can detect incomplete recovery", async () => {
  const kv = memoryKv();
  const prs = Array.from({ length: 29_000 }, (_, i) => ({ pr: i + 1 }));
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  const root = await kv.get("status");
  const iterator = snapshotPages(kv, "status", "prs");
  assert.deepEqual((await iterator.next()).value, prs.slice(0, 20_000));
  await writeSnapshot(kv, "status", "prs", { at }, [{ pr: 100_001 }]);
  const rest = [];
  for await (const page of iterator) rest.push(...page);
  assert.deepEqual(rest, prs.slice(20_000));
  kv.values.set("status", { value: JSON.stringify(root) });
  kv.values.delete(`status:${root.overflow.generation}:1`);
  await assert.rejects(async () => {
    for await (const page of snapshotPages(kv, "status", "prs")) assert.ok(page.length);
  }, /Missing pending page/);
});

test("the read-only desk projection preserves individual and batch limits", async () => {
  const { assignmentCapacity, reportedCapacity } = await import("../lib/assignment-capacity.ts");
  const now = Date.parse("2026-12-01T12:00:00Z");
  const snapshot = (prs, at = now) => ({ at: new Date(at).toISOString(), prs });
  const owner = { by: "Example" };
  const rejected = { by: "EXAMPLE", st: "rejected" };
  const other = { by: "someone-else" };
  const read = (list) => reportedCapacity(list, "EXAMPLE", now);
  const modes = (list) => {
    const { single, batch, waiting } = read(list);
    assert.deepEqual(read(list), assignmentCapacity(list, "example"));
    return [single, batch, waiting];
  };

  assert.deepEqual(modes(snapshot(Array(99).fill(owner))), ["within_limits", "within_limits", 99]);
  assert.deepEqual(modes(snapshot([...Array(100).fill(owner), rejected])), ["too_many_waiting", "within_limits", 100]);
  const full = Array(54_999).fill(other);
  assert.deepEqual(modes(snapshot(full)), ["within_limits", "within_limits", 0]);
  assert.deepEqual(modes(snapshot([...full, rejected])), ["queue_full", "within_limits", 0]);
  assert.deepEqual(modes(snapshot([...full, owner])), ["queue_full", "within_limits", 1]);
  assert.deepEqual(modes(snapshot([...full, ...Array(100).fill(owner)])), ["queue_full", "within_limits", 100]);
  assert.equal(read(null), null);
  assert.equal(read(snapshot([], now - 7_200_000)), null);
  assert.ok(read(snapshot([], now - 7_199_999)));
  assert.equal(read(snapshot([], now + 1)), null);
  assert.equal(read({at:"invalid", prs:[]}), null);
});

test("capacity counts published rows as the desk does and reuses them across profiles", async () => {
  const { reportedCapacity, assignmentCapacity } = await import("../lib/assignment-capacity.ts");
  let reads = 0;
  const samePr = { pr: 37, get by() { reads++; return "Alice"; } };
  const list = { at: new Date().toISOString(), prs: [samePr, samePr, { by: "Bob" }] };
  assert.equal(reportedCapacity(list, "ALICE").waiting, 2);
  const indexed = reads;
  assert.equal(reportedCapacity(list, "bob").waiting, 1);
  assert.equal(reads, indexed);
  assert.equal(assignmentCapacity(list, "alice").waiting, 2);
  const next = { ...list, prs: [{ pr: 37, by: "Alice", st: "rejected" }] };
  assert.equal(reportedCapacity(next, "alice").waiting, 0);
});
