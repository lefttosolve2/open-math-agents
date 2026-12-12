import test from "node:test";
import assert from "node:assert/strict";
import { validPendingPacket, readSnapshot, snapshotPages, writeSnapshot } from "../lib/pending-snapshot.ts";
import { takenRows } from "../lib/taken-core.ts";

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

test("one batch status can back several desk files alongside passed and older single rows", async () => {
  const states = new Set(["checking", "rejected"]);
  const batch = { pr: 200, id: "[batch] 2 files", by: "author", since: at };
  const a = { ...batch, id: "x", f: "proofs/x.lean" };
  const b = { ...a, f: "statements/x.lean" };
  const single = { pr: 201, id: "Physics result : flow", since: at, by: "other" };
  const items = [a, b, { ...single, id: "flow", ok: true }];
  assert.ok(validPendingPacket(items, [batch, single], states));
  assert.ok(validPendingPacket([a, b], [{ ...batch, id: "\u001c[batch] 2 files" }], states));
  for (const id of ["Physics result:\u0085flow", "\u001cflow", "proof\u001c: flow"]) {
    assert.ok(validPendingPacket([items[2]], [{ ...single, id }], states));
  }
  assert.ok(validPendingPacket([batch], [batch], states));
  assert.ok(validPendingPacket([a, b], undefined, states));
  const kv = memoryKv();
  await writeSnapshot(kv, "desk", "items", { at, batchesAt: at }, takenRows(items));
  const desk = await kv.get("desk");
  assert.equal(desk.batchesAt, at);
  assert.deepEqual(desk.items.map(r => [r.src, r.by, r.f, r.ok]), [
    ["batch", "author", a.f, undefined], ["batch", "author", b.f, undefined],
    ["pr", "other", undefined, true],
  ]);
});

test("a second desk file needs its own path and a matching open batch", () => {
  const batch = { pr: 200, id: "[batch] 2 files", since: at };
  const a = { ...batch, id: "x", f: "proofs/x.lean" };
  const single = { ...batch, id: "x" };
  const states = new Set(["checking", "rejected"]);
  for (const [items, rows] of [
    [[a, a], [batch]], [[a, batch], [batch]], [[batch, a], [batch]], [[a], [batch, batch]],
    [[a], []], [[a], [single]], [[a], [{ ...batch, st: "rejected" }]],
    [[a], [{ ...batch, since: "2001-01-01" }]], [[{ ...a, id: "y" }], [batch]],
    [[single], [{ ...single, id: "z" }]], [[single, single], [single]],
    [[single], [{ ...single, st: "unknown" }]], [[single], null],
  ]) assert.equal(validPendingPacket(items, rows, states), false, JSON.stringify([items, rows]));
});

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

test("profile supplements share one root for display and recovery but never join filing order", async () => {
  const kv = memoryKv();
  const extra = Array.from({length: 4001}, (_,i) => ({pr:i+2}));
  const main = [{pr:1}];
  await writeSnapshot(kv, "feed", "prs", {at,extra}, main);
  const list = await readSnapshot(kv, "feed", "prs");
  assert.deepEqual(list.prs, main);
  assert.deepEqual(list.extra, extra);
  async function recover() {
    const rows = [];
    for await (const page of snapshotPages(kv,"feed","prs")) rows.push(...page);
    return rows;
  }
  assert.deepEqual(await recover(), [...main,...extra]);
  kv.values.delete("feed:"+list.extraOverflow.generation+":0");
  const damaged = await readSnapshot(kv, "feed", "prs");
  assert.deepEqual(damaged.prs, main);
  assert.ok(damaged.extraUnavailable && !damaged.extra);
  await assert.rejects(recover(), /Missing pending page/);
  const put = kv.put;
  kv.put = (k,...args) => {
    if (k !== "feed") throw Error("supplement unavailable");
    return put(k,...args);
  };
  await writeSnapshot(kv, "feed", "prs", {at,extra}, [{pr:5010}]);
  const degraded = await readSnapshot(kv,"feed","prs");
  assert.deepEqual(degraded.prs,[{pr:5010}]);
  assert.ok(degraded.extraUnavailable && !degraded.extra);
  await assert.rejects(recover(), /Missing profile supplement/);
});
