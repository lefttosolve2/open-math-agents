import test from "node:test";
import assert from "node:assert/strict";
import { SupersededPublication, validPendingPacket, readSnapshot, snapshotPages, writePublication, writeSnapshot } from "../lib/pending-snapshot.ts";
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

const publish = (kv, items, prs = items, time = at) =>
  writePublication(kv, "status", "desk", { at: time, items }, { at: time }, prs);

test("only the status commit changes the pair, even when a write fails", async () => {
  const kv = memoryKv();
  const a = await publish(kv, [1]);
  const rows = Array.from({ length: 20_001 }, (_, i) => i + 2);
  const writes = [];
  const copy = () => {
    const next = memoryKv();
    for (const [k,v] of kv.values) next.values.set(k,v);
    return next;
  };
  const full = copy();
  await publish({ ...full, put(key, ...args) {
    writes.push(key);
    return full.put(key, ...args);
  } }, rows);
  const commit = writes.indexOf("status");
  assert.ok(commit > 1 && writes.at(-1) === "desk");
  for (let fail = 0; fail < writes.length; fail++) {
    const interrupted = copy();
    let i = 0;
    const attempt = publish({ ...interrupted, put(key, ...args) {
      if (i++ === fail) throw new Error("interrupted");
      return interrupted.put(key, ...args);
    } }, rows);
    if (fail <= commit) await assert.rejects(attempt, /interrupted/);
    else assert.equal((await attempt).mirrored, false);
    const list = await readSnapshot(interrupted, "status", "prs");
    assert.equal(list.publication === a.publication, fail <= commit);
    assert.deepEqual(list.prs, fail <= commit ? [1] : rows);
    assert.deepEqual(list.desk.items, list.prs);
  }
});

test("both feeds fall back together on missing pages or a truncated manifest", async () => {
  const kv = memoryKv();
  const a = await publish(kv, ["hold"], ["first"]);
  const b = await publish(kv, Array(4001).fill("new"), Array(20_001).fill("second"));
  const root = await kv.get("status");
  assert.equal(root.overflow.generation, b.publication);
  for (const missing of ["desk:" + root.desk.overflow.generation + ":0", "status:" + b.publication + ":0"]) {
    const reader = { ...kv, get: k => k === missing ? null : kv.get(k) };
    const prior = await readSnapshot(reader, "status", "prs");
    assert.equal(prior.publication, a.publication);
    assert.deepEqual(prior.desk.items, ["hold"]);
    assert.deepEqual(prior.prs, ["first"]);
  }
  const truncated = { ...kv, get: async () => ({ ...root, overflow: undefined }) };
  await assert.rejects(snapshotPages(truncated, "status", "prs").next(), /Invalid status manifest/);
  for (const mutate of [s => delete s.overflow, s => delete s.desk.overflow,
    s => s.statusCount++, s => s.desk.count++, s => s.desk.at = "other",
    s => s.desk.overflow.generation = a.publication, s => s.overflow.generation = a.publication]) {
    const damaged = structuredClone(root);
    mutate(damaged);
    const reader = { ...kv, get: k => k === "status" ? damaged : kv.get(k) };
    assert.equal((await readSnapshot(reader, "status", "prs")).publication, a.publication);
  }
});

test("an incomplete pair never rolls back to an expired or unpaired list", async () => {
  for (const legacy of [true, false]) {
    const kv = memoryKv();
    if (legacy) await writeSnapshot(kv, "status", "prs", { at }, [1]);
    else await publish(kv, [1], [1], new Date(Date.now() - 7201_000).toISOString());
    await publish(kv, Array(4001).fill(2), [2]);
    const root = await kv.get("status");
    kv.values.delete("desk:" + root.desk.overflow.generation + ":0");
    await assert.rejects(readSnapshot(kv, "status", "prs"), /Missing pending page/);
  }
});

test("a delayed upload cannot replace an already visible newer pair", async () => {
  const kv = memoryKv();
  const newer = await publish(kv, [2]);
  await assert.rejects(publish(kv, [1], [1], new Date(Date.parse(at) - 1000).toISOString()), /Superseded/);
  for (const key of ["status","desk"]) assert.equal((await kv.get(key)).publication, newer.publication);
});

test("display reads never fetch desk overflow or expose a partial desk", async () => {
  const kv = memoryKv();
  await publish(kv, Array(4001).fill("hold"), ["status"]);
  const reads = [];
  const reader = { ...kv, get(key) { reads.push(key); return kv.get(key); } };
  const display = await readSnapshot(reader, "status", "prs", "display");
  assert.deepEqual(reads, ["status"]);
  assert.deepEqual(display.prs, ["status"]);
  assert.equal(display.desk, undefined);
  const pair = await readSnapshot(reader, "status", "prs");
  assert.equal(display.publication, pair.publication);
  assert.equal(pair.desk.items.length, 4001);
});

// Exercise the actual single-row SQL with two callers and independent KV reads.
async function orderedStore(t) {
  const { DatabaseSync } = await import("node:sqlite");
  const { readFileSync } = await import("node:fs");
  const { publicationOrder } = await import("../lib/pending-order.ts");
  const db = new DatabaseSync(":memory:");
  t.after(() => db.close());
  db.exec(readFileSync(new URL("../migrations/pending-publications/0001.sql", import.meta.url), "utf8"));
  const connection = { prepare(sql) {
    const stmt = db.prepare(sql);
    return { first: async () => stmt.get(), bind: (...args) => ({ first: async () => stmt.get(...args) }) };
  }};
  const kv = memoryKv();
  return { db, access: () => ({ ...kv, order: publicationOrder(connection) }) };
}

const orderedPublish = (kv, ticket, rows) =>
  writePublication(kv, "status", "desk", {at, items: rows}, {at}, rows, ticket);

test("a delayed cross-runner commit and replay cannot replace the winning pair", async t => {
  const { access } = await orderedStore(t);
  const a = access(), b = access();
  const first = await orderedPublish(a, await a.order.reserve(), [1]);
  const ticket = await a.order.reserve();
  const staged = Promise.withResolvers(), resume = Promise.withResolvers();
  const slow = orderedPublish({ ...a, order: { ...a.order, async commit(...args) {
    staged.resolve();
    await resume.promise;
    return a.order.commit(...args);
  }}}, ticket, [2]);
  await staged.promise;
  assert.equal((await readSnapshot(b, "status", "prs")).publication, first.publication);
  const winner = await b.order.reserve();
  const last = await orderedPublish(b, winner, [3]);
  resume.resolve();
  await assert.rejects(slow, SupersededPublication);
  await assert.rejects(orderedPublish(b, winner, [4]), SupersededPublication);
  const read = await readSnapshot(access(), "status", "prs");
  assert.deepEqual([read.prs, read.desk.items], [[3],[3]]);
  assert.equal(read.publication, last.publication);
  assert.equal(a.values.has("status"), false);
  assert.equal(a.values.has("desk"), false);
  assert.equal((await a.order.head()).previous_id, first.publication);
});

test("ordered fallback uses the prior pair even if the entire root arrives late", async t => {
  const { access } = await orderedStore(t);
  const kv = access();
  const old = await orderedPublish(kv, await kv.order.reserve(), [1]);
  const current = await orderedPublish(kv, await kv.order.reserve(), Array(20_001).fill(2));
  for (const missing of ["status:" + current.publication + ":root", "status:" + current.publication + ":0",
      "desk:" + current.publication + ":0"]) {
    const next = { ...access(), get: k => k === missing ? null : kv.get(k) };
    const pair = await readSnapshot(next, "status", "prs");
    assert.equal(pair.publication, old.publication);
    assert.deepEqual(pair.desk.items, [1]);
    const display = await readSnapshot(next, "status", "prs", "display");
    assert.equal(display.publication, missing.startsWith("desk:") ? current.publication : old.publication);
    if (missing.startsWith("status:")) {
      await assert.rejects(async () => { for await (const _ of snapshotPages(next, "status", "prs")) {} });
    }
  }
  await writeSnapshot(kv, "notes", "others", { at, publication: current.publication }, [2]);
  await writeSnapshot(kv, "notes", "others", { at, publication: old.publication }, [1]);
  assert.deepEqual((await readSnapshot(kv, "notes", "others")).others, [2]);
});

test("expired or missing reservations and unavailable ordering never downgrade to mutable roots", async t => {
  const { access, db } = await orderedStore(t);
  const kv = access();
  await publish({ ...kv, order: undefined }, [9]);
  assert.equal(await readSnapshot(kv, "status", "prs"), null);
  assert.equal(await readSnapshot(kv, "desk", "items"), null);
  await assert.rejects(orderedPublish(kv, undefined, [1]), /mode mismatch/);
  const ticket = await kv.order.reserve();
  db.exec("UPDATE pending_head SET expires = 0");
  await assert.rejects(orderedPublish(kv, ticket, [2]), SupersededPublication);
  await assert.rejects(orderedPublish({ ...kv, order: undefined }, ticket, [3]), /mode mismatch/);
  db.exec("DELETE FROM pending_head");
  await assert.rejects(readSnapshot(kv, "status", "prs"), /Missing pending publication state/);
  await assert.rejects(kv.order.reserve(), /Missing pending publication state/);
});
