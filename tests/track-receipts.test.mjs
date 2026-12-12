import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import { D1SubmitStore, SCHEMA, SECOND_TRY_NOTE } from "../lib/submitstore.ts";

function fixture(t, seed) {
  const db = new DatabaseSync(":memory:");
  t.after(() => db.close());
  if (seed) {
    for (const sql of SCHEMA) db.exec(sql);
    const submission = db.prepare("INSERT INTO sub_submissions VALUES (?, ?, '2026-12-12', '', '', '', '', '', 1, 1, '', '[]')");
    const receipt = db.prepare("INSERT INTO sub_receipts VALUES (?, '2026-12-12', ?, 'proofs/X.lean', '', '', ?, '', '', '')");
    seed(db, (id, handle = "Alice") => submission.run(id, handle), (seq, id, handle = "Alice") => receipt.run(seq, handle, id));
  }
  db.exec("PRAGMA query_only = ON");
  return new D1SubmitStore({
    prepare(sql) {
      assert.match(sql, /^SELECT /);
      const stmt = db.prepare(sql);
      return { bind: (...args) => ({ all: () => ({ results: stmt.all(...args) }), first: () => stmt.get(...args) ?? null }) };
    },
  });
}

test("read-only tracker preserves the public receipt states and selects an exact sequence", async t => {
  const store = fixture(t, (db, add, receive) => {
    add("a");
    for (const seq of [1, 3, 4, 5, 6, 7]) receive(seq, "a");
    db.exec(`INSERT INTO sub_queue(seq, submission, state, reason, landed_sha, updated_at) VALUES
      (1,'a','claimed','internal',NULL,''), (3,'a','queued','internal',NULL,''),
      (4,'a','landed','internal','abc',''), (5,'a','rejected','check failed',NULL,''),
      (6,'a','quarantined','on hold',NULL,'');
      INSERT INTO sub_slow(seq, n, at) VALUES (3,1,'')`);
  });
  assert.equal(await store.trackReceipts(2), null);
  const all = await store.trackReceipts("a");
  assert.deepEqual(all.receipts.map(r => [r.seq, r.state, r.reason, r.landed]), [
    [1, "queued", undefined, undefined], [3, "queued", SECOND_TRY_NOTE, undefined],
    [4, "landed", undefined, "abc"], [5, "rejected", "check failed", undefined],
    [6, "quarantined", "on hold", undefined], [7, undefined, undefined, undefined],
  ]);
  assert.deepEqual(await store.trackReceipts(4), { id: "a", receipts: [all.receipts[2]] });
});

test("empty intake is distinct from a missing submission", async t => {
  const store = fixture(t, (_, add) => add("empty"));
  assert.deepEqual(await store.trackReceipts("empty"), { id: "empty", receipts: [] });
  assert.equal(await store.trackReceipts("absent"), null);
  assert.deepEqual(await store.recentReceipts("Alice"), []);
});

test("profile reads only the 20 most recent submissions per owner even on tied clocks", async t => {
  const store = fixture(t, (_, add, receive) => {
    for (let seq = 1; seq <= 21; seq++) {
      add(String(seq));
      if (seq !== 20) receive(seq, String(seq));
    }
    add("b", "Bob");
    receive(22, "b", "Bob");
  });
  const rows = await store.recentReceipts("aLiCe");
  assert.equal(rows.length, 19);
  assert.equal(rows[0].seq, 21);
  assert.equal(rows.at(-1).seq, 2);
});

test("a cold uninitialized database stays unavailable without a schema write", async t => {
  const store = fixture(t);
  await assert.rejects(store.recentReceipts("Alice"), /no such table/);
  await assert.rejects(store.trackReceipts(1), /no such table/);
});
