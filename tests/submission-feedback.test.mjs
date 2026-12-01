import test from 'node:test';
import assert from 'node:assert/strict';
import { feedbackKey, normalizeFeedback, readFeedback, writeFeedback } from '../lib/submission-feedback.ts';

const row = { pr: 17, head: 'a'.repeat(40), by: 'alice', id: 'example', outcome: 'rejected',
  reason: 'Missing prerequisite', run: 'https://github.com/owner/repo/actions/runs/19', at: '2026-12-01T18:00:00Z' };
function memory() {
  const values = new Map();
  return { values, async get(key) { return values.get(key) ?? null; },
    async put(key, value, options) { assert.equal(options, undefined); values.set(key, JSON.parse(value)); },
    async list({ prefix, limit, cursor }) {
      const all = [...values.keys()].filter((key) => key.startsWith(prefix)).sort();
      const start = Number(cursor ?? 0), keys = all.slice(start, start + limit).map((name) => ({ name }));
      return { keys, list_complete: start + keys.length >= all.length, cursor: String(start + keys.length) };
    } };
}
test('immutable feedback is idempotent and survives pending-feed deletion', async () => {
  const kv = memory();
  await writeFeedback(kv, [row]);
  await writeFeedback(kv, [row]);
  assert.equal(kv.values.size, 1);
  assert.deepEqual((await readFeedback(kv, 'ALICE')).submissions, [row]);
  await writeFeedback(kv, [{ ...row, reason: 'different' }]);
  assert.equal(kv.values.size, 2);
  assert.ok([...kv.values.values()].some((value) => value.reason === row.reason));
});
test('pagination is bounded, newest first, and isolated by contributor', async () => {
  const kv = memory();
  await writeFeedback(kv, Array.from({ length: 61 }, (_, i) => ({ ...row, pr: i + 1 })));
  await writeFeedback(kv, [{ ...row, by: 'bob' }]);
  const first = await readFeedback(kv, 'alice');
  assert.equal(first.submissions.length, 50);
  assert.equal(first.submissions[0].pr, 61);
  const second = await readFeedback(kv, 'alice', first.cursor);
  assert.equal(second.submissions.length, 11);
  assert.equal(second.cursor, null);
});
test('an incomplete list read fails visibly instead of hiding feedback', async () => {
  const kv = memory();
  await writeFeedback(kv, [row]);
  kv.get = async () => null;
  await assert.rejects(readFeedback(kv, 'alice'), /incomplete/);
});
test('invalid states, identities, timestamps and untrusted links are refused', async () => {
  assert.deepEqual(normalizeFeedback({ ...row, by: 'ALICE' }), row);
  for (const bad of [{ outcome: 'fault' }, { pr: 0 }, { head: 'wrong' }, { by: '../bob' },
    { reason: '' }, { at: 'invalid' }, { run: 'javascript:alert(1)' }]) {
    assert.equal(normalizeFeedback({ ...row, ...bad }), null);
  }
  assert.notEqual(await feedbackKey(row), await feedbackKey({ ...row, head: 'b'.repeat(40) }));
});
