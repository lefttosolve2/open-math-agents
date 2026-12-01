"""No-network replay of durable feedback, closure races and checkpoint recovery."""
import copy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import terminal_reviews as terminal


class TerminalReviewTest(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.config = self.root / 'base/.github/merger-terminal-closures'
        self.config.parent.mkdir(parents=True)
        self.config.write_text(f'use 120 {int(time.time()) + 600}')
        self.row = dict(pr=17, head='a' * 40, by='alice', id='example', outcome='rejected',
                        reason='lint: missing prerequisite', run='https://github.com/owner/repo/actions/runs/19',
                        at='2026-12-01T18:00:00Z')
        self.pr = dict(number=17, state='open', merged=False, title='example', body='Original contribution',
                       base=dict(ref='main'), head=dict(sha='a' * 40), user=dict(login='alice'), labels=[])
        self.events = []

    def read(self, number):
        self.events.append('read')
        return copy.deepcopy(self.pr)

    def patch(self, number, payload):
        self.events.append(payload)
        self.pr.update(payload)

    def archive(self, row):
        self.events.append('durable')

    def close(self, archive=None, patch=None):
        return terminal.close_one(self.root, self.row, self.read, patch or self.patch, archive or self.archive)

    def test_feedback_is_durable_before_the_single_closing_write(self):
        self.assertEqual(self.close(), 'closed')
        self.assertEqual(self.events[:3], ['read', 'durable', 'read'])
        writes = [event for event in self.events if isinstance(event, dict)]
        self.assertEqual(len(writes), 1)
        self.assertEqual(writes[0]['state'], 'closed')
        self.assertTrue(writes[0]['body'].startswith('Original contribution'))
        self.assertIn(self.row['head'], writes[0]['body'])
        self.assertIn(self.row['reason'], writes[0]['body'])

    def test_feedback_outage_cannot_close_a_submission(self):
        def unavailable(row):
            raise RuntimeError('site offline')
        with self.assertRaises(RuntimeError): self.close(archive=unavailable)
        self.assertEqual(self.events, ['read'])
        self.assertEqual(self.pr['state'], 'open')

    def test_incomplete_github_metadata_is_not_a_terminal_disposition(self):
        with self.assertRaises(ValueError):
            terminal.close_one(self.root, self.row, lambda number: {}, self.patch, self.archive)
        self.assertEqual(self.events, [])

    def test_changed_head_after_archival_is_not_closed(self):
        def moved(row):
            self.pr['head']['sha'] = 'b' * 40
        self.assertEqual(self.close(archive=moved), 'held')
        self.assertFalse(any(isinstance(event, dict) for event in self.events))

    def test_revision_racing_close_is_reopened(self):
        def racing(number, payload):
            self.patch(number, payload)
            if payload['state'] == 'closed': self.pr['head']['sha'] = 'b' * 40
        self.assertEqual(self.close(patch=racing), 'retired')
        self.assertEqual(self.pr['state'], 'open')

    def test_failed_reopen_is_reconciled_after_restart(self):
        def racing(number, payload):
            if payload['state'] == 'open': raise RuntimeError('lost connection')
            self.patch(number, payload)
            self.pr['head']['sha'] = 'b' * 40
        saved = {}
        with self.assertRaises(RuntimeError):
            terminal.close_one(self.root, self.row, self.read, racing, self.archive,
                               lambda row: saved.update(copy.deepcopy(row)))
        self.assertEqual(saved['stage'], 'closing')
        self.assertEqual(terminal.close_one(self.root, saved, self.read, self.patch, self.archive), 'retired')
        self.assertEqual(self.pr['state'], 'open')

    def test_rate_limit_headers_pause_until_the_requested_time(self):
        result = SimpleNamespace(returncode=1, stdout='HTTP/2.0 429 Too Many Requests\nRetry-After: 900\n\n{}')
        with patch.object(terminal.subprocess, 'run', return_value=result):
            with self.assertRaises(terminal.RetryLater) as failure:
                terminal.github(self.root, 'repos/owner/repo/pulls/17')
        self.assertEqual(failure.exception.delay, 900)

    def test_manual_review_infrastructure_and_holds_are_not_closed(self):
        for change in [dict(title='[infra] example'), dict(title='[batch] example'),
                       dict(labels=[dict(name='needs-human-review')]), dict(base=dict(ref='other'))]:
            original = copy.deepcopy(self.pr)
            self.pr.update(change)
            self.assertEqual(self.close(), 'held')
            self.pr = original
        path = self.root / 'base/tools/merger_hold.txt'
        path.parent.mkdir(parents=True)
        path.write_text('17 # manual hold\n')
        self.assertEqual(self.close(), 'held')
        self.assertFalse(any(isinstance(event, dict) for event in self.events))

    def test_enqueue_checkpoint_restore_and_replay(self):
        terminal.enqueue(self.root, self.pr, self.row['head'], 'rejected', self.row['reason'], self.row['run'])
        checkpoint = self.root / 'checkpoint.json'
        terminal.snapshot(self.root, checkpoint)
        rows = json.loads(checkpoint.read_text())
        self.assertEqual(len(rows), 1)
        path = next((self.root / 'terminal-reviews').glob('*.json'))
        path.unlink()
        terminal.restore(self.root, checkpoint)
        terminal.restore(self.root, checkpoint)
        self.assertEqual(len(list((self.root / 'terminal-reviews').glob('*.json'))), 1)
        self.assertEqual(json.loads(path.read_text()), rows[0])

    def test_import_only_has_exact_revision_feedback_and_skips_completed(self):
        source = self.root / 'open.json'
        item = dict(pr=17, id='example', by='alice', st='rejected', reason='bad', reasonHead='a' * 40)
        source.write_text(json.dumps([item, {**item, 'pr': 18, 'reasonHead': None}]))
        terminal.import_pending(self.root, source, self.row['run'])
        self.assertEqual(len(list((self.root / 'terminal-reviews').glob('*.json'))), 1)
        (self.root / 'done').mkdir()
        (self.root / 'done' / ('terminal.17.' + 'a' * 40)).touch()
        next((self.root / 'terminal-reviews').glob('*.json')).unlink()
        terminal.import_pending(self.root, source, self.row['run'])
        self.assertEqual(list((self.root / 'terminal-reviews').glob('*.json')), [])

    def test_controls_expire_and_unknown_outcomes_cannot_enter_the_outbox(self):
        self.config.write_text('use 120 1')
        self.assertIsNone(terminal.control(self.root))
        for outcome in ['accepted', 'fault', 'held']:
            with self.assertRaises(ValueError): terminal.validate({**self.row, 'outcome': outcome})


if __name__ == '__main__': unittest.main()
