"""Synthetic contrasts for the offline assertion reader. Run from repository root."""
import io
import json
import unittest

from scripts import assurance as a


class Assurance(unittest.TestCase):
    def test_contrasts(self):
        # One complete normalized assertion per key. A change in one fact must flip the result.
        cases = [
            ('M01', [False, 'step', True, False], 2, False),
            ('M02', [313, 313], 1, 312),
            ('M03', ['accepted', 'proof', True, True, True, True], 1, 'statement'),
            ('M04', [1, 'log 1 '+'0'*64, a.hash_bytes(b'log 1 '+b'0'*64), '0'*64, '0'*64], 1, 'edit'),
            ('M05', [1, 2, 'limited'], 2, 'absence'),
            ('M06', [True, 1, 2, 1], 3, 0),
            ('M07', [8, 8, 1, 1, True], 1, 7),
            ('M08', [True, False], 1, True),
            ('M09', [True, True, False], 2, True),
            ('M10', [1, 2, 'shared', 2, 2], 4, 3),
            ('M11', [100, 105, 10, True], 1, 111),
            ('M12', [3, False], 1, True),
            ('M13', [100, 200, 101, True], 2, 200),
            ('M14', ['proof', 'proof', 'aligned'], 1, 'missing'),
            ('M15', [100, 25, 100, 25], 2, 125),
            ('M16', [1, 1, True, True, 'historical'], 4, 'wrong_path'),
            ('M17', [True, 1, True], 2, False),
            ('M18', [5, 6, 'success'], 2, 'missing'),
            ('M19', [1, 1, True, 1, False], 1, 2),
            ('M20', ['a', 'a', False, True, True], 2, True),
            ('M21', ['ok', True, True, False, 1, 1], 3, True),
            ('M22', [200, True], 0, 503),
        ]
        for rule, fields, idx, change in cases:
            with self.subTest(rule=rule):
                self.assertEqual(a.evaluate(rule, fields), a.OK)
                fields[idx] = change
                self.assertEqual(a.evaluate(rule, fields), a.BAD)

    def test_abstain(self):
        for rule, fields, outcome in [
            ('M03', ['accepted', 'proof', True, True, None, True], a.UNKNOWN),
            ('M05', [3, 2, 'absence'], a.NA),
            ('M06', [True, 3, 2, 0], a.NA),
            ('M10', [1, 2, 'unknown', 2, 2], a.POLICY),
            ('M11', [1, 5, None, True], a.UNKNOWN),
            ('M14', ['missing', 'proof', 'converged'], a.SKEW),
            ('M14', ['missing', 'proof', 'unmatched'], a.SUSPECT),
            ('M16', [1, 1, True, True, 'unresolved'], a.UNKNOWN),
            ('M18', [5, 3, 'missing'], a.NA),
            ('M21', ['lost', True, False, False, 0, 1], a.UNKNOWN),
        ]:
            self.assertEqual(a.evaluate(rule, fields), outcome)

    def test_stream(self):
        rows = [[a.hash_bytes(b'private'), [503, False]]]
        meta = dict(version=1, rule='M22', scope='fixture', generation=1,
                    cutoff=12, observed=14, policy='p1', complete=True, rows=1,
                    source='0'*64, view='1'*64, environment='synthetic')

        def check(data=rows, pin=None, **changes):
            raw = b''.join(a.encode(x) + b'\n' for x in [meta | changes, *data])
            return a.run(io.BytesIO(raw), pin or a.hash_bytes(raw))

        result = check()
        self.assertEqual(result['counts'], {a.BAD: 1})
        self.assertEqual(result, check())
        self.assertNotIn('private', json.dumps(result))
        self.assertEqual(check(complete=False)['state'], a.UNKNOWN)
        self.assertEqual(check([], rows=0)['state'], a.UNKNOWN)
        for report in [check(version=2), check([]), check(pin='0'*64),
                       check(rows*2, rows=2), check(observed=11),
                       check([[rows[0][0], [True, True]]]), check(rows=True),
                       check(rule='M23'), check([[rows[0][0], [200, 'false']]])]:
            self.assertEqual(report['state'], a.FAIL)
        self.assertEqual(a.compare(result, result), a.UNKNOWN)
        self.assertEqual(a.compare(result, check(policy='p2')), a.POLICY)
        self.assertEqual(a.compare(result, check(generation=2))['after'], {a.BAD: 1})
        self.assertEqual(a.compare(result, check([])), a.FAIL)

    def test_domain_boundaries(self):
        for fields, outcome in [
            (['accepted', 'statement', None, None, None, None], a.BAD),
            (['accepted', 'proof', True, True, None, None], a.UNKNOWN),
            (['checked', 'proof', True, True, None, None], a.OK),
            (['queue', 'proof', True, None, None, False], a.BAD),
            (['limited', None, None, None, None, None], a.NA),
        ]:
            self.assertEqual(a.evaluate('M03', fields), outcome)
        self.assertEqual(a.evaluate('M19', [0, 1, True, 0, False]), a.BAD)
        self.assertEqual(a.evaluate('M19', [1, 1, True, 2, False]), a.BAD)
        self.assertEqual(a.evaluate('M21', ['error', True, True, False, 1, 1]), a.BAD)
        self.assertEqual(a.evaluate('M18', [5, 5, 'suppressed']), a.OK)
        self.assertEqual(a.evaluate('M10', [1, 2, 'unknown', 2, 3]), a.BAD)
        with self.assertRaises(ValueError):
            a.decode(b'{"a":1,"a":2}\n')

    def test_partial_facts(self):
        for rule, fields, status in [
            ('M16', [0, 0, True, True, 'exact'], a.NA),
            ('M16', [1, 0, None, None, None], a.BAD),
            ('M14', ['proof', 'proof', 'unmatched'], a.UNKNOWN),
            ('M22', [503, None], a.BAD),
            ('M21', [None, None, None, True, None, None], a.BAD),
            ('M20', [None, None, True, None, True], a.BAD),
            ('M03', ['accepted', 'proof', True, False, None, None], a.BAD),
        ]:
            with self.subTest(rule=rule):
                self.assertEqual(a.evaluate(rule, fields), status)

    def test_sufficient_contradictions(self):
        for rule, fields in [
            ('M06', [True, 100, 10, 2]),
            ('M07', [None, None, 1, 2, None]),
            ('M16', [1, 1, None, None, 'wrong_path']),
            ('M17', [False, 2, False]),
            ('M19', [1, 2, None, None, None]),
            ('M20', ['a', 'b', None, None, True]),
            ('M22', [None, False]),
        ]:
            with self.subTest(rule=rule):
                self.assertEqual(a.evaluate(rule, fields), a.BAD)
        self.assertEqual(a.evaluate('M03', ['queue', None, True, False, None, True]), a.UNKNOWN)
        with self.assertRaises(ValueError):
            a.evaluate('M14', ['proved', 'proof', 'aligned'])
