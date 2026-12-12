"""Run from any directory via python3 -I -B test_evaluate_eta.py."""
import json
from pathlib import Path
import runpy
import unittest

here = Path(__file__).resolve().parent
evaluate = runpy.run_path(str(here / "evaluate_eta.py"))["evaluate"]


def read(name):
    return [json.loads(line) for line in (here / name).read_text().splitlines()]


class ForecastTest(unittest.TestCase):
    def setUp(self):
        self.f = read("forecasts.jsonl")
        self.o = read("outcomes.jsonl")

    def test_scoring_and_censoring(self):
        report = evaluate(self.f, reversed(self.o), 1000, 3000)
        m = report["overall"]
        self.assertEqual((m["eligible"], m["coverage"], m["scored"]), (5, .8, 2))
        self.assertEqual((m["mae"], m["p90_ae"], m["bias"]), (2, 2, 0))
        self.assertEqual((m["resolved_plus_unresolved"], m["mae_lower_bound"]), (3, 8))
        high = report["by"]["load"]["high"]
        self.assertEqual(high["mae_lower_bound"], 20)
        self.assertIsNone(high["mae"])
        self.assertEqual(high["quoted_events"], {"unresolved": 1, "superseded": 1})
        self.assertEqual(high["events"]["withdrawn"], 1)

    def test_suppression_is_unscored(self):
        report = evaluate([dict(f, minutes=None) for f in self.f], self.o, 1000, 3000)
        self.assertEqual(report["overall"]["coverage"], 0)
        self.assertIsNone(report["overall"]["mae_lower_bound"])
        self.assertIsNone(report["overall"]["p95_ae"])

    def test_existing_decision_never_counts_as_zero_wait(self):
        self.o[0]["time_s"] = 950
        m = evaluate(self.f, self.o, 1000, 3000)["overall"]
        self.assertEqual(m["quoted_events"]["stale"], 1)
        self.assertEqual(m["scored"], 1)

    def test_unpaired_and_duplicate_revisions_rejected(self):
        for f, o in [(self.f[1:], self.o), (self.f, self.o[:-1]), ([], []),
                     (self.f*2, self.o), (self.f, self.o*2)]:
            with self.assertRaises(ValueError):
                evaluate(f, o, 1000, 3000)

    def test_publication_time_is_immutable(self):
        self.f[1]["snapshot_s"] += 1
        with self.assertRaises(ValueError):
            evaluate(self.f, self.o, 1000, 3000)

    def test_bad_chronology_and_nonfinite_quotes_rejected(self):
        for bad in [dict(issued_s=999), dict(snapshot_s=1200), dict(filed_s=9999),
                    dict(minutes=-1), dict(minutes=float("nan")), dict(minutes=True)]:
            with self.assertRaises(ValueError):
                evaluate([dict(self.f[0], **bad)], self.o[:1], 1000, 3000)
        for bad in [dict(time_s=5000), dict(event="closed"), dict(event="unresolved", time_s=990)]:
            with self.assertRaises(ValueError):
                evaluate(self.f[:1], [dict(self.o[0], **bad)], 1000, 3000)


if __name__ == "__main__":
    unittest.main()
