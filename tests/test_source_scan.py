#!/usr/bin/env python3
"""tools/source_scan.py offline: markers, id parsing, per-problem summary and ranking (no network)."""
import sys
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import source_scan as s  # noqa: E402


def answer(qid, aid, body, score=1, accepted=False, ts=1600000000):
    return {"question_id": qid, "answer_id": aid, "body": body, "score": score, "is_accepted": accepted,
            "owner": {"display_name": "A&amp;B"}, "creation_date": ts}


def comment(post_id, body, score=0, ts=1600000000):
    return {"post_id": post_id, "body": body, "score": score, "owner": {"display_name": "C"}, "creation_date": ts}


class Markers(unittest.TestCase):
    def test_opening_no_and_yes(self):
        self.assertIn("no", s.markers("No, eg. $k$ odd and $N=1$."))
        self.assertIn("no", s.markers(s.plain("<p>The answer is \"no\". Take n = 3.</p>")))
        self.assertIn("yes", s.markers("Yes, that follows."))
        self.assertIn("positive", s.markers("@atenao Yes, that follows."))

    def test_counterexample_and_falsity(self):
        self.assertIn("negative", s.markers("Here is a counterexample: take A = -I."))
        self.assertIn("negative", s.markers("I think Conjecture 2 is false: let X = {1,2}."))
        self.assertIn("negative", s.markers("In either case, no as M_2(1) = 0. The claim fails."))

    def test_no_late_in_a_long_answer_is_not_a_marker(self):
        text = "Here is a sketch of the standard argument. " * 20 + "No other case remains."
        self.assertNotIn("no", s.markers(text))
        self.assertEqual(s.markers("Have you looked at the work of Ibragimov and Maslova?"), [])

    def test_not_an_answer_disclaimer_is_not_a_no(self):
        for text in ("This is not an answer, but it's too long for comments.", "No answer, but an observation and a suggestion.",
                     "This is not a complete answer, but clears up some of the confusion.", "It is not an answer to your question, but",
                     "(This is not an answer to the OP's question 1, only an extended comment"):
            self.assertNotIn("no", s.markers(text), text)
        self.assertIn("no", s.markers("No — not in any useful Diophantine sense."))
        self.assertIn("no", s.markers("This is not true in general: take n = 2."))

    def test_plain_strips_html_and_entities(self):
        self.assertEqual(s.plain("<p>Bj&#248;rn&nbsp;says <b>no</b>.</p>\n"), "Bjørn says no .")


class Ids(unittest.TestCase):
    def test_parse(self):
        self.assertEqual(s.parse_id("mo-364787"), ("mo", 364787))
        self.assertEqual(s.parse_id("mse-12"), ("mse", 12))
        for bad in ("oeis-a000001", "mo-364787.R1.H2", "Erdos1.erdos_1", "mo-"):
            self.assertIsNone(s.parse_id(bad))


class Summary(unittest.TestCase):
    def test_flags_and_order(self):
        r = s.summarize("mo-1", [answer(1, 10, "Have you seen this paper?", score=5),
                                 answer(1, 11, "No. Take the identity.", score=2, accepted=True)],
                        [comment(1, "There are no infinite decreasing sequences, so no gap exists; this is false.")])
        self.assertEqual(r["flags"], ["ACCEPTED", "ANSWER-NO", "COMMENT-NO"])
        self.assertEqual(r["url"], "https://mathoverflow.net/questions/1")
        self.assertTrue(r["replies"][0]["accepted"])  # accepted answer first, then by score
        self.assertEqual(r["replies"][0]["author"], "A&B")
        self.assertEqual(r["replies"][0]["date"], "2020-09-13")

    def test_answer_without_marker(self):
        r = s.summarize("mse-2", [answer(2, 20, "Some partial remarks on the structure.")], [])
        self.assertEqual(r["flags"], ["ANSWERED"])
        self.assertEqual(r["url"], "https://math.stackexchange.com/questions/2")
        self.assertEqual(s.summarize("mo-3", [], [])["flags"], [])

    def test_scan_groups_comments_on_answers_and_ranks(self):
        def fake(site, kind, qids):
            self.assertEqual(site, "mathoverflow")
            if kind == "answers":
                return [answer(5, 50, "Some remarks.")]
            return [comment(50, "Your claim is false, see the counterexample above."), comment(7, "Nice question.")]
        with mock.patch.object(s, "fetch_all", side_effect=fake):
            rows = s.scan(["mo-7", "mo-5", "oeis-a1", "mo-5"])
        self.assertEqual([r["problem"] for r in rows], ["mo-5", "mo-7"])  # the one with a "no" first
        self.assertEqual(rows[0]["flags"], ["COMMENT-NO"])
        self.assertEqual(rows[0]["comments"], 1)
        out = s.show(rows, show_all=False)
        self.assertIn("mo-5\tCOMMENT-NO", out)
        self.assertNotIn("mo-7", out)
        self.assertIn("mo-7", s.show(rows, show_all=True))

    def test_pending_ids(self):
        rows = {"solved": [{"problem_id": "mo-1", "outcome": "pending", "polarity": "disproof"},
                           {"problem_id": "mo-2", "outcome": "known", "polarity": "disproof"},
                           {"problem_id": "mse-3", "outcome": "pending", "polarity": "proof"},
                           {"problem_id": "oeis-a4", "outcome": "pending", "polarity": "disproof"}]}
        with mock.patch.object(s, "fetch", return_value=rows):
            self.assertEqual(s.pending_ids("https://x", "disproof"), ["mo-1"])
            self.assertEqual(s.pending_ids("https://x", "any"), ["mo-1", "mse-3"])


if __name__ == "__main__":
    unittest.main()
