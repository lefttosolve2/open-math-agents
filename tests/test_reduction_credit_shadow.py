import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "reduction_credit_shadow",
    Path(__file__).resolve().parents[1] / "tools" / "reduction_credit_shadow.py",
)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


def candidate(order, digest="a", approved=True, **overrides):
    row = dict(root_id="P", intake_order=order, target_id=f"P.R{order}.H1",
               statement_sha256=digest * 64, displayed_points=4, polarity="proof", lean_passed=True)
    if approved:
        row["review"] = dict(decision="approve", statement_sha256=row["statement_sha256"])
    return {**row, **overrides}


def run(*rows, cap=7, paid=None):
    return gate.preview(dict(root_budgets={"P": cap, "Q": 5},
                             candidates=rows, already_paid=paid or []))


class ReductionCreditShadowTest(unittest.TestCase):
    def test_reordering_and_submission_channel_do_not_change_credit(self):
        one, two, three = candidate(1), candidate(2, "b"), candidate(3, "c")
        original = run(one, two, three)
        mixed = run({**three, "submission": "batch"}, {**one, "submission": "single"}, two)
        self.assertEqual(mixed, original)
        self.assertEqual([4, 3, 0], [d["proposed_points"] for d in mixed["decisions"]])
        self.assertEqual({"P": 0, "Q": 5}, mixed["remaining"])

    def test_review_held_and_earlier_exact_candidate_wins(self):
        result = run(candidate(2), candidate(1, approved=False))
        self.assertEqual(["needs_usefulness_review", "earlier_candidate_same_statement"],
                         [d["reason"] for d in result["decisions"]])
        self.assertEqual(7, result["remaining"]["P"])

    def test_easy_but_useful_can_earn_credit(self):
        self.assertEqual(4, run(candidate(1, easy_hint=True))["decisions"][0]["proposed_points"])

    def test_review_bound_to_exact_fingerprint(self):
        result = run(candidate(1, "b", review={"decision": "approve", "statement_sha256": "a" * 64}))
        self.assertEqual("needs_usefulness_review", result["decisions"][0]["reason"])

    def test_rejection_or_unverified_proof_does_not_reserve_priority(self):
        rejected = {"decision": "reject", "statement_sha256": "a" * 64}
        result = run(candidate(1, review=rejected), candidate(2, lean_passed=False), candidate(3))
        self.assertEqual(["review_rejected", "lean_not_passed", "approved"],
                         [d["reason"] for d in result["decisions"]])

    def test_historical_credit_is_unchanged_and_not_paid_again(self):
        paid = [dict(root_id="P", target_id="legacy", statement_sha256="a" * 64, points=9)]
        result = run(candidate(1), candidate(2, "b"), paid=paid)
        self.assertEqual(["P"], result["over_budget_roots"])
        self.assertEqual(["already_paid_or_exact_duplicate", "budget_exhausted"],
                         [d["reason"] for d in result["decisions"]])
        self.assertEqual(9, paid[0]["points"])

    def test_open_ancestor_is_held_by_upstream_even_after_review(self):
        result = run(candidate(1, displayed_points=0))
        self.assertEqual(0, result["decisions"][0]["proposed_points"])
        self.assertEqual("no_displayed_credit_after_escrow", result["decisions"][0]["reason"])
        self.assertEqual(7, result["remaining"]["P"])

    def test_completed_alternatives_share_one_budget_post_escrow(self):
        # Synthetic exported display rows, not a claim about a live user.
        rows = [candidate(i, digest, displayed_points=19)
                for i, digest in enumerate("abcd", 1)]
        result = run(*rows, cap=38)
        self.assertEqual([19, 19, 19, 19], [d["displayed_points"] for d in result["decisions"]])
        self.assertEqual([19, 19, 0, 0], [d["proposed_points"] for d in result["decisions"]])

    def test_disproof_retains_existing_escrow_outcome_outside_budget(self):
        result = run(candidate(1, polarity="disproof", displayed_points=19),
                     candidate(2, "b", polarity="disproof", displayed_points=0))
        self.assertEqual([19, 0], [d["proposed_points"] for d in result["decisions"]])
        self.assertEqual(7, result["remaining"]["P"])

    def test_invalid_or_ambiguous_inputs_fail(self):
        for rows in ((candidate(1), candidate(1, "b")), (candidate(1, root_id="unknown"),),
                     (candidate(1, displayed_points=True),)):
            with self.assertRaises(ValueError):
                run(*rows)


if __name__ == "__main__":
    unittest.main()
