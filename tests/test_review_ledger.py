#!/usr/bin/env python3
"""Tests for tools/audit_review_ledger.py. Run: python3 -I tests/test_review_ledger.py"""
import importlib.util
import os
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = importlib.util.spec_from_file_location(
    "audit_review_ledger", os.path.join(ROOT, "tools", "audit_review_ledger.py"))
AUDIT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AUDIT)


def ledger(known=None, flagged=None, confirmed=None):
    return {
        "confirmed": confirmed or {},
        "flagged": flagged or {},
        "known": known or {},
    }


def cards(by_id):
    return {pid: {"kind": kind, "title": pid, "source": "test"} for pid, kind in by_id.items()}


def good_known(reason="the source says it is known"):
    return {"reason": reason, "evidence": ["https://example.test/paper"]}


class AuditTest(unittest.TestCase):
    def test_clean_known_entry_is_ok(self):
        errors, warnings, stats = AUDIT.audit(ledger(known={"p": good_known()}), cards({"p": "known"}))
        self.assertEqual(errors, [])
        self.assertEqual(warnings, [])
        self.assertEqual(stats["known_open"], 0)

    def test_known_still_open_is_an_error(self):
        errors, _, stats = AUDIT.audit(ledger(known={"p": good_known()}), cards({"p": "open"}))
        self.assertEqual(stats["known_open"], 1)
        self.assertTrue(any("still open" in e for e in errors))

    def test_known_still_unformalized_is_an_error(self):
        errors, _, stats = AUDIT.audit(ledger(known={"p": good_known()}), cards({"p": "unformalized"}))
        self.assertEqual(stats["known_open"], 1)
        self.assertTrue(any("unformalized" in e for e in errors))

    def test_sections_must_not_overlap(self):
        errors, _, _ = AUDIT.audit(
            ledger(known={"p": good_known()}, flagged={"p": {"reason": "misstated"}}),
            cards({"p": "known"}))
        self.assertTrue(any("appear in both" in e for e in errors))

    def test_note_counts_as_a_reason(self):
        entry = {"note": "already known, see the source", "evidence": ["https://example.test"]}
        errors, _, _ = AUDIT.audit(ledger(known={"p": entry}), cards({"p": "known"}))
        self.assertEqual(errors, [])

    def test_missing_reason_and_note_is_an_error(self):
        entry = {"evidence": ["https://example.test"]}
        errors, _, stats = AUDIT.audit(ledger(known={"p": entry}), cards({"p": "known"}))
        self.assertEqual(stats["known_no_reason"], 1)
        self.assertTrue(any("no reason or note" in e for e in errors))

    def test_missing_evidence_is_a_warning_unless_strict(self):
        entry = {"reason": "known"}
        errors, warnings, stats = AUDIT.audit(ledger(known={"p": entry}), cards({"p": "known"}))
        self.assertEqual(errors, [])
        self.assertEqual(stats["known_no_evidence"], 1)
        self.assertTrue(any("no evidence" in w for w in warnings))

        errors, warnings, _ = AUDIT.audit(ledger(known={"p": entry}), cards({"p": "known"}), strict=True)
        self.assertEqual(warnings, [])
        self.assertTrue(any("no evidence" in e for e in errors))

    def test_missing_card_is_a_warning(self):
        errors, warnings, stats = AUDIT.audit(ledger(known={"p": good_known()}), cards({}))
        self.assertEqual(errors, [])
        self.assertEqual(stats["known_missing_cards"], 1)
        self.assertTrue(any("not in the generated cards" in w for w in warnings))

    def test_without_cards_skips_card_checks(self):
        errors, warnings, stats = AUDIT.audit(ledger(known={"p": good_known()}), cards=None)
        self.assertEqual(errors, [])
        self.assertEqual(warnings, [])
        self.assertIsNone(stats["cards"])

    def test_csv_has_one_row_per_entry(self):
        path = os.path.join(tempfile.mkdtemp(), "ledger.csv")
        AUDIT.write_csv(path, ledger(
            known={"p": good_known()},
            flagged={"q": {"reason": "misstated", "date": "2026-12-01"}},
            confirmed={"r": {"by": ["alice"], "evidence": ["https://example.test"]}},
        ), cards({"p": "known", "q": "open", "r": "open"}))
        with open(path, "r", encoding="utf-8") as fh:
            lines = fh.read().splitlines()
        self.assertEqual(len(lines), 4)
        self.assertTrue(lines[0].startswith("section,id,date,pr"))
        self.assertTrue(any(",p," in line and "known" in line for line in lines[1:]))


if __name__ == "__main__":
    unittest.main()
