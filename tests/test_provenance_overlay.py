"""Synthetic frozen export. No downloads or live publisher writes."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from scripts import provenance_overlay as overlay


def digest(b):
    return hashlib.sha256(b).hexdigest()


def encode(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()


def member(event="x", number=91):
    return dict(event=event, member="7"*40, head="8"*40, landing="9"*40,
                parent="6"*40, before_path=None, before_blob=None,
                kind="addition", route="pr", revision_PR=number, accepted=True, continuous=True)


class TestOverlay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.pin = dict(schema=1, dataset_revision="1"*40, source_commit="2"*40,
                        cutoff_utc="2025-01-01T00:00:00Z", policy="pending",
                        shard_sha256=[digest(b"frozen base")],
                        classes=dict(statement=1, other=1, exact=1, missing_numbered=1))
        self.ledger = [
            "proofs/a.lean\t" + "3"*40 + "\t10\tstatement\t" + "4"*40,
            "reductions/b.lean\t" + "3"*40 + "\t11\tother\t" + "5"*40,
            "proofs/c.lean\t" + "3"*40 + "\t91\texact\t" + "7"*40,
            "proofs/d.lean\t" + "3"*40 + "\t\tmissing_numbered\t",
        ]
        self.reviews = [
            dict(path=line.split("\t")[0], blob="3"*40, exported_PR=10+i,
                 cited_change=str(i+4)*40, gap="lineage_gap", candidates=[])
            for i, line in enumerate(self.ledger[:2])
        ]

    def build(self, output="output", repin=True):
        header = "path\tblob\tPR\tstatus\tlinked_commits\n"
        data = (header + "\n".join(self.ledger) + "\n").encode()
        reviews = b"".join(map(encode, self.reviews))
        if repin:
            self.pin.update(ledger_sha256=digest(data), reviews_sha256=digest(reviews))
        (self.root/"pin").write_bytes(encode(self.pin))
        (self.root/"ledger").write_bytes(data)
        (self.root/"reviews").write_bytes(reviews)
        out = self.root/output
        overlay.build(self.root/"pin", self.root/"ledger", self.root/"reviews", out)
        files = {f.name: f.read_bytes() for f in out.iterdir()}
        manifest = json.loads(files["manifest.json"])
        for name in ("overlay.jsonl", "advisory.txt"):
            self.assertEqual(digest(files[name]), manifest["sha256"][name])
        self.assertEqual(manifest["included"], 2)
        self.assertEqual(manifest["excluded"], 2)
        return [json.loads(row) for row in files["overlay.jsonl"].splitlines()]

    def test_wrong_links_withheld_without_inventing_replacements(self):
        rows = self.build()
        self.assertEqual([x["path"] for x in rows], ["proofs/a.lean", "reductions/b.lean"])
        for row in rows:
            self.assertEqual(row["reason"], "policy_pending")
            self.assertEqual(row["disposition"], "unresolved")
            self.assertIsNone(row["landing"])
            self.assertIsNone(row["revision_PR"])
            self.check_view(row, None)
        self.ledger.reverse()
        self.reviews.reverse()
        self.build("again")
        for f in (self.root/"output").iterdir():
            self.assertEqual(f.read_bytes(), (self.root/"again"/f.name).read_bytes())
        with self.assertRaises(FileExistsError):
            self.build()

    def check_view(self, row, expected):
        for credit, handles in [(None, []), ("@A @B @A", ["A", "B", "A"])]:
            raw = dict(file=row["path"], pull_request=row["exported_PR"],
                       pull_request_url=overlay.url(row["exported_PR"]),
                       credit=credit, credited_handles=handles, proof="untouched")
            before = encode(raw)
            view = overlay.join(raw, self.pin["dataset_revision"], row["blob"], row)
            self.assertEqual(encode(raw), before)
            self.assertEqual(view, dict(raw, pull_request=expected,
                                        pull_request_url=overlay.url(expected),
                                        allow_pr_author_fallback=False))
            with self.assertRaises(ValueError):
                overlay.join(raw, "f"*40, row["blob"], row)

    def test_mixed_batch_direct_and_edited_move(self):
        self.pin["policy"] = "snapshot_revision"
        a, b = self.reviews
        first = member()
        second = member("y")
        second.update(kind="move", before_path="proofs/old.lean", before_blob="a"*40)
        a.update(gap=None, candidates=[first, first.copy()])
        b.update(gap=None, candidates=[second])
        for row in self.build():
            self.assertEqual(row["disposition"], "verified_pr")
            self.check_view(row, 91)
        second.update(accepted=False)
        self.assertEqual(self.build("mixed")[1]["reason"], "missing_acceptance")
        first.update(revision_PR=None, route="direct", kind="edit", before_path=a["path"], before_blob="a"*40)
        a["candidates"] = [first]
        direct = self.build("direct")[0]
        self.assertEqual(direct["disposition"], "verified_direct")
        self.check_view(direct, None)

    def test_ambiguity_conflict_and_lineage_break(self):
        self.pin["policy"] = "snapshot_revision"
        a, b = self.reviews
        a.update(gap=None, candidates=[member(), member("z", 92) | {"landing": "b"*40, "parent": "c"*40}])
        b.update(gap=None, candidates=[member("y") | {"continuous": False}])
        self.assertEqual([r["reason"] for r in self.build()], ["ambiguous", "lineage_gap"])
        a["candidates"][1]["event"] = "x"
        with self.assertRaises(ValueError):
            self.build("conflict")

    def test_truncation_duplicate_wrong_key_and_digest(self):
        self.build()
        self.ledger.reverse()
        with self.assertRaises(ValueError):
            self.build("invalid", repin=False)
        good = self.reviews
        for reviews in (good[:1], good[:1]*2, [good[0], good[1] | {"blob": "a"*40}]):
            self.reviews = reviews
            with self.assertRaises(ValueError):
                self.build("invalid")
        self.reviews = good
        self.ledger[0] = self.ledger[1]
        with self.assertRaises(ValueError):
            self.build("invalid")
        self.assertFalse((self.root/"invalid").exists())

    def test_rename_recreation_and_rejected_members(self):
        self.pin["policy"] = "snapshot_revision"
        a, b = self.reviews
        a.update(gap=None, candidates=[member() | dict(
            kind="move", before_path="proofs/former.lean", before_blob=a["blob"])])
        b.update(gap=None, candidates=[member("recreated", 92), member("stale", 93) | dict(
            landing="a"*40, parent="b"*40, accepted=False)])
        self.assertEqual([x["revision_PR"] for x in self.build()], [91, 92])
        b["candidates"][1]["continuous"] = False
        self.assertEqual(self.build("gap")[1]["reason"], "lineage_gap")
        b["candidates"][1] = member("repeated-edge", 93)
        with self.assertRaises(ValueError):
            self.build("duplicate")

    def test_bad_schema_policy_gap_and_incomplete_inputs(self):
        for key, value in (("schema", True), ("policy", "original"),
                           ("shard_sha256", []), ("source_commit", "z"*40)):
            old = self.pin[key]
            self.pin[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.build()
            self.pin[key] = old
        self.reviews[0]["gap"] = None
        with self.assertRaises(ValueError):
            self.build()
        self.reviews[0]["gap"] = "conflict"
        self.assertEqual(self.build()[0]["reason"], "conflict")
        self.ledger.pop()
        with self.assertRaises(ValueError):
            self.build("short")

    def test_observed_mainline_segments_cannot_fork_or_cycle(self):
        self.pin["policy"] = "snapshot_revision"
        first, second = member("first"), member("second")
        for review, candidate in zip(self.reviews, (first, second)):
            review.update(gap=None, candidates=[candidate])
        second["landing"] = "a"*40
        with self.assertRaises(ValueError):
            self.build("fork")
        second["parent"] = first["landing"]
        first["parent"] = second["landing"]
        with self.assertRaises(ValueError):
            self.build("cycle")
        first["parent"] = "b"*40
        self.assertEqual([x["revision_PR"] for x in self.build()], [91, 91])

    def test_batch_landing_requires_one_consistent_first_parent(self):
        self.pin["policy"] = "snapshot_revision"
        first, second = member("first"), member("second")
        for review, candidate in zip(self.reviews, (first, second)):
            review.update(gap=None, candidates=[candidate])
        for name, left, right in (
            ("after_snapshot", self.pin["source_commit"], self.pin["source_commit"]),
            ("inconsistent_parent", first["parent"], "f"*40),
        ):
            first["parent"], second["parent"] = left, right
            with self.subTest(case=name), self.assertRaises(ValueError):
                self.build(name)
        first["parent"] = second["parent"] = "6"*40
        first["landing"] = second["landing"] = self.pin["source_commit"]
        self.assertEqual([x["revision_PR"] for x in self.build()], [91, 91])

    def test_one_tree_entry_per_commit_and_path(self):
        self.pin["policy"] = "snapshot_revision"
        a, b = self.reviews
        first, second = member("first"), member("second")
        a.update(gap=None, candidates=[first])
        b.update(gap=None, candidates=[second])
        # A move out of an otherwise absent path is impossible at the same parent.
        second.update(kind="move", before_path=a["path"], before_blob="a"*40)
        # Replacing a moved path by different content is consistent with that preimage.
        for order in (self.reviews, self.reviews[::-1]):
            self.reviews = order
            for kind, blob in (("addition", None), ("edit", "b"*40)):
                first.update(kind=kind, before_path=a["path"] if blob else None, before_blob=blob)
                name = kind + str(order[0]["exported_PR"])
                with self.subTest(name=name):
                    with self.assertRaisesRegex(ValueError, "tree entry"):
                        self.build(name)
                    self.assertFalse((self.root/name).exists())
            first.update(before_blob=second["before_blob"])
            self.assertEqual(len(self.build("ok-" + str(order[0]["exported_PR"]))), 2)
        # A later landing names the first as its parent. Its preimage must
        # match the blob attested for the first landing at that path.
        second.update(parent=first["landing"], landing="c"*40, revision_PR=92)
        with self.assertRaisesRegex(ValueError, "tree entry"):
            self.build("later")

    def test_scope_contradiction_or_wrong_member_stops_build(self):
        self.pin["policy"] = "snapshot_revision"
        for patch in (dict(revision_PR=10), dict(landing="4"*40), dict(member="4"*40),
                      dict(kind="move"), dict(accepted=1), dict(revision_PR=True),
                      dict(revision_PR=None), dict(route="direct")):
            self.reviews[0].update(gap=None, candidates=[member() | patch])
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                self.build()


if __name__ == "__main__":
    unittest.main()
