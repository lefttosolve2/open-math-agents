import contextlib
import importlib.util
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch


tool = Path(__file__).resolve().parents[1] / "tools/pending_index.py"
spec = importlib.util.spec_from_file_location("pending_index", tool)
index = importlib.util.module_from_spec(spec)
spec.loader.exec_module(index)
NOW = 1795934400


def pr(n, *, at=NOW, state="OPEN", by="solver", kind="User", labels=(), more=False):
    return {"number": n, "fullDatabaseId": 5000000000+n, "state": state, "title": f"proof: p-{n}", "createdAt": index.utc(NOW - 300),
            "updatedAt": index.utc(at), "headRefOid": f"{n:040x}", "author": {"login": by, "__typename": kind} if by else None,
            "labels": {"nodes": [{"name": name} for name in labels], "pageInfo": {"hasNextPage": more}}}


def page(nodes, after=None):
    return {"nodes": nodes, "pageInfo": {"hasNextPage": after is not None, "endCursor": after}}


class Pages:
    def __init__(self, *expected):
        self.expected = list(expected)
        self.label_reads = []

    def page(self, full, after):
        want, cursor, reply = self.expected.pop(0)
        if (want, cursor) != (full, after):
            raise AssertionError((want, cursor, full, after))
        if isinstance(reply, Exception):
            raise reply
        return reply

    def review_label(self, number):
        self.label_reads.append(number)
        return True


class PendingIndexTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.db_path = Path(self.temp.name) / "cache"
        self.output = Path(self.temp.name) / "open_all.jsonl"
        self.db = index.open_index(self.db_path, "example/test")

    def tearDown(self):
        self.db.close()

    def rows(self):
        index.write_rows(self.db, self.output)
        return [json.loads(s) for s in self.output.read_text().splitlines()]

    def test_duplicate_node_responses_are_retried(self):
        def answer(n, path):
            return dict(pr(n), id=str(n), baseRefName="main", changedFiles=1,
                        files={"nodes": [{"path": path, "changeType": "ADDED"}]})
        replies = [answer(1, "proofs/P.lean"), answer(1, "statements/Q.lean"), answer(2, "proofs/R.lean")]
        for rows in (replies, replies[::-1], [dict(replies[0], number=True), replies[2]]):
            index.save_files(self.db, "profile_files", rows, {str(n): (n, pr(n)["headRefOid"]) for n in (1, 2)})
            self.assertEqual(self.db.execute("SELECT pr, problem FROM profile_files").fetchall(), [(2, "R")])

    def test_contradictory_delta_cannot_resurrect_closed_pull(self):
        api = Pages((True, None, page([pr(2)])), (False, None, page([])))
        index.refresh(self.db, api, NOW)
        api = Pages((False, None, page([pr(1, at=NOW+1, state="CLOSED")], "more")),
                    (False, "more", page([pr(1)])))
        with self.assertRaises(ValueError):
            index.refresh(self.db, api, NOW+10)
        self.assertEqual([r["number"] for r in self.rows()], [2])
        self.assertEqual(int(index.meta(self.db, "watermark")), NOW)

    def test_resume_and_catch_up(self):
        api = Pages((True, None, page([pr(1), pr(2), pr(3)], "p2")),
                    (True, "p2", index.Deferred("budget reserved")))
        with self.assertRaises(index.Deferred):
            index.refresh(self.db, api, NOW)
        self.assertIsNone(index.meta(self.db, "watermark"))
        self.assertEqual(self.rows(), [])
        self.db.close()
        self.db = index.open_index(self.db_path, "example/test")
        api = Pages((True, "p2", page([pr(4, by=None)])),
                    (False, None, page([pr(2, at=NOW+10, state="MERGED"), pr(5, at=NOW+5, kind="Bot", more=True)])))
        index.refresh(self.db, api, NOW+15)
        self.assertFalse(api.expected)
        self.assertEqual(api.label_reads, [5])
        rows = self.rows()
        self.assertEqual([r["number"] for r in rows], [5, 4, 3, 1])
        self.assertEqual(rows[0]["by"], "solver[bot]")
        self.assertEqual(rows[0]["head"], f"{5:040x}")
        self.assertTrue(rows[0]["review"])
        self.assertIsNone(rows[1]["by"])

    def test_changes_at_the_boundary_and_failed_window(self):
        index.refresh(self.db, Pages((True, None, page([pr(1), pr(2)])), (False, None, page([]))), NOW)
        original = self.rows()
        changes = [pr(3, at=NOW-120, by="helper[bot]", kind="Bot", labels=["needs-human-review"], more=True)]
        api = Pages((False, None, page(changes, "p2")), (False, "p2", index.Deferred("503")))
        with self.assertRaises(index.Deferred):
            index.refresh(self.db, api, NOW+900)
        self.assertEqual(index.meta(self.db, "watermark"), str(NOW))
        self.assertEqual(self.rows(), original)

        updated = dict(pr(1, at=NOW-120), title="revised title")
        api = Pages((False, None, page(changes,"p2")),
                    (False, "p2", page([updated, pr(2, at=NOW-120, state="CLOSED"), pr(7, at=NOW-121)], "older")))
        index.refresh(self.db, api, NOW+900)
        self.assertFalse(api.expected)
        self.assertFalse(api.label_reads)
        rows = self.rows()
        self.assertEqual([r["number"] for r in rows], [3, 1])
        self.assertEqual(rows[0]["by"], "helper[bot]")
        self.assertEqual(rows[1]["title"], "revised title")

        api = Pages((False, None, page([pr(2, at=NOW+900), pr(3, at=NOW+900, state="MERGED")])))
        index.refresh(self.db, api, NOW+1800)
        self.assertEqual([r["number"] for r in self.rows()], [2, 1])

    def test_periodic_census_keeps_the_live_feed_during_reconciliation(self):
        index.refresh(self.db, Pages((True, None, page([pr(1), pr(99)])), (False, None, page([]))), NOW)
        later = NOW + 4*3600
        api = Pages((False, None, page([pr(2, at=later)])),
                    (True, None, page([pr(2), pr(1)], "p2")),
                    (True, "p2", index.Deferred("paused")))
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh(self.db, api, later)
        self.assertEqual([r["number"] for r in self.rows()], [99, 2, 1])
        api = Pages((False, None, page([pr(3, at=later+30)])),
                    (True, "p2", page([])),
                    (False, None, page([pr(3, at=later+30)])))
        index.refresh(self.db, api, later+60)
        self.assertEqual([r["number"] for r in self.rows()], [3, 2, 1])
        self.assertFalse(api.expected)

    def test_simultaneous_openings_keep_github_order(self):
        first = dict(pr(1), fullDatabaseId=5000000002)
        second = dict(pr(2), fullDatabaseId=5000000001)
        index.refresh(self.db, Pages((True, None, page([first, second])), (False, None, page([]))), NOW)
        self.assertEqual([r["number"] for r in self.rows()], [1, 2])

    def test_unfinished_cursor_does_not_advance(self):
        index.refresh(self.db, Pages((True, None, page([pr(1)])), (False, None, page([]))), NOW)
        for malformed in (page([], "more"), {"nodes":[pr(2)],"pageInfo":{"hasNextPage":True,"endCursor":None}}):
            with self.assertRaises(ValueError):
                index.refresh(self.db, Pages((False, None, malformed)), NOW+900)
            self.assertEqual(self.rows()[0]["number"],1)
            self.assertEqual(index.meta(self.db,"watermark"),str(NOW))

    def test_nonstandard_titles_follow_verified_single_file_revisions(self):
        rows = [dict(pr(n), id=str(n), baseRefName="main", title="A new submission") for n in range(1, 9)]
        rows[0]["title"] = "Proof: problem-1"
        rows[1]["baseRefName"] = "other"
        index.refresh(self.db, Pages((True, None, page(rows)), (False, None, page([]))), NOW)
        api = Mock(remaining=1000)
        def files(node_ids):
            reply = []
            for node in node_ids:
                row = rows[int(node)-1]
                path = "statements/id.lean" if node == "4" else "proofs/id.lean"
                if node == "6":
                    path = "notes/id.lean"
                reply.append(dict(row, headRefOid="0"*40 if node == "8" else row["headRefOid"],
                                  changedFiles=2 if node == "5" else 1,
                                  files={"nodes": [{"path":path, "changeType":"MODIFIED" if node in ("3","4") else "ADDED"}]}))
            return reply
        api.files.side_effect = files
        index.refresh_file_titles(self.db, api)
        # The standard title uses spare profile capacity only, after desk lookups.
        self.assertEqual([call.args[0] for call in api.files.call_args_list], [["3","4","5","6","7","8"],["1"]])
        self.assertEqual(self.rows()[-1]["title"], "Proof: problem-1")
        self.assertEqual(self.rows()[-1]["profileId"], "id")
        self.assertEqual([r["number"] for r in self.rows() if r["title"] == "id"], [7,3])
        api.files.reset_mock()
        index.refresh_file_titles(self.db, api)
        api.files.assert_called_once_with(["8"])

        # Edit the title on one head, revise another and close a third. A stale
        # cached path or an unavailable GitHub lookup must never overwrite these.
        changes = [dict(rows[2], title="proof: renamed"), dict(rows[6], headRefOid="a"*40), dict(rows[3], state="CLOSED")]
        index.refresh(self.db, Pages((False, None, page(changes))), NOW+10)
        api.remaining = 119
        api.files.reset_mock()
        index.refresh_file_titles(self.db, api)
        api.files.assert_not_called()
        api.remaining = 1000
        api.files.side_effect = index.Deferred("file lookup unavailable")
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh_file_titles(self.db, api)
        published = {r["number"]: r["title"] for r in self.rows()}
        self.assertNotIn(4, published)
        self.assertEqual(published[3], "proof: renamed")
        self.assertEqual(published[7], "A new submission")

    def test_profile_kind_requires_path_without_rewriting_desk_identity(self):
        names = ["proof: A", "statement: B", "proof: C", "[infra] note", "proof: D", "E"]
        rows = [dict(pr(i), id=str(i), baseRefName="dev" if i==3 else "main", title=name)
                for i,name in enumerate(names, 1)]
        api = Mock(remaining=1000)
        index.apply_page(self.db, "live", api, page(rows))
        self.assertFalse(any(r.get("kind") for r in self.rows()))
        def lookup(ids):
            return [dict(rows[int(i)-1], changedFiles=2 if i=="2" else 1,
                         files={"nodes":[{"path":"statements/A.lean","changeType":"ADDED"}]}) for i in ids]
        api.files.side_effect=lookup
        index.refresh_file_titles(self.db, api)
        result={r["number"]:r for r in self.rows()}
        self.assertEqual(result[1]["kind"], "statement")
        self.assertEqual(result[1]["title"], "proof: A")
        for i in [2,3,4]:
            self.assertNotIn("kind",result[i])
        self.assertEqual(result[5]["title"],"proof: D")
        self.assertEqual(result[5]["profileId"],"A")
        self.assertEqual(result[6]["title"],"A")
        index.apply_page(self.db,"live",api,page([dict(rows[0],headRefOid="f"*40)]))
        self.assertNotIn("kind", next(r for r in self.rows() if r["number"]==1))

    def test_incomplete_optional_node_does_not_discard_siblings_or_pin_oldest(self):
        rows=[dict(pr(i), id=str(i), baseRefName="main", title="P") for i in range(1,351)]
        api=Mock(remaining=1000)
        index.apply_page(self.db,"live",api,page(rows))
        def files(ids):
            return [None if int(i)<35 else {} if i=="35" else dict(rows[int(i)-1],changedFiles=1,
                    files={"nodes":[{"path":"proofs/T.lean","changeType":"ADDED"}]}) for i in ids]
        api.files.side_effect=files
        index.refresh_file_titles(self.db,api)
        self.assertEqual(self.rows()[0].get("kind"),"proof")
        self.assertLessEqual(api.files.call_count,8)
        api.files.reset_mock()
        index.refresh_file_titles(self.db,api)
        self.assertIn("36",api.files.call_args_list[0].args[0])

    def test_profile_failure_and_cache_do_not_change_desk_lookups(self):
        rows=[dict(pr(i), id=str(i), baseRefName="main", title=title)
              for i,title in enumerate(["X","proof: X"],1)]
        index.apply_page(self.db,"live",None,page(rows))
        def lookup(ids):
            if "2" in ids:
                raise index.Deferred("optional")
            return [dict(rows[0],changedFiles=1,files={"nodes":[{"path":"statements/Y.lean","changeType":"ADDED"}]})]
        api=Mock(remaining=500)
        api.files.side_effect=lookup
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh_file_titles(self.db,api)
        self.assertEqual(self.rows()[-1]["title"], "Y")
        api.files.side_effect=None
        api.files.return_value=[dict(rows[1],changedFiles=1,files={"nodes":[{"path":"proofs/Z.lean","changeType":"ADDED"}]})]
        index.refresh_file_titles(self.db,api)
        self.assertEqual(self.rows()[0]["profileId"],"Z")
        index.apply_page(self.db,"live",None,page([dict(rows[1],title="X")]))
        api.remaining=199
        index.refresh_file_titles(self.db,api)
        self.assertEqual(self.rows()[0]["title"],"X")

    def test_optional_envelope_and_retry_rotation(self):
        rows=[dict(pr(i),id=str(i),baseRefName="main",title="proof: X") for i in range(1,71)]
        index.apply_page(self.db,"live",None,page(rows))
        api=index.GitHub("sample/test",Path(self.temp.name))
        api.remaining=500
        api.request=Mock(side_effect=[[], {"data":{"nodes":[],"rateLimit":{"remaining":None}}}])
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh_file_titles(self.db,api)
            index.refresh_file_titles(self.db,api)
        groups=[json.loads(c.kwargs["body"])["variables"]["ids"] for c in api.request.call_args_list]
        self.assertEqual([group[0] for group in groups],["1","36"])
        self.assertEqual(len(self.rows()),70)

    def seed_file_queue(self, desk, profiles=70):
        rows = [dict(pr(i), id=str(i), baseRefName="main",
                     title="proof: X" if i <= profiles else "Nonstandard")
                for i in range(1, profiles + desk + 1)]
        index.apply_page(self.db, "live", None, page(rows))
        return rows

    def test_profile_headroom_requires_explicit_opt_in_and_desk_saturation(self):
        self.seed_file_queue(300)
        api = Mock(remaining=500)
        api.files.return_value = []  # Keep both queues full.
        with patch.dict(index.os.environ, clear=True):
            for setting in (None, "0", "true", "1"):
                if setting is not None:
                    index.os.environ["PENDING_INDEX_PROFILE_HEADROOM"] = setting
                api.files.reset_mock()
                index.refresh_file_titles(self.db, api)
                groups = [c.args[0] for c in api.files.call_args_list]
                self.assertEqual(len(groups), 9 if setting == "1" else 8)
                desk = [int(i) for group in groups[:8] for i in group]
                self.assertEqual(len(set(desk)), 280)
                self.assertGreater(min(desk), 70)
                if setting == "1":
                    self.assertEqual(groups[-1], [str(i) for i in range(1, 36)])
            # Seven desk groups already leave room for one profile group.
            self.db.execute("DELETE FROM live WHERE pr > 315")
            api.files.reset_mock()
            index.refresh_file_titles(self.db, api)
            self.assertEqual(api.files.call_count, 8)
            self.assertEqual(api.files.call_args.args[0], [str(i) for i in range(36, 71)])

    @patch.dict(index.os.environ, PENDING_INDEX_PROFILE_HEADROOM="1")
    def test_extra_profile_failure_rotates_after_restart_and_recovers(self):
        rows = self.seed_file_queue(280)
        api = Mock(remaining=500)
        def lookup(ids):
            if ids[0] == "1" and api.files.call_count == 9:
                raise index.Deferred("partial profile response")
            return [dict(rows[int(i)-1], changedFiles=1,
                         files={"nodes": [{"path": "proofs/Y.lean", "changeType": "ADDED"}]}) for i in ids]
        api.files.side_effect = lookup
        with contextlib.redirect_stderr(io.StringIO()):
            index.refresh_file_titles(self.db, api)
        self.assertEqual(api.files.call_count, 9)
        self.assertEqual(sum(r["title"] == "Y" for r in self.rows()), 280)
        self.assertFalse(any("kind" in r for r in self.rows() if r["number"] <= 70))
        self.db.close()
        self.db = index.open_index(self.db_path, "example/test")
        for wave, first in [(2, "36"), (3, "1")]:
            rows = self.seed_file_queue(280 * wave)
            index.refresh_file_titles(self.db, api)
            self.assertEqual(api.files.call_count, 9 * wave)
            self.assertEqual(api.files.call_args.args[0][0], first)
            self.assertEqual(sum(r.get("profileId") == "Y" for r in self.rows()), 35 * (wave - 1))
        self.assertEqual(self.db.execute("SELECT min(pr) FROM file_titles").fetchone()[0], 71)
        self.assertEqual(self.db.execute("SELECT max(pr) FROM profile_files").fetchone()[0], 70)

    @patch.dict(index.os.environ, PENDING_INDEX_PROFILE_HEADROOM="1")
    def test_extra_profile_request_respects_budget_and_deadline(self):
        self.seed_file_queue(280)
        api = index.GitHub("example/test", Path(self.temp.name))
        reserved = api.root / "budget_low"
        for guard in ("remaining", "deadline", "reserved", "recovered"):
            api.remaining = 500
            with self.subTest(guard=guard), patch.object(index.time, "monotonic", return_value=0) as clock, \
                    patch.object(index.subprocess, "run") as run:
                def respond(*args, **kwargs):
                    remaining = 500
                    if run.call_count == 8:
                        if guard == "remaining":
                            remaining = 199
                        elif guard == "deadline":
                            clock.return_value = 18
                        elif guard == "reserved":
                            reserved.touch()
                    data = {"nodes": [], "rateLimit": {"remaining": remaining}}
                    return Mock(returncode=0, stdout=json.dumps({"data": data}))
                run.side_effect = respond
                with contextlib.redirect_stderr(io.StringIO()):
                    index.refresh_file_titles(self.db, api)
                self.assertEqual(run.call_count, 9 if guard == "recovered" else 8)
                reserved.unlink(missing_ok=True)

    def test_title_only_revision_and_legacy_kind(self):
        row=dict(pr(1),id="one",baseRefName="main",title="X")
        api=Mock(remaining=1000)
        api.files.return_value=[dict(row,changedFiles=1,files={"nodes":[{"path":"proofs/X.lean","changeType":"ADDED"}]})]
        index.apply_page(self.db,"live",api,page([row]))
        index.refresh_file_titles(self.db,api)
        index.apply_page(self.db,"live",api,page([dict(row,title="statement: X")]))
        self.assertEqual(self.rows()[0].get("kind"),"proof")
        index.apply_page(self.db,"live",api,page([dict(row,title="disproof: X")]))
        self.assertEqual(self.rows()[0].get("kind"),"disproof")
        self.assertIsNone(index.file_kind("reductions/X.lean"))
        self.assertNotEqual(index.file_kind("proofs/X.R123.H99.lean"),"step")

    def test_review_label_reads_the_issue_not_the_pull_request(self):
        # pulls/<n> would make GitHub compute the pull request's mergeability (a test merge): the issue's labels instead
        api = index.GitHub("example/test", Path(self.temp.name))
        calls = []

        def run(cmd, **_):
            calls.append(cmd[4:])
            return Mock(returncode=0, stdout=self.reply, stderr="")
        with unittest.mock.patch.object(index.subprocess, "run", side_effect=run):
            self.reply = "false\ntrue\n"
            self.assertIs(api.review_label(9), True)
            self.reply = "false\n"
            self.assertIs(api.review_label(9), False)
            for reply in ("", "false\n{}\n"):
                self.reply = reply
                with self.assertRaises(index.Deferred):
                    api.review_label(9)
        self.assertEqual(calls[0][:3], ["api", "repos/example/test/issues/9/labels?per_page=100", "--paginate"])
        self.assertFalse(any("pulls/" in arg for call in calls for arg in call))


if __name__ == "__main__":
    unittest.main()
