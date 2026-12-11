#!/usr/bin/env python3
"""tools/proposal_vote.py against a mocked GitHub API: the listing (every open proposal and write-up,
all pages) and who may vote (qualifies(), shared with the review tallies). No network.
Run: python3 -I tests/test_proposal_vote.py"""
import datetime as dt
import json
import os
import tempfile
import sys
import unittest
import urllib.parse
from pathlib import Path
from unittest import mock

os.environ.setdefault("REPO", "o/r")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import proposal_vote as pv  # noqa: E402


def pr(n, title):
    return {"number": n, "title": title}


class FakeSearch:
    """Search answers paged by per_page/page, per phrase; optional failures per (phrase, page)."""

    def __init__(self, by_phrase, fail=None):
        self.by_phrase, self.fail, self.calls = by_phrase, dict(fail or {}), []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append(path)
        assert path.startswith("search/issues?"), path
        qs = urllib.parse.parse_qs(path.split("?", 1)[1])
        q, per, page = qs["q"][0], int(qs["per_page"][0]), int(qs["page"][0])
        phrase = q.split('in:title "', 1)[1].rstrip('"')
        if self.fail.get((phrase, page), 0) > 0:
            self.fail[(phrase, page)] -= 1
            raise RuntimeError("403 secondary rate limit")
        rows = self.by_phrase.get(phrase, [])
        return {"items": rows[(page - 1) * per: page * per]}


class OpenPrs(unittest.TestCase):
    def setUp(self):
        p = mock.patch.object(pv.time, "sleep")
        p.start()
        self.addCleanup(p.stop)

    def test_all_pages_are_read(self):
        rows = [pr(n, f"Problem proposal: p{n}") for n in range(1, 251)]
        fake = FakeSearch({"problem proposal": rows})
        with mock.patch.object(pv, "api", fake):
            got = pv.open_prs("problem proposal")
        self.assertEqual([i["number"] for i in got], list(range(1, 251)))  # 250 > the old single page of 50
        self.assertEqual(len(fake.calls), 3)

    def test_full_last_page_asks_once_more_then_stops(self):
        fake = FakeSearch({"write-up": [pr(n, f"Write-up: w{n}") for n in range(100)]})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual(len(pv.open_prs("write-up")), 100)
        self.assertEqual(len(fake.calls), 2)

    def test_failed_page_is_retried(self):
        fake = FakeSearch({"write-up": [pr(1, "Write-up: x")]}, fail={("write-up", 1): 2})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual([i["number"] for i in pv.open_prs("write-up")], [1])

    def test_page_failing_three_times_keeps_what_was_read(self):
        rows = [pr(n, f"Problem proposal: p{n}") for n in range(150)]
        fake = FakeSearch({"problem proposal": rows}, fail={("problem proposal", 2): 3})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual(len(pv.open_prs("problem proposal")), 100)

    def test_main_processes_every_kind_past_fifty(self):
        fake = FakeSearch({
            "problem proposal": [pr(n, f"Problem proposal: p{n}") for n in range(1, 121)] + [pr(999, "Re: problem proposal")],
            "write-up": [pr(500, "Write-up: w")],
            "physics proposal": [pr(n, f"Physics proposal: q{n}") for n in range(600, 660)],  # no longer voted on
        })
        done = []
        with mock.patch.object(pv, "api", fake), mock.patch.object(pv, "process", lambda n, kind: done.append((n, kind))):
            pv.main()
        kinds = {}
        for n, kind in done:
            kinds.setdefault(kind, []).append(n)
        self.assertEqual(len(kinds["proposal"]), 120)  # title prefix filter drops #999
        self.assertNotIn(999, kinds["proposal"])
        self.assertEqual(kinds["writeup"], [500])
        self.assertNotIn("physics", kinds)  # the physics catalogue is curated by the maintainers, no vote


def iso(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


class Budget(unittest.TestCase):
    """Dec 2026: the merger loop runs this under `timeout 300`; read oldest first, a pass over ~636 open proposals was
    killed every time before the newer ones, which never got a label or a tally. A pass now stops by itself and the
    next one carries on where it stopped."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.state = os.path.join(self.tmp.name, "state.json")
        self.clock = [0.0]
        for p in (mock.patch.object(pv, "STATE_PATH", self.state), mock.patch.object(pv, "DRY", False),
                  mock.patch.object(pv, "MAX_SECONDS", 0), mock.patch.object(pv, "REVISIT_HOURS", 6),
                  mock.patch.object(pv, "MIN_OPEN_HOURS", 48),
                  mock.patch.object(pv.time, "monotonic", lambda: self.clock[0]),
                  mock.patch.object(pv.time, "sleep")):
            p.start()
            self.addCleanup(p.stop)

    def rows(self, numbers, updated=None):
        """Open proposals created days ago (their 48 h window long open), all last updated two days ago."""
        updated = updated or {}
        return [{"number": n, "title": f"Problem proposal: p{n}", "created_at": iso(pv.NOW - dt.timedelta(days=10)),
                 "updated_at": updated.get(n, iso(pv.NOW - dt.timedelta(days=2)))} for n in numbers]

    def run_pass(self, rows, seconds_each=10, fail=()):
        done = []

        def process(n, kind):
            self.clock[0] += seconds_each
            if n in fail:
                raise RuntimeError("502")
            done.append(n)

        with mock.patch.object(pv, "api", FakeSearch({"problem proposal": rows})), mock.patch.object(pv, "process", process):
            pv.main()
        return done

    def test_no_budget_reads_everything_oldest_first(self):
        self.assertEqual(self.run_pass(self.rows(range(1, 8))), list(range(1, 8)))

    def test_budget_stops_before_overrunning(self):
        with mock.patch.object(pv, "MAX_SECONDS", 35):
            done = self.run_pass(self.rows(range(1, 11)))
        self.assertEqual(done, [1, 2, 3])  # 30 s spent; a fourth (10 s) would end past 35 s
        self.assertLessEqual(self.clock[0], 35)

    def test_next_pass_carries_on_where_the_last_stopped(self):
        rows = self.rows(range(1, 11))
        seen = []
        with mock.patch.object(pv, "MAX_SECONDS", 35):
            for _ in range(4):
                self.clock[0] = 0.0
                seen.append(self.run_pass(rows))
        self.assertEqual(seen[:3], [[1, 2, 3], [4, 5, 6], [7, 8, 9]])
        self.assertEqual(seen[3], [10])  # 1-9 were read recently and did not change: skipped

    def test_unchanged_pull_request_is_skipped_until_touched(self):
        rows = self.rows([1, 2])
        self.run_pass(rows)
        self.assertEqual(self.run_pass(rows), [])
        touched = self.rows([1, 2], updated={2: iso(pv.NOW)})  # a new review on #2
        self.assertEqual(self.run_pass(touched), [2])

    def test_changed_ones_come_before_unchanged_old_reads(self):
        old = iso(pv.NOW - dt.timedelta(hours=7))
        with open(self.state, "w", encoding="utf-8") as f:
            json.dump({"1": {"u": iso(pv.NOW - dt.timedelta(days=2)), "t": old},
                       "2": {"u": "2026-01-01T00:00:00Z", "t": old}}, f)
        self.assertEqual(self.run_pass(self.rows([1, 2, 3])), [3, 2, 1])  # never read, changed, revisit

    def test_unchanged_is_read_again_after_revisit_hours(self):
        rows = self.rows([1])
        with open(self.state, "w", encoding="utf-8") as f:
            json.dump({"1": {"u": rows[0]["updated_at"], "t": iso(pv.NOW - dt.timedelta(hours=7))}}, f)
        self.assertEqual(self.run_pass(rows), [1])

    def test_read_again_once_the_open_window_has_passed(self):
        """Read at 47 h open, nothing changed since: the 48 h condition is met now, so it may be mergeable."""
        created = pv.NOW - dt.timedelta(hours=49)
        rows = [{"number": 1, "title": "Problem proposal: p1", "created_at": iso(created), "updated_at": iso(created)}]
        with open(self.state, "w", encoding="utf-8") as f:
            json.dump({"1": {"u": iso(created), "t": iso(created + dt.timedelta(hours=47))}}, f)
        self.assertEqual(self.run_pass(rows), [1])

    def test_failed_read_is_not_remembered(self):
        self.run_pass(self.rows([1, 2]), fail={1})
        self.assertEqual(self.run_pass(self.rows([1, 2])), [1])

    def test_closed_pull_requests_leave_the_state(self):
        self.run_pass(self.rows([1, 2, 3]))
        self.run_pass(self.rows([3]))
        with open(self.state, encoding="utf-8") as f:
            self.assertEqual(set(json.load(f)), {"3"})

    def test_unreadable_state_starts_over(self):
        with open(self.state, "w", encoding="utf-8") as f:
            f.write("{not json")
        self.assertEqual(self.run_pass(self.rows([1, 2])), [1, 2])

    def test_merger_loop_gives_a_budget_under_its_timeout(self):
        with open(Path(__file__).resolve().parents[1] / "tools" / "merger_loop.sh", encoding="utf-8") as f:
            src = f.read()
        line = next(x for x in src.splitlines() if "tools/proposal_vote.py" in x and "python3" in x)
        self.assertIn('PROPOSAL_VOTE_STATE="$0/proposal_vote_state.json"', line)
        budget = int(line.split("MAX_SECONDS=", 1)[1].split()[0])
        self.assertLess(budget, 300)  # the outer `timeout 300`


def day(n, hour=12):
    """An ISO time n days before the run (pv.NOW)."""
    return (pv.NOW - dt.timedelta(days=n, hours=-hour + pv.NOW.hour)).strftime("%Y-%m-%dT%H:%M:%SZ")


class FakeVoter:
    """users/<login>, the collaborator permission and the merged-pull-request search for one voter. `merges` are the
    merged_at times of their pull requests, oldest created first."""

    def __init__(self, age_days=400, perm="read", merges=(), user_type="User"):
        self.age, self.perm, self.merges, self.type, self.searches = age_days, perm, list(merges), user_type, []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        if path.startswith("users/"):
            return {"type": self.type, "created_at": day(self.age)}
        if "/collaborators/" in path:
            return {"permission": self.perm}
        assert path.startswith("search/issues?"), path
        qs = urllib.parse.parse_qs(path.split("?", 1)[1])
        assert "is:merged" in qs["q"][0], path
        if qs["per_page"] == ["1"]:  # the light check for an objection: only the count
            self.searches.append("count")
            return {"total_count": len(self.merges), "items": []}
        assert qs["per_page"] == ["100"], path
        self.searches.append(qs["order"][0])
        rows = [{"pull_request": {"merged_at": m}} for m in self.merges]
        rows = rows[:100] if qs["order"] == ["asc"] else rows[::-1][:100]
        return {"total_count": len(self.merges), "items": rows}


class Qualifies(unittest.TestCase):
    """1 Dec: one merged pull request (minutes with automated merges) made an account a voter, so one person could farm
    many voters. A contributor now needs merges on MIN_MERGED_DAYS different days, the first MIN_FIRST_MERGE_DAYS back."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.trusted = os.path.join(self.tmp.name, "trusted-reviewers")
        for p in (mock.patch.object(pv, "TRUSTED_PATH", self.trusted), mock.patch.object(pv, "_trusted", None),
                  mock.patch.object(pv, "MIN_ACCOUNT_DAYS", 60), mock.patch.object(pv, "MIN_MERGED_DAYS", 3),
                  mock.patch.object(pv, "MIN_FIRST_MERGE_DAYS", 30)):
            p.start()
            self.addCleanup(p.stop)
        pv._qual.clear()
        pv._hist.clear()
        self.addCleanup(pv._qual.clear)
        self.addCleanup(pv._hist.clear)

    def check(self, voter, login="someone"):
        pv._qual.clear()
        pv._hist.clear()
        with mock.patch.object(pv, "api", voter):
            return pv.qualifies(login)

    def test_established_contributor_votes(self):
        self.assertEqual(self.check(FakeVoter(merges=[day(90), day(40), day(10)])), (True, "contributor"))

    def test_one_merged_pull_request_is_no_longer_enough(self):
        ok, why = self.check(FakeVoter(merges=[day(90)]))
        self.assertFalse(ok)
        self.assertIn("1 of the 3 different days", why)

    def test_many_merges_on_one_day_count_as_one_day(self):
        """A farmed account: fifty automated merges in one afternoon."""
        ok, why = self.check(FakeVoter(merges=[day(45, h) for h in range(0, 24)] + [day(44, h) for h in range(0, 24)]))
        self.assertFalse(ok)
        self.assertIn("2 of the 3 different days", why)

    def test_recent_first_merge_waits(self):
        ok, why = self.check(FakeVoter(merges=[day(20), day(10), day(1)]))
        self.assertFalse(ok)
        self.assertIn("less than 30 days ago", why)

    def test_no_merge(self):
        self.assertEqual(self.check(FakeVoter()), (False, "no merged contribution in this repository yet"))

    def test_young_account(self):
        v = FakeVoter(age_days=30, merges=[day(29), day(20), day(10)])
        self.assertEqual(self.check(v), (False, "account younger than 60 days"))
        self.assertEqual(v.searches, [], "no search for an account already refused")

    def test_bots_never_vote(self):
        self.assertFalse(self.check(FakeVoter(user_type="Bot", merges=[day(90), day(40), day(10)]))[0])

    def test_maintainer_votes_without_merges(self):
        v = FakeVoter(perm="write")
        self.assertEqual(self.check(v), (True, "maintainer"))
        self.assertEqual(v.searches, [])

    def test_trusted_reviewer_votes_without_merges_or_account_age(self):
        with open(self.trusted, "w", encoding="utf-8") as f:
            f.write("# reviewers vouched for by the maintainers\n@Prof-Example  # number theory\n\nother-reviewer\n")
        self.assertEqual(self.check(FakeVoter(age_days=5), "prof-example"), (True, "trusted reviewer"))
        self.assertEqual(self.check(FakeVoter(age_days=5), "Other-Reviewer"), (True, "trusted reviewer"))
        self.assertFalse(self.check(FakeVoter(age_days=5), "number")[0], "a comment is not a login")

    def test_missing_trusted_file_lists_nobody(self):
        self.assertEqual(pv.trusted(), set())

    def test_newest_page_read_when_the_oldest_hundred_fall_on_one_day(self):
        """A real contributor whose first 150 merges came in one batch still qualifies by their later merges."""
        v = FakeVoter(merges=[day(200, h % 24) for h in range(150)] + [day(100), day(50)])
        self.assertEqual(self.check(v), (True, "contributor"))
        self.assertEqual(v.searches, ["asc", "desc"])

    def test_one_search_for_nearly_everyone(self):
        v = FakeVoter(merges=[day(n) for n in range(300, 31, -1)])
        self.assertTrue(self.check(v)[0])
        self.assertEqual(v.searches, ["asc"])

    def test_lookup_failure_does_not_count(self):
        def broken(path, *a, **k):
            raise RuntimeError("502")
        ok, why = self.check(broken)
        self.assertFalse(ok)
        self.assertIn("lookup failed", why)

    def test_rule_text_names_every_way_to_vote(self):
        t = pv.rule_text()
        for part in ("60 days old", "3 different days", "30 days ago", "maintainer", ".github/trusted-reviewers",
                     "an objection counts already with one merged pull request"):
            self.assertIn(part, t)

    def test_objection_needs_only_one_merged_pull_request(self):
        """A stricter rule must not unblock contested items: an objector who met the rule before 1 Dec still counts."""
        v = FakeVoter(merges=[day(2)])
        self.assertFalse(self.check(v)[0])
        pv._qual.clear()
        pv._hist.clear()
        with mock.patch.object(pv, "api", v):
            self.assertEqual(pv.qualifies("someone", strict=False), (True, "contributor"))
        self.assertEqual(v.searches, ["asc", "count"])

    def test_objection_reuses_the_merge_history(self):
        v = FakeVoter(merges=[day(2)])
        with mock.patch.object(pv, "api", v):
            pv.qualifies("someone")
            self.assertTrue(pv.qualifies("someone", strict=False)[0])
        self.assertEqual(v.searches, ["asc"], "no second search when the history was read in this run")

    def test_objection_still_refused_without_a_merge_or_too_young(self):
        with mock.patch.object(pv, "api", FakeVoter()):
            self.assertEqual(pv.qualifies("a", strict=False), (False, "no merged contribution in this repository yet"))
        with mock.patch.object(pv, "api", FakeVoter(age_days=10, merges=[day(5)])):
            self.assertFalse(pv.qualifies("b", strict=False)[0])
        with mock.patch.object(pv, "api", FakeVoter(user_type="Bot", merges=[day(5)])):
            self.assertFalse(pv.qualifies("c", strict=False)[0])

    def test_maintainer_and_trusted_reviewer_can_object(self):
        with open(self.trusted, "w", encoding="utf-8") as f:
            f.write("prof-example\n")
        with mock.patch.object(pv, "api", FakeVoter(age_days=5)):
            self.assertEqual(pv.qualifies("prof-example", strict=False), (True, "trusted reviewer"))
        with mock.patch.object(pv, "api", FakeVoter(perm="write")):
            self.assertEqual(pv.qualifies("boss", strict=False), (True, "maintainer"))

    def test_defaults_fit_a_young_repository(self):
        """The first merge here was on 26 Nov 2026: 3 different days and a first merge 30 days back would leave no
        contributor able to confirm before late December, freezing the vote."""
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools", "proposal_vote.py"),
                  encoding="utf-8") as f:
            src = f.read()
        self.assertIn('MIN_MERGED_DAYS = int(os.environ.get("MIN_MERGED_DAYS", "2"))', src)
        self.assertIn('MIN_FIRST_MERGE_DAYS = int(os.environ.get("MIN_FIRST_MERGE_DAYS", "3"))', src)
        with mock.patch.object(pv, "MIN_MERGED_DAYS", 2), mock.patch.object(pv, "MIN_FIRST_MERGE_DAYS", 3):
            self.assertEqual(self.check(FakeVoter(merges=[day(5), day(3)])), (True, "contributor"))
            self.assertFalse(self.check(FakeVoter(merges=[day(2), day(1)]))[0])


if __name__ == "__main__":
    unittest.main(verbosity=1)
