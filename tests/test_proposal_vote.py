#!/usr/bin/env python3
"""tools/proposal_vote.py against a mocked GitHub API: the listing (every open proposal and write-up,
all pages) and who may vote (qualifies(), shared with the review tallies). No network.
Run: python3 -I tests/test_proposal_vote.py"""
import datetime as dt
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
        if qs.get("order") == ["desc"]:
            rows = rows[::-1]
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


def write_catalogue(root, proposals):
    """A minimal checkout: data/ with one problem per source, content/proposals/ with `proposals` (name -> text)."""
    import gzip
    import json
    os.makedirs(os.path.join(root, "data"))
    os.makedirs(os.path.join(root, "content", "proposals"))
    dump = lambda name, obj: Path(root, "data", name).write_text(json.dumps(obj), encoding="utf-8")
    dump("catalog.json", {"problems": [{"id": "core-1", "title": "Core problem about primes"}]})
    dump("extra.json", {"problems": [{"id": "ex-1", "title": "Extra problem on graphs"}]})
    dump("extra2.json", {"rows": [["ex2-1", "Second extra problem"]]})
    with gzip.open(os.path.join(root, "data", "extra3.json.gz"), "wt", encoding="utf-8") as f:
        json.dump({"rows": [[77, "MathOverflow question title"]]}, f)
    for name, text in proposals.items():
        Path(root, "content", "proposals", name).write_text(text, encoding="utf-8")


def old_known_catalogue(root, skip_file=None):
    """tools/proposal_check.py known_catalogue as it was before 12 Dec (the files read on every call): the reference."""
    import gzip
    import json
    nt = pv.proposal_check.norm_title
    ids, titles = set(), set()

    def add(i, t):
        ids.add(i)
        n = nt(t or "")
        if len(n) >= 8:
            titles.add(n)

    D = lambda f: json.loads(Path(root, "data", f).read_text(encoding="utf-8"))
    for p in D("catalog.json")["problems"]:
        add(p["id"], p.get("title"))
    for p in D("extra.json")["problems"]:
        add(p["id"], p.get("title"))
    for r in D("extra2.json")["rows"]:
        add(r[0], r[1])
    with gzip.open(os.path.join(root, "data", "extra3.json.gz"), "rt", encoding="utf-8") as f:
        for r in json.load(f)["rows"]:
            add(f"mo-{r[0]}", r[1])
    pdir = os.path.join(root, "content", "proposals")
    for f in os.listdir(pdir):
        if f.endswith(".json") and f != skip_file:
            try:
                p = json.loads(Path(pdir, f).read_text(encoding="utf-8"))
                add(p.get("id", f[:-5]), p.get("title"))
            except Exception:
                pass
    return ids, titles


class CatalogueOnce(unittest.TestCase):
    """12 Dec: the catalogue (~1.3 s) was read again for every open proposal; it is read once, with the same answers."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        write_catalogue(self.tmp.name, {
            "accepted-one.json": '{"id": "accepted-one", "title": "An accepted community problem"}',
            "no-id.json": '{"title": "Accepted without an id field"}',
            "number-title.json": '{"id": "number-title", "title": 12345}',
            "list-id.json": '{"id": ["x"], "title": "Unusable id in this file"}',
            "broken.json": "{not json",
            "array.json": "[1, 2]",
            "README.md": "not a proposal",
        })
        p = mock.patch.object(pv.proposal_check, "ROOT", self.tmp.name)
        p.start()
        self.addCleanup(p.stop)

    def test_same_answer_as_reading_the_files_each_time(self):
        cat = pv.proposal_check.Catalogue()
        for skip in (None, "accepted-one.json", "no-id.json", "number-title.json", "list-id.json", "broken.json",
                     "new-one.json", "README.md"):
            with self.subTest(skip=skip):
                ids, titles = cat.known(skip)
                self.assertEqual((set(ids), set(titles)), old_known_catalogue(self.tmp.name, skip))
                self.assertEqual(pv.proposal_check.known_catalogue(skip), old_known_catalogue(self.tmp.name, skip))
        self.assertIn("mo-77", cat.known()[0])
        self.assertIn("number-title", cat.known()[0])
        self.assertNotIn("accepted-one", cat.known("accepted-one.json")[0])

    def test_a_proposal_merged_in_the_pass_is_listed(self):
        cat = pv.proposal_check.Catalogue()
        cat.add("fresh-problem.json", "fresh-problem", "A freshly merged problem")
        Path(self.tmp.name, "content", "proposals", "fresh-problem.json").write_text(
            '{"id": "fresh-problem", "title": "A freshly merged problem"}', encoding="utf-8")
        for skip in (None, "other.json"):
            ids, titles = cat.known(skip)
            self.assertEqual((set(ids), set(titles)), old_known_catalogue(self.tmp.name, skip))
        # merged in this pass: another pull request adding the same file is a duplicate, never left out
        ids, titles = cat.known("fresh-problem.json")
        self.assertIn("fresh-problem", ids)
        self.assertEqual((set(ids), set(titles)), old_known_catalogue(self.tmp.name, None))

    def test_read_once_per_run(self):
        built = []
        real = pv.proposal_check.Catalogue

        def counting():
            built.append(1)
            return real()
        with mock.patch.object(pv.proposal_check, "Catalogue", counting), mock.patch.object(pv, "_catalogue", None):
            for _ in range(5):
                pv.catalogue().known("x.json")
        self.assertEqual(len(built), 1)


def proposal_file(pid, title="A genuinely open question about sums"):
    import json
    return json.dumps({
        "id": pid, "title": title,
        "statement": "Let $r$ and $m$ be positive integers. " + "Decide whether every such pair has the property. " * 3,
        "why_open": "Stated as open in the 2024 survey, section 3, with no proof since.",
        "references": ["https://arxiv.org/abs/2401.00001"], "fields": ["Number Theory"], "proposer": "alice",
    })


class FakeGitHub:
    """The pull request endpoints process() reads and writes, for proposals that already have three approvals."""

    def __init__(self, prs, approvers=("v1", "v2", "v3")):
        import base64
        self.prs, self.calls, self.merged, self.bodies = prs, [], [], {}  # prs: number -> (file name, file text)
        self.approvers, self.b64 = approvers, lambda s: base64.b64encode(s.encode()).decode()

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append((method, path))
        if method == "POST" and path.endswith("/comments"):
            self.bodies[int(path.split("/")[4])] = fields["body"]
        parts = path.split("?")[0].split("/")
        if path.startswith("users/"):
            return {"type": "User", "created_at": day(400)}
        if "/collaborators/" in path:
            return {"permission": "write"}
        num = int(parts[4]) if len(parts) > 4 and parts[4].isdigit() else None
        if parts[3] == "pulls" and len(parts) == 5:
            return {"state": "open", "user": {"login": "alice"}, "head": {"sha": f"h{num}"}, "labels": [],
                    "created_at": day(5), "draft": False}
        if parts[-1] == "files":
            name, _ = self.prs[num]
            return [{"filename": f"content/proposals/{name}", "status": "added", "changes": 10, "sha": f"b{num}"}]
        if parts[3] == "git":
            return {"size": 100, "content": self.b64(self.prs[int(parts[-1][1:])][1])}
        if parts[-1] == "reviews":
            return [{"state": "APPROVED", "user": {"login": v}, "commit_id": f"h{num}"} for v in self.approvers]
        if parts[-1] == "merge":
            self.merged.append(num)
            return {"merged": True}
        if parts[-1] in ("labels", "comments", "dispatches") or parts[-2] == "comments":
            return [] if method == "GET" else {}
        raise AssertionError(path)


class ProcessWithOneCatalogue(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        write_catalogue(self.tmp.name, {"accepted-one.json": '{"id": "accepted-one", "title": "An accepted community problem"}'})
        for p in (mock.patch.object(pv.proposal_check, "ROOT", self.tmp.name), mock.patch.object(pv, "_catalogue", None),
                  mock.patch.object(pv, "TRUSTED_PATH", os.path.join(self.tmp.name, "none")),
                  mock.patch.object(pv, "_trusted", None), mock.patch.object(pv, "DRY", False),
                  mock.patch.object(pv.time, "sleep"), mock.patch.object(pv, "_writes", {"n": 0, "last": 0.0})):
            p.start()
            self.addCleanup(p.stop)
        pv._qual.clear()
        self.addCleanup(pv._qual.clear)

    def test_merge_then_same_title_refused_in_the_same_pass(self):
        gh = FakeGitHub({1: ("open-sums.json", proposal_file("open-sums")),
                         2: ("open-sums-again.json", proposal_file("open-sums-again")),       # same title
                         3: ("core-1.json", proposal_file("core-1", "Something else entirely"))})          # listed id
        with mock.patch.object(pv, "api", gh):
            self.assertTrue(pv.process(1))
            self.assertIsNone(pv.process(2))
            self.assertIsNone(pv.process(3))
        self.assertEqual(gh.merged, [1])
        self.assertIn("open-sums", pv.catalogue().known()[0])

    def test_same_id_as_a_proposal_merged_in_the_pass_is_refused_before_merging(self):
        """Review 12 Dec: known(skip_file) left out the file just merged, so the second pull request adding the same
        file was told "merging" and its merge then failed."""
        gh = FakeGitHub({1: ("dup-id.json", proposal_file("dup-id", "First title about open sums")),
                         2: ("dup-id.json", proposal_file("dup-id", "A different title about products"))})
        with mock.patch.object(pv, "api", gh):
            self.assertTrue(pv.process(1))
            self.assertIsNone(pv.process(2))
        self.assertEqual(gh.merged, [1])
        self.assertIn("id dup-id is already used", gh.bodies[2])
        self.assertNotIn("merging", gh.bodies[2])
        self.assertNotIn(("PUT", "repos/o/r/pulls/2/merge"), gh.calls)

    def test_a_refused_write_stops_with_write_budget(self):
        def refusing(path, method="GET", fields=None, paginate=False):
            if method != "GET":
                raise RuntimeError(f"{method} {path}: gh: You have exceeded a secondary rate limit (HTTP 403)")
            return FakeGitHub({1: ("open-sums.json", proposal_file("open-sums"))})(path, method, fields, paginate)
        with mock.patch.object(pv, "api", refusing):
            with self.assertRaises(pv.WriteBudget):
                pv.process(1)

    def test_other_write_errors_stay_errors(self):
        def broken(path, method="GET", fields=None, paginate=False):
            raise RuntimeError("PUT x: gh: Pull Request is not mergeable (HTTP 405)")
        with mock.patch.object(pv, "api", broken), self.assertRaises(RuntimeError):
            pv.write("repos/o/r/pulls/1/merge", "PUT", {}, reserved=True)

    def test_maths_inequality_merges(self):
        gh = FakeGitHub({1: ("open-sums.json", proposal_file("open-sums").replace("Let $r$ and $m$", "Let $r<m$"))})
        with mock.patch.object(pv, "api", gh):
            self.assertTrue(pv.process(1))
        self.assertEqual(gh.merged, [1])

    def test_rules_unchanged_two_approvals_wait(self):
        gh = FakeGitHub({1: ("open-sums.json", proposal_file("open-sums"))}, approvers=("v1", "v2"))
        with mock.patch.object(pv, "api", gh):
            self.assertIsNone(pv.process(1))
        self.assertEqual(gh.merged, [])


def listed(n, kind="proposal", labelled=False):
    title = f"Problem proposal: p{n}" if kind == "proposal" else f"Write-up: w{n}"
    return {"number": n, "title": title, "labels": [{"name": pv.LABEL if kind == "proposal" else "writeup"}] if labelled else []}


class Coverage(unittest.TestCase):
    """12 Dec: each pass (300 s) restarted from the oldest of ~650 open proposals and reached ~100; the newest ~550 were
    never counted. Never-counted ones now come first, then the least recently counted, and progress is kept."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.state = os.path.join(self.tmp.name, "state.json")
        for p in (mock.patch.object(pv, "STATE_PATH", self.state), mock.patch.object(pv, "DRY", False),
                  mock.patch.object(pv.time, "sleep")):
            p.start()
            self.addCleanup(p.stop)

    def run_pass(self, rows, writeups=(), per_pr=1.0, budget=0, fail=(), writes=0, max_writes=0, writes_log=None,
                 refuse=(), search_fail=None, closed=()):
        """One pass of main() with a fake clock: each process() call takes per_pr seconds and makes `writes` writes
        (a number, or pull request -> number); GitHub answers 403 to the writes of the pull requests in `refuse`."""
        clock = [0.0]
        done = []
        search = FakeSearch({"problem proposal": rows, "write-up": list(writeups)}, fail=search_fail)

        def api(path, method="GET", fields=None, paginate=False):
            if method == "GET":
                return search(path)
            if writes_log is not None:
                writes_log.append((clock[0], method, path))
            if int(path.split("/")[4]) in refuse:
                raise RuntimeError(f"{method} {path}: gh: You have exceeded a secondary rate limit (HTTP 403)")
            return {}

        def process(n, kind):
            clock[0] += per_pr
            done.append(n)
            if n in closed:
                return "closed"
            for _ in range(writes.get(n, 0) if isinstance(writes, dict) else writes):
                pv.write(f"repos/o/r/issues/{n}/comments", "POST", {"body": "x"})
            if n in fail:
                raise RuntimeError("502")
        with mock.patch.object(pv, "api", api), mock.patch.object(pv, "process", process), \
                mock.patch.object(pv, "MAX_SECONDS", budget), mock.patch.object(pv.time, "monotonic", lambda: clock[0]), \
                mock.patch.object(pv.dt, "datetime", FakeDatetime), mock.patch.object(pv, "MAX_WRITES", max_writes), \
                mock.patch.object(pv, "_writes", {"n": 0, "last": -10.0}), \
                mock.patch.object(pv.time, "sleep", lambda d: clock.__setitem__(0, clock[0] + d)):
            FakeDatetime.tick()
            pv.main()
        return done

    def test_write_budget_stops_the_pass_with_room_to_finish(self):
        """12 Dec review: ~550 never-counted proposals x (label + comment) would pass GitHub's ~500 content-creating
        requests an hour, shared with tools/review_vote.py."""
        rows = [listed(n) for n in range(1, 21)]
        log = []
        first = self.run_pass(rows, writes=2, max_writes=10, writes_log=log)
        self.assertEqual(first, [1, 2, 3, 4])  # 8 writes; a fifth would leave none for a merge and the dispatch
        self.assertEqual(len(log), 8)
        gaps = [b[0] - a[0] for a, b in zip(log, log[1:])]
        self.assertTrue(all(g >= pv.WRITE_GAP - 1e-9 for g in gaps), gaps)
        self.assertEqual(self.run_pass(rows, writes=2, max_writes=10), [5, 6, 7, 8], "never counted still first")

    def test_a_403_stops_the_pass_and_leaves_that_pull_request_first(self):
        rows = [listed(n) for n in range(1, 6)]
        self.assertEqual(self.run_pass(rows, writes=1, max_writes=40, refuse={2}), [1, 2])
        import json
        with open(self.state, encoding="utf-8") as f:
            self.assertEqual(set(json.load(f)), {"1"}, "#2 is not marked counted")
        self.assertEqual(self.run_pass(rows, writes=1, max_writes=40)[:1], [2])

    def test_a_failed_search_page_keeps_the_state(self):
        """Review 12 Dec: a partial listing pruned the state to the pull requests listed, and saved it."""
        import json
        rows = [listed(n) for n in range(1, 651)]
        self.run_pass(rows)  # all 650 counted
        got = self.run_pass(rows, search_fail={("problem proposal", 3): 3})  # only the 200 oldest listed
        self.assertEqual(len(got), 200)
        with open(self.state, encoding="utf-8") as f:
            self.assertEqual(len(json.load(f)), 650, "#201-650 keep their last count")
        self.assertEqual(self.run_pass(rows, budget=1.5)[:2], [201, 202], "and come in their turn, not as never counted")
        self.run_pass([listed(n) for n in range(1, 11)])  # a complete listing: the others are closed
        with open(self.state, encoding="utf-8") as f:
            self.assertEqual(set(json.load(f)), {str(n) for n in range(1, 11)})

    def test_seen_closed_leaves_the_state_even_with_an_incomplete_listing(self):
        import json
        rows = [listed(n) for n in range(1, 151)]
        self.run_pass(rows)
        self.run_pass(rows, closed={5}, search_fail={("problem proposal", 2): 3})
        with open(self.state, encoding="utf-8") as f:
            st = json.load(f)
        self.assertNotIn("5", st)
        self.assertEqual(len(st), 149)

    def test_reserved_writes_are_never_refused(self):
        with mock.patch.object(pv, "api", lambda *a, **k: {}), mock.patch.object(pv, "MAX_WRITES", 2), \
                mock.patch.object(pv, "_writes", {"n": 2, "last": 0.0}), mock.patch.object(pv.time, "sleep"):
            with self.assertRaises(pv.WriteBudget):
                pv.write("repos/o/r/issues/1/comments", "POST", {})
            pv.write("repos/o/r/pulls/1/merge", "PUT", {}, reserved=True)
            self.assertEqual(pv._writes["n"], 3)

    def test_budget_hit_inside_a_pull_request_leaves_it_first_for_next_pass(self):
        rows = [listed(n) for n in range(1, 6)]
        with mock.patch.object(pv, "PR_WRITES", 0):  # let the in-loop check pass, so the write itself refuses
            got = self.run_pass(rows, writes={1: 1, 2: 5}, max_writes=4)
        self.assertEqual(got, [1, 2])
        import json
        with open(self.state, encoding="utf-8") as f:
            self.assertEqual(set(json.load(f)), {"1"})
        self.assertEqual(self.run_pass(rows)[:1], [2])

    def test_newest_listed_when_search_stops_at_a_thousand(self):
        rows = [listed(n) for n in range(1, 1251)]
        fake = FakeSearch({"problem proposal": rows})
        with mock.patch.object(pv, "api", fake):
            got = [i["number"] for i in pv.open_prs("problem proposal")]
        self.assertEqual(got, list(range(1, 1251)))
        self.assertEqual(len(fake.calls), 13)  # 10 oldest-first pages, then newest-first until they meet

    def test_over_two_thousand_the_oldest_and_newest_are_listed(self):
        rows = [listed(n) for n in range(1, 2501)]
        with mock.patch.object(pv, "api", FakeSearch({"problem proposal": rows})):
            got = [i["number"] for i in pv.open_prs("problem proposal")]
        self.assertEqual(got, list(range(1, 1001)) + list(range(1501, 2501)))

    def test_changed_since_last_count_comes_after_never_counted(self):
        t = "2026-12-12T10:00:00Z"
        old = "2026-12-01T00:00:00Z"
        row = lambda n, upd, created=old: {**listed(n, labelled=True), "updated_at": upd, "created_at": created}
        state = {str(n): {"t": t} for n in range(1, 6)}
        state["5"] = {"t": "2026-12-12T09:00:00Z"}  # counted earlier than the others, unchanged
        with mock.patch.object(pv, "NOW", pv.ts("2026-12-12T12:00:00Z")):
            todo = [(row(1, "2026-12-12T10:01:00Z"), "proposal"),       # our own tally edit, 60 s after: not changed
                    (row(2, "2026-12-12T11:00:00Z"), "proposal"),       # a review an hour later: changed
                    (row(3, t, "2026-12-10T11:00:00Z"), "proposal"),    # its 48 h window opened at 11:00: changed
                    (row(4, t, "2026-12-11T11:00:00Z"), "proposal"),    # window opens tomorrow: not changed
                    (row(5, old), "proposal"),
                    (listed(6), "proposal")]                            # never counted
            got = [it["number"] for it, _ in pv.order(todo, state)]
        self.assertEqual(got, [6, 2, 3, 5, 1, 4])
        state.update({"2": {"t": "2026-12-12T11:30:00Z"}, "3": {"t": "2026-12-12T11:30:00Z"}})
        with mock.patch.object(pv, "NOW", pv.ts("2026-12-12T12:00:00Z")):
            self.assertFalse(pv.changed(todo[1][0], state["2"]), "counted again: no longer changed")
            self.assertFalse(pv.changed(todo[2][0], state["3"]))

    def test_never_counted_first_then_old_labels_then_least_recent(self):
        state = {"1": {"t": "2026-12-10T00:00:00Z"}, "2": {"t": "2026-12-09T00:00:00Z"}}
        todo = [(listed(1, labelled=True), "proposal"), (listed(2, labelled=True), "proposal"),
                (listed(3, labelled=True), "proposal"), (listed(4), "proposal"), (listed(5, "writeup"), "writeup"),
                (listed(6, "writeup", labelled=True), "writeup")]
        got = [it["number"] for it, _ in pv.order(todo, state)]
        self.assertEqual(got, [4, 5, 3, 6, 2, 1])

    def test_every_open_proposal_is_reached_within_a_few_passes(self):
        rows = [listed(n, labelled=n <= 100) for n in range(1, 651)]  # the oldest 100 counted by the old passes
        first = self.run_pass(rows, per_pr=1.7, budget=270)
        self.assertEqual(first[:5], [101, 102, 103, 104, 105], "never counted first")
        self.assertLess(len(first), 650)
        seen = set(first)
        for _ in range(4):
            seen |= set(self.run_pass(rows, per_pr=1.7, budget=270))
        self.assertEqual(seen, set(range(1, 651)))

    def test_rotation_continues_where_the_last_pass_stopped(self):
        rows = [listed(n, labelled=True) for n in range(1, 31)]
        a, b, c, d = (self.run_pass(rows, budget=9.5) for _ in range(4))  # 10 a pass
        self.assertEqual(a + b + c, list(range(1, 31)), "30 in three passes, none twice")
        self.assertEqual(d, list(range(1, 11)), "then the least recently counted again")

    def test_time_budget_stops_the_pass_and_keeps_progress(self):
        rows = [listed(n) for n in range(1, 101)]
        done = self.run_pass(rows, per_pr=3, budget=30)
        self.assertEqual(len(done), 11)  # the check runs before each pull request: 0, 3, ..., 30 s
        import json
        with open(self.state, encoding="utf-8") as f:
            self.assertEqual(set(json.load(f)), {str(n) for n in done})

    def test_no_budget_counts_everything(self):
        rows = [listed(n) for n in range(1, 201)]
        self.assertEqual(self.run_pass(rows, per_pr=5), list(range(1, 201)))

    def test_an_error_is_a_turn_too(self):
        rows = [listed(n) for n in range(1, 6)]
        self.assertEqual(self.run_pass(rows, fail={1}, budget=2), [1, 2, 3])
        self.assertEqual(self.run_pass(rows, fail={1}, budget=2), [4, 5, 1])

    def test_closed_pull_requests_leave_the_state(self):
        self.run_pass([listed(n) for n in range(1, 4)])
        self.run_pass([listed(n) for n in (2, 3)])
        import json
        with open(self.state, encoding="utf-8") as f:
            self.assertEqual(set(json.load(f)), {"2", "3"})

    def test_unreadable_state_starts_over(self):
        Path(self.state).write_text("{broken", encoding="utf-8")
        self.assertEqual(self.run_pass([listed(n) for n in range(1, 4)]), [1, 2, 3])
        Path(self.state).write_text('{"1": "nonsense", "2": {"t": 5}}', encoding="utf-8")
        self.assertEqual(self.run_pass([listed(n) for n in range(1, 4)]), [1, 2, 3])

    def test_dry_run_writes_no_state(self):
        with mock.patch.object(pv, "DRY", True):
            self.run_pass([listed(n) for n in range(1, 4)])
        self.assertFalse(os.path.exists(self.state))

    def test_without_a_state_file_never_counted_still_come_first(self):
        """proposals.yml keeps no state: the label alone puts the never-counted ones first."""
        with mock.patch.object(pv, "STATE_PATH", ""):
            got = self.run_pass([listed(n, labelled=n < 4) for n in range(1, 7)], budget=2)
        self.assertEqual(got, [4, 5, 6])


class FakeDatetime(dt.datetime):
    """datetime.now(): 30 minutes later on each pass and a second later on each call, so the counts are ordered."""
    _t = dt.datetime(2026, 12, 12, tzinfo=dt.timezone.utc)

    @classmethod
    def tick(cls):
        cls._t += dt.timedelta(minutes=30)

    @classmethod
    def now(cls, tz=None):
        cls._t += dt.timedelta(seconds=1)
        return cls._t


class MathsIsNotHtml(unittest.TestCase):
    """12 Dec: "$r<m$" was refused as an HTML tag. The tag check skips the maths the site typesets (lib/render.ts),
    and nothing else changes."""

    def errs(self, **kw):
        import json
        obj = json.loads(proposal_file("open-sums"))
        obj.update(kw)
        return pv.proposal_check.check(obj, "open-sums.json", "alice")

    def html(self, **kw):
        return [e for e in self.errs(**kw) if "no HTML" in e or e.startswith("authors")]

    def test_inequalities_in_maths_pass(self):
        long = " Decide whether every such pair has the property, for all large enough values."
        for field, text in (("statement", "Let $r<m$ and $0<x<1$." + long), ("statement", "Show $$a<b$$ always." + long),
                            ("statement", r"Show \[ n<k \] for all such." + long), ("why_open", "Known for $r<m$ only; the survey says open."),
                            ("title", "Sums with $r<m$ terms"), ("title", "Sums with $$r<m$$ terms")):
            with self.subTest(field=field, text=text):
                self.assertEqual(self.errs(**{field: text}), [])

    def test_html_outside_maths_still_refused(self):
        long = " Decide whether every such pair has the property, for all large enough values."
        for field, text in (("statement", "Let r<m be integers." + long), ("statement", "Let $r$ <b>bold</b>." + long),
                            ("statement", "Code `$` <img src=x> $x$." + long), ("statement", "Unclosed $r<m" + long),
                            ("statement", r"Not maths on the site: \(r<m\)." + long),
                            ("why_open", "See <a href=x>here</a> for the survey that says open."),
                            ("title", r"Sums with \[r<m\] terms"), ("title", "Sums <script>")):
            with self.subTest(field=field, text=text):
                self.assertTrue(any("no HTML" in e for e in self.errs(**{field: text})))

    def test_links_and_file_commands_refused_inside_maths_too(self):
        long = " Decide whether every such pair has the property, for all large enough values."
        for text in (r"Let $\href{https://x.y}{r}<m$." + long, "Let $javascript:r<m$." + long,
                     r"Let $\input{x}$." + long, "Let $data:r$." + long):
            with self.subTest(text=text):
                self.assertTrue(any("no HTML" in e for e in self.errs(statement=text)))

    def test_authors_keep_the_plain_rule(self):
        self.assertTrue(self.html(authors=["$a<b$"]))
        self.assertEqual(self.html(authors=["Ada Lovelace"]), [])

    def test_bad_re_is_the_two_parts(self):
        pc = pv.proposal_check
        self.assertEqual(pc.BAD_RE.pattern, pc.TAG_RE.pattern + "|" + pc.REST_RE.pattern)
        self.assertEqual(pc.BAD_RE.flags, pc.TAG_RE.flags)
        self.assertEqual(pc.BAD_RE.flags, pc.REST_RE.flags)

    def test_same_maths_as_the_site(self):
        src = Path(__file__).resolve().parents[1].joinpath("lib", "render.ts")
        if not src.exists():
            self.skipTest("lib/render.ts not in this checkout")
        text = src.read_text(encoding="utf-8")
        self.assertIn("const re = /" + pv.proposal_check.STATEMENT_PARTS_RE.pattern + "/g;", text)
        self.assertIn("const re = /" + pv.proposal_check.TITLE_MATH_RE.pattern + "/g;", text)
        self.assertIn("trust: false", text)


class ControlCharacters(unittest.TestCase):
    """lib/render.ts marks the maths it took out of a statement with U+0000; control characters are refused."""

    def errs(self, **kw):
        import json
        obj = json.loads(proposal_file("open-sums"))
        obj.update(kw)
        return pv.proposal_check.check(obj, "open-sums.json", "alice")

    def test_refused_in_every_text_field(self):
        long = " Decide whether every such pair has the property, for all large enough values."
        for field, text in (("statement", "Let \u00000\u0000 be." + long), ("why_open", "Open\x07 since the 2024 survey, with no proof published since."),
                            ("title", "Sums of \x1b[31m terms"), ("title", "Sums of \x85 terms"), ("statement", "Del \x7f" + long)):
            with self.subTest(field=field, text=text):
                self.assertTrue(any("control characters" in e for e in self.errs(**{field: text})))
        self.assertTrue(self.errs(authors=["Ada\x00 Lovelace"]))

    def test_tabs_and_line_breaks_still_allowed(self):
        long = " Decide whether every such pair has the property, for all large enough values."
        self.assertEqual(self.errs(statement="Line one.\n\nLine\ttwo.\r\n" + long), [])

    def test_accepted_proposals_on_main_still_pass(self):
        pdir = Path(__file__).resolve().parents[1].joinpath("content", "proposals")
        files = sorted(pdir.glob("*.json")) if pdir.is_dir() else []
        if not files:
            self.skipTest("content/proposals not in this checkout")
        import json
        for f in files:
            with self.subTest(f=f.name):
                obj = json.loads(f.read_text(encoding="utf-8"))
                self.assertEqual(pv.proposal_check.check(obj, f.name), [])


class Defaults(unittest.TestCase):
    """No merger_loop.sh change (it would restart the merger and re-copy every slot): proposal_vote.py takes its
    merger settings from what merger_loop.sh already exports (MERGER_V2=1, OMA_TOKEN_FILE=$ROOT/.app_token)."""

    def settings(self, **env):
        import json
        import subprocess
        base = {k: v for k, v in os.environ.items() if k not in (
            "MERGER_V2", "OMA_TOKEN_FILE", "PROPOSAL_VOTE_STATE", "MAX_SECONDS", "MAX_WRITES", "WRITE_GAP")}
        code = ("import json, sys; sys.path.insert(0, sys.argv[1]); import proposal_vote as pv; "
                "print(json.dumps([pv.STATE_PATH, pv.MAX_SECONDS, pv.MAX_WRITES, pv.WRITE_GAP]))")
        tools = str(Path(__file__).resolve().parents[1] / "tools")
        out = subprocess.run([sys.executable, "-I", "-c", code, tools], env={**base, "REPO": "o/r", **env},
                             capture_output=True, text=True, check=True).stdout
        return json.loads(out)

    def test_in_the_merger(self):
        self.assertEqual(self.settings(MERGER_V2="1", OMA_TOKEN_FILE="/w/m/.app_token"),
                         ["/w/m/proposal_vote_state.json", 270.0, 40, 2.0])

    def test_elsewhere_no_state_and_no_time_limit(self):
        self.assertEqual(self.settings(), ["", 0.0, 40, 2.0])

    def test_explicit_settings_win(self):
        self.assertEqual(self.settings(MERGER_V2="1", OMA_TOKEN_FILE="/w/m/.app_token", PROPOSAL_VOTE_STATE="/s.json",
                                       MAX_SECONDS="100", MAX_WRITES="10", WRITE_GAP="3"), ["/s.json", 100.0, 10, 3.0])

    def test_at_most_80_writes_an_hour(self):
        self.assertLessEqual(self.settings()[2] * 2, 80, "two passes an hour")

    def test_merger_loop_unchanged(self):
        src = Path(__file__).resolve().parents[1].joinpath("tools", "merger_loop.sh").read_text(encoding="utf-8")
        self.assertIn("export MERGER_V2=1", src)
        self.assertIn('OMA_TOKEN_FILE="$ROOT/.app_token"', src)
        self.assertIn('timeout 300 sh -c', src)


if __name__ == "__main__":
    unittest.main(verbosity=1)
