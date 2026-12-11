"""Filing order (tools/filing_order.py, tools/verdict_one.sh): an accepted single-file pull request waits while an
earlier open pull request or batch from another author has the same file at its head (issue #219053: fresh pull
requests that checked quickly were merged ahead of earlier submissions still waiting, and took the first solve).

Filing times are GitHub's (opening, reopening, retargeting, the push of the current head), files are GitHub's list of
the pull request's files: gh is stubbed with a GraphQL fixture. Unit tests of refresh/check/since/filed, then
verdict_one.sh end to end with the harness of test_site_receipt_yield.py."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

REPO = Path(__file__).resolve().parents[1]
TOOL = REPO / "tools/filing_order.py"
spec = importlib.util.spec_from_file_location("site_yield_harness", REPO / "tests/test_site_receipt_yield.py")
harness = importlib.util.module_from_spec(spec)
spec.loader.exec_module(harness)

H = lambda i: f"{i:040x}"   # a head
T0 = int(time.time()) // 60 * 60   # a listing end (unix): now, so the 120-hour bound is not passed
P9 = "proofs/mo-9.lean"

# gh stub: GraphQL answers from $GH_FIXTURE ({"prs": {n: details}, "pages": {"n:cursor": {...}}}); each call logged
GH_GQL = r'''#!/usr/bin/env python3
import json, os, re, sys
a = sys.argv[1:]
with open(os.environ["GH_GQL_LOG"], "a") as log:
    log.write(" ".join(a).replace("\n", " ") + "\n")
if os.environ.get("GH_FAIL") or a[:2] != ["api", "graphql"]:
    print("gh: Server Error (HTTP 502)", file=sys.stderr); sys.exit(1)
v = dict(x.split("=", 1) for x in a[2:] if "=" in x)
fx = json.load(open(os.environ["GH_FIXTURE"]))
q = v["query"]
cost = {"remaining": int(os.environ.get("GH_LEFT", "5000")), "cost": int(os.environ.get("GH_COST", "1"))}
if "$c:" in q:
    data = {"repository": {"pullRequest": fx["pages"].get(f"{v['n']}:{v['c']}")}, "rateLimit": cost}
elif "$n:" in q:
    data = {"repository": {"pullRequest": fx["prs"].get(v["n"])}}
else:
    data = {"repository": {f"p{n}": fx["prs"].get(n) for n in re.findall(r"p([0-9]+): pullRequest", q)},
            "rateLimit": cost}
errors = [{"type": "NOT_FOUND", "path": ["repository", k]} for k, v in data["repository"].items() if v is None]
if os.environ.get("GH_INTERNAL") and errors:   # the nulls are not NOT_FOUND but a server error
    errors = [{"type": "INTERNAL", "path": e["path"]} for e in errors]
nested = os.environ.get("GH_NESTED")   # an error inside one answer: its reopenings not returned
if nested and "$c:" not in q and isinstance(data["repository"].get(f"p{nested}"), dict):
    data["repository"][f"p{nested}"] = {**data["repository"][f"p{nested}"], "reopens": {"nodes": None}}
    errors.append({"type": "INTERNAL", "path": ["repository", f"p{nested}", "reopens", "nodes"]})
if os.environ.get("GH_PATHLESS") and "$c:" not in q:   # an error that names no pull request
    errors.append({"type": "INTERNAL", "message": "something went wrong"})
print(json.dumps({"data": data, **({"errors": errors} if errors else {})}))
'''


def iso(t):
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))


def details(n, by, head, created, files=(P9,), title="proof", commits=1, push=None, reopen=None, retarget=None,
            base="main", more=(), bot=False, change=None):
    """GitHub's answer for a pull request; push = (time, head after the force push); more = files past page one;
    change: path -> changeType (default ADDED)."""
    node_of = lambda p: {"path": p, "changeType": (change or {}).get(p, "ADDED")}
    node = lambda t: {"nodes": [{"createdAt": iso(t)}] if t else []}
    d = {"number": n, "headRefOid": head, "baseRefName": base, "title": title, "createdAt": iso(created),
         "author": {"login": by, "__typename": "Bot" if bot else "User"}, "commits": {"totalCount": commits},
         "pushes": {"totalCount": 1 if push else 0,
                    "nodes": [{"createdAt": iso(push[0]), "afterCommit": {"oid": push[1]}}] if push else []},
         "reopens": node(reopen), "retargets": node(retarget),
         "files": {"totalCount": len(files) + len(more), "nodes": [node_of(p) for p in files],
                   "pageInfo": {"hasNextPage": bool(more), "endCursor": "c1" if more else None}}}
    page = {"headRefOid": head, "files": {"nodes": [node_of(p) for p in more],
                                          "pageInfo": {"hasNextPage": False, "endCursor": None}}} if more else None
    return d, page


class Filing:
    """A merger root (filing/ inside), a gh stub and the listings fed to refresh."""

    def __init__(self, root):
        self.root = root
        self.dir = root / "filing"
        self.work = root / "listing"
        self.bin = root / "fbin"
        for d in (self.work, self.bin):
            d.mkdir(parents=True, exist_ok=True)
        (self.bin / "gh").write_text(GH_GQL)
        (self.bin / "gh").chmod(0o755)
        self.log = root / "gql.log"
        self.log.write_text("")

    def env(self, extra=None):
        return {**os.environ, "REPO": "example/test", "GH_FIXTURE": str(self.work / "fixture.json"),
                "GH_GQL_LOG": str(self.log), "PATH": f"{self.bin}{os.pathsep}{os.environ['PATH']}", **(extra or {})}

    def refresh(self, prs, end=T0, listed=None, fail=False, env=None):
        """prs: details() pairs (GitHub's view); listed: (number, head, created[, base, updated]) rows of the listing
        (default: prs, base main, updated "u0")."""
        fx = {"prs": {}, "pages": {}}
        for d, page in prs:
            fx["prs"][str(d["number"])] = d
            if page:
                fx["pages"][f"{d['number']}:c1"] = page
        (self.work / "fixture.json").write_text(json.dumps(fx))
        if listed is None:
            listed = [(d["number"], d["headRefOid"], d["createdAt"], d["baseRefName"]) for d, _ in prs]
        rows = []
        for row in listed:
            n, h, c, base, updated = (*row, "main", "u0")[:5] if len(row) == 3 else (*row, "u0")[:5] if len(row) == 4 else row
            rows.append({"number": n, "head": h, "created_at": c if isinstance(c, str) else iso(c), "title": "x", "by": "x",
                         "base": base, "updated_at": updated})
        (self.work / "open_all.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
        r = subprocess.run([sys.executable, "-I", TOOL, "refresh", self.root, self.work / "open_all.jsonl",
                            str(end - 120), str(end)], capture_output=True, text=True,
                           env=self.env({**({"GH_FAIL": "1"} if fail else {}), **(env or {})}))
        assert r.returncode == 0, r.stdout + r.stderr
        return r.stdout + r.stderr

    def check(self, path, author, n, head, now, env=None):
        r = subprocess.run([sys.executable, "-I", TOOL, "check", self.dir, path, author, str(n), head, str(now)],
                           check=True, capture_output=True, text=True, env=self.env(env))
        return r.stdout.splitlines()

    def decision(self, *a, **k):
        """The check's lines after "filed": what the merger acts on."""
        return self.check(*a, **k)[1:]

    def open(self):
        return json.loads((self.dir / "open.json").read_text())

    def warm(self):
        """As a merger whose warm-up is over (every open pull request read once)."""
        self.dir.mkdir(parents=True, exist_ok=True)
        (self.dir / "ready").write_text(f"{T0 - 99999}\n")

    def gql_calls(self):
        return len(self.log.read_text().splitlines())


class FilingOrderUnit(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.f = Filing(Path(t.name))

    def test_earlier_single_holds_whatever_its_title(self):
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, title="my great work"),
                        details(20, "alice", H(20), T0 - 600, title="proof: mo-9")])
        self.assertEqual(self.f.check(P9, "alice", 20, H(20), T0 + 60),
                         [f"filed {iso(T0 - 600)}", f"earlier 10 {H(10)} {iso(T0 - 9000)}"])
        # the earlier one is not held by the later one; the same author (any case) and another file: no wait
        self.assertEqual(self.f.decision(P9, "bob", 10, H(10), T0 + 60), ["clear"])
        self.assertEqual(self.f.decision(P9, "BOB", 20, H(20), T0 + 60), ["clear"])
        self.assertEqual(self.f.decision("proofs/mo-8.lean", "alice", 20, H(20), T0 + 60), ["clear"])

    def test_earlier_batch_holds_whatever_its_description(self):
        self.f.refresh([details(10, "bob", H(10), T0 - 90000, title="[batch] 2 files", files=(P9, "proofs/mo-1.lean")),
                        details(20, "alice", H(20), T0 - 600)])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60), [f"earlier 10 {H(10)} {iso(T0 - 90000)}"])
        self.assertTrue(self.f.open()["prs"]["10"]["batch"])

    def test_files_past_the_first_page(self):
        many = tuple(f"proofs/a-{i}.lean" for i in range(100))
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, title="[batch] 101 files", files=many, more=(P9,)),
                        details(20, "alice", H(20), T0 - 600)])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60), [f"earlier 10 {H(10)} {iso(T0 - 9000)}"])
        self.assertEqual(self.f.gql_calls(), 2)   # one call for both pull requests, one for the second page

    def test_rejected_at_its_head_or_closed_lets_go(self):
        prs = [details(10, "bob", H(10), T0 - 9000), details(20, "alice", H(20), T0 - 600)]
        (self.f.root / "rejected.txt").write_text("10\n")
        (self.f.root / "done").mkdir()
        (self.f.root / "done" / f"pr.10.{H(9)}").write_text("")   # rejected at an older head: holds still
        self.f.refresh(prs)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60)[0].split()[:2], ["earlier", "10"])
        (self.f.root / "done" / f"pr.10.{H(10)}").write_text("")
        self.f.refresh(prs)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60), ["clear"])
        self.f.refresh(prs[1:], end=T0 + 900)   # closed or merged: no longer listed
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 960), ["clear"])

    def test_not_into_main_or_infra_or_site_holds_nothing(self):
        for kw in ({"base": "dev"}, {"title": "[infra] tools"}, {"title": " [SITE] 3 files"}):
            with self.subTest(**kw):
                t = tempfile.TemporaryDirectory()
                self.addCleanup(t.cleanup)
                f = Filing(Path(t.name))
                f.refresh([details(10, "bob", H(10), T0 - 9000, **kw), details(20, "alice", H(20), T0 - 600)])
                self.assertTrue(f.open()["prs"]["10"]["out"])
                self.assertEqual(f.decision(P9, "alice", 20, H(20), T0 + 60), ["clear"])

    def test_force_push_onto_an_old_pull_request_is_a_new_filing(self):
        self.f.refresh([details(10, "bob", H(11), T0 - 90000, commits=3, push=(T0 - 300, H(11))),
                        details(20, "alice", H(20), T0 - 600)])
        self.assertEqual(self.f.open()["prs"]["10"]["filed"], T0 - 300)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60), ["clear"])
        self.assertEqual(self.f.decision(P9, "bob", 10, H(11), T0 + 60), [f"earlier 20 {H(20)} {iso(T0 - 600)}"])

    def test_commits_without_a_server_time_take_the_first_sighting(self):
        # a placeholder opened long ago and pushed to later (no force push, or commits after one): GitHub has no push
        # time, so the end of the listing that first showed this head; kept across listings
        for kw in ({"commits": 2}, {"commits": 3, "push": (T0 - 5000, H(99))}):
            with self.subTest(**kw):
                t = tempfile.TemporaryDirectory()
                self.addCleanup(t.cleanup)
                f = Filing(Path(t.name))
                prs = [details(10, "bob", H(10), T0 - 90000, **kw), details(20, "alice", H(20), T0 - 600)]
                f.refresh(prs)
                self.assertEqual(f.open()["prs"]["10"]["filed"], T0)
                self.assertEqual(f.decision(P9, "alice", 20, H(20), T0 + 60), ["clear"])
                f.refresh(prs, end=T0 + 900)
                self.assertEqual(f.open()["prs"]["10"]["filed"], T0)
                self.assertEqual(f.open()["prs"]["20"]["filed"], T0 - 600)

    def test_reopen_or_retarget_is_a_new_filing(self):
        self.f.refresh([details(10, "bob", H(10), T0 - 90000, reopen=T0 - 200),
                        details(11, "carol", H(11), T0 - 90000, retarget=T0 - 100),
                        details(20, "alice", H(20), T0 - 600)])
        o = self.f.open()["prs"]
        self.assertEqual((o["10"]["filed"], o["11"]["filed"]), (T0 - 200, T0 - 100))
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60), ["clear"])

    def test_warm_up_unread_hold_nothing_until_all_are_read(self):
        # switched on over open pull requests none of which is read: the first refresh reads only some (points cap)
        prs = [details(n, "bob", H(n), T0 - 9000 + n) for n in range(100, 160)] + [details(20, "alice", H(20), T0 - 600)]
        self.f.refresh(prs, env={"OMA_FILING_POINTS": "1"})   # one call: 30 pull requests read
        o = self.f.open()
        self.assertFalse(o["ready"])
        self.assertEqual(sum(1 for v in o["prs"].values() if v["files"] is None), 31)
        d = self.f.decision(P9, "alice", 20, H(20), T0 + 60)   # (#20 read first: oldest first) the 29 read hold
        self.assertEqual([l.split()[0] for l in d], ["late"] + ["earlier"] * 29)
        self.assertIn("31 earlier pull requests not read yet (warming up)", d[0])
        # a head not read yet goes ahead while warming up, filed at its first sighting
        self.assertEqual(self.f.check(P9, "carol", 159, H(159), T0 + 60)[:2], [f"filed {iso(T0)}", f"late warming up, this head is not read yet: taken as filed {iso(T0)}"])
        out = json.loads(subprocess.check_output([sys.executable, "-I", TOOL, "since", self.f.root], text=True))
        self.assertFalse(any("u" in v for v in out.values()))   # nothing unresolved for the other lanes either
        self.f.refresh(prs, end=T0 + 900)
        self.assertTrue(self.f.open()["ready"])
        self.assertTrue((self.f.dir / "ready").exists())
        # after the warm-up, an unread one holds
        self.f.refresh(prs, end=T0 + 1800, listed=[(d["number"], d["headRefOid"], d["createdAt"]) for d, _ in prs] + [(30, H(30), T0 - 9999)], fail=True)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 1860)[-1].split()[0], "unknown")

    def test_only_files_that_can_land_count(self):
        # a deleted proof, a modified statement: cannot land, hold nothing; a modified proof (shorter) can
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, title="[batch] 3", files=(P9, "statements/mo-9.lean", "proofs/mo-1.lean"),
                                change={P9: "DELETED", "statements/mo-9.lean": "MODIFIED", "proofs/mo-1.lean": "MODIFIED"}),
                        details(20, "alice", H(20), T0 - 600)])
        self.assertEqual(self.f.open()["prs"]["10"]["files"], ["proofs/mo-1.lean"])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60), ["clear"])
        # a [batch] over BATCH_MAX files lands nothing, so it holds nothing (and is not paged)
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        f = Filing(Path(t.name))
        many = tuple(f"proofs/a-{i}.lean" for i in range(30))
        f.refresh([details(10, "bob", H(10), T0 - 9000, title="[batch] big", files=many, more=(P9,)), details(20, "alice", H(20), T0 - 600)],
                  env={"BATCH_MAX": "25"})
        self.assertEqual((f.gql_calls(), f.decision(P9, "alice", 20, H(20), T0 + 60)), (1, ["clear"]))

    def test_change_types_per_lane(self):
        ch = {"proofs/r.lean": "RENAMED", "proofs/c.lean": "COPIED", "proofs/t.lean": "CHANGED", "proofs/d.lean": "DELETED",
              "proofs/m.lean": "MODIFIED", "statements/m.lean": "MODIFIED", "proofs/a.lean": "ADDED"}
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, title="[batch] 7", files=tuple(ch), change=ch)] +
                       [details(11 + i, "bob", H(11 + i), T0 - 9000, files=(p,), change=ch) for i, p in enumerate(ch)])
        o = self.f.open()["prs"]
        self.assertEqual(sorted(o["10"]["files"]), ["proofs/a.lean", "proofs/c.lean", "proofs/m.lean", "proofs/r.lean"])
        singles = {p: o[str(11 + i)]["files"] for i, p in enumerate(ch)}   # a single pull request: added, or a changed proof
        self.assertEqual({p for p, f in singles.items() if f}, {"proofs/a.lean", "proofs/m.lean"})

    def test_renames_count_twice_against_batch_max(self):
        ren = tuple(f"proofs/r-{i}.lean" for i in range(13))
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, title="[batch] 13 renames", files=ren,
                                change={p: "RENAMED" for p in ren})], env={"BATCH_MAX": "25"})
        self.assertEqual(self.f.open()["prs"]["10"]["files"], [])   # 26 entries for the batch job: it lands none

    def test_points_spent_counted_from_github(self):
        prs = [details(n, "bob", H(n), T0 - 9000) for n in range(100, 200)]
        self.f.refresh(prs, env={"GH_COST": "400", "OMA_FILING_POINTS": "1000"})   # 3 calls of 400 points: stop
        self.assertEqual(self.f.gql_calls(), 3)
        self.assertFalse(self.f.open()["ready"])

    def test_warm_up_rereads_known_ones_first(self):
        # bob's #10 and alice's #20 are read; then 60 new ones appear and #10 gets a comment (updated): with room for
        # one call, #10 is read again first and still holds alice's later #20 during the warm-up
        bob, alice = details(10, "bob", H(10), T0 - 9000), details(20, "alice", H(20), T0 - 600)
        self.f.refresh([bob, alice], listed=[(10, H(10), T0 - 9000, "main", "a"), (20, H(20), T0 - 600, "main", "a")],
                       env={"OMA_FILING_POINTS": "1"})
        (self.f.dir / "ready").unlink(missing_ok=True)   # (as if switched on with many unread)
        new = [details(n, "carol", H(n), T0 - 300) for n in range(100, 160)]
        self.f.refresh([bob, alice] + new, end=T0 + 900, env={"OMA_FILING_POINTS": "1"},
                       listed=[(10, H(10), T0 - 9000, "main", "b"), (20, H(20), T0 - 600, "main", "a")] +
                              [(d["number"], d["headRefOid"], d["createdAt"]) for d, _ in new])
        self.assertFalse(self.f.open()["ready"])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 960)[-1].split()[:2], ["earlier", "10"])

    def test_a_server_error_in_a_partial_answer_does_not_end_the_warm_up(self):
        listed = [(10, H(10), T0 - 9000), (20, H(20), T0 - 600)]
        self.f.refresh([details(20, "alice", H(20), T0 - 600)], listed=listed, env={"GH_INTERNAL": "1"})
        o = self.f.open()
        self.assertEqual((o["ready"], o["prs"]["20"]["by"], o["prs"]["10"]["files"]), (False, "alice", None))
        out = json.loads(subprocess.check_output([sys.executable, "-I", TOOL, "since", self.f.root], text=True))
        self.assertEqual(out["10"], {})   # warming up: matched by its title on the site, as before; no wait
        self.f.refresh([details(20, "alice", H(20), T0 - 600)], end=T0 + 900, listed=listed)   # #10 NOT_FOUND: deleted
        self.assertTrue(self.f.open()["ready"])

    def test_an_error_inside_one_answer_is_not_kept(self):
        prs = [details(10, "bob", H(10), T0 - 90000, reopen=T0 - 100), details(20, "alice", H(20), T0 - 600)]
        self.f.refresh(prs, env={"GH_NESTED": "10"})
        o = self.f.open()
        self.assertEqual((o["ready"], o["prs"]["10"]["files"], o["prs"]["20"]["by"]), (False, None, "alice"))
        self.f.refresh(prs, end=T0 + 900)   # a healthy listing reads it whole: filed at its reopening, after #20
        self.assertEqual(self.f.open()["prs"]["10"]["filed"], T0 - 100)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 960), ["clear"])

    def test_an_error_naming_no_pull_request_keeps_nothing(self):
        prs = [details(10, "bob", H(10), T0 - 9000), details(20, "alice", H(20), T0 - 600)]
        self.f.refresh(prs, env={"GH_PATHLESS": "1"})
        o = self.f.open()
        self.assertEqual((o["ready"], o["prs"]["10"]["files"], o["prs"]["20"]["files"]), (False, None, None))
        self.f.refresh(prs, end=T0 + 900)
        self.assertTrue(self.f.open()["ready"])

    def test_switched_off_and_on_warms_up_again(self):
        self.f.refresh([details(10, "bob", H(10), T0 - 9000)])
        self.assertTrue((self.f.dir / "ready").exists())
        # (merger_loop.sh filing_refresh with the switch off removes both)
        (self.f.dir / "ready").unlink()
        (self.f.dir / "open.json").unlink()
        self.f.refresh([details(n, "bob", H(n), T0 - 9000) for n in range(100, 160)], env={"OMA_FILING_POINTS": "1"})
        self.assertFalse(self.f.open()["ready"])

    def test_heads_read_once_and_unread_ones_hold(self):
        bob, alice = details(10, "bob", H(10), T0 - 9000), details(20, "alice", H(20), T0 - 600)
        self.f.refresh([bob, alice])
        self.assertEqual(self.f.gql_calls(), 1)
        self.f.refresh([bob, alice], end=T0 + 900)
        self.assertEqual(self.f.gql_calls(), 1)   # nothing new: no call
        # carol's #30 (opened before alice's filing) cannot be read: alice waits, unless it stays unread too long
        listed = [(10, H(10), T0 - 9000), (20, H(20), T0 - 600), (30, H(30), T0 - 700), (40, H(40), T0 - 10)]
        self.f.refresh([bob, alice], end=T0 + 1800, listed=listed)
        self.assertIsNone(self.f.open()["prs"]["30"]["files"])
        d = self.f.decision(P9, "alice", 20, H(20), T0 + 1860)
        self.assertEqual([l.split()[0] for l in d], ["earlier", "unknown"])
        self.assertIn("#30", d[1])
        self.assertNotIn("#40", d[1])   # opened after alice's filing: later whatever it holds
        late = self.f.decision(P9, "alice", 20, H(20), T0 + 1800 + 7201)
        self.assertEqual([l.split()[0] for l in late], ["late", "earlier"])
        # this pull request's own head not read yet: wait
        self.assertEqual(self.f.decision(P9, "carol", 30, H(30), T0 + 1860)[0].split()[0], "unknown")

    def test_failed_reads_and_outages(self):
        self.f.warm()
        self.f.refresh([details(10, "bob", H(10), T0 - 9000), details(20, "alice", H(20), T0 - 600)], fail=True)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60)[0].split()[0], "unknown")
        # no listing yet: wait, then (after OMA_FILING_STALE_GO from the merger's start) go ahead
        other = Filing(self.f.root / "other")
        self.assertEqual(other.decision(P9, "a", 1, H(1), T0)[0].split()[0], "unknown")
        other.dir.mkdir(parents=True, exist_ok=True)
        (other.dir / "started").write_text(f"{T0 - 7300}\n")
        self.assertEqual(other.decision(P9, "a", 1, H(1), T0)[0].split()[0], "late")
        # listings stopped for hours: a head not listed goes ahead (filed now), but known earlier ones still hold
        self.f.refresh([details(10, "bob", H(10), T0 - 9000), details(20, "alice", H(20), T0 - 600)])
        d = self.f.check(P9, "carol", 30, H(30), T0 + 7300)
        self.assertEqual(d[0], f"filed {iso(T0 + 7300)}")
        self.assertEqual([l.split()[0] for l in d[1:]], ["late", "earlier", "earlier"])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 7300)[0].split()[:2], ["earlier", "10"])

    def test_hold_is_bounded(self):
        self.f.refresh([details(10, "bob", H(10), T0 - 121 * 3600), details(20, "alice", H(20), T0 - 600)])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60), ["clear"])
        self.assertEqual(len(self.f.decision(P9, "alice", 20, H(20), T0 + 60, {"OMA_FILING_HOLD_HOURS": "200"})), 1)

    def test_oldest_first_and_same_time_by_number(self):
        self.f.refresh([details(10, "bob", H(10), T0 - 500), details(11, "carol", H(11), T0 - 900, title="[batch] 1"),
                        details(20, "alice", H(20), T0 - 500)])
        self.assertEqual([l.split()[1] for l in self.f.decision(P9, "alice", 20, H(20), T0 + 60)], ["11", "10"])

    def test_bot_author(self):
        self.f.refresh([details(10, "helper", H(10), T0 - 9000, bot=True), details(20, "alice", H(20), T0 - 600)])
        self.assertEqual(self.f.open()["prs"]["10"]["by"], "helper[bot]")
        self.assertEqual(self.f.decision(P9, "helper", 20, H(20), T0 + 60)[0].split()[:2], ["earlier", "10"])

    def test_since_for_the_site(self):
        self.f.warm()
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, title="anything"),
                        details(11, "carol", H(11), T0 - 900, title="[batch] 2", files=(P9, "proofs/mo-1.lean"))],
                       listed=[(10, H(10), T0 - 9000), (11, H(11), T0 - 900), (12, H(12), T0 - 5)])
        out = json.loads(subprocess.check_output([sys.executable, "-I", TOOL, "since", self.f.root], text=True))
        self.assertEqual(out, {"10": {"since": iso(T0 - 9000), "r": False, "f": P9}, "11": {"since": iso(T0 - 900), "r": False},
                               "12": {"u": 1}})
        # out of main, rejected at its head, a first-sighting time (with its head), an unread one listed for hours
        (self.f.root / "rejected.txt").write_text("11\n")
        (self.f.root / "done").mkdir()
        (self.f.root / "done" / f"pr.11.{H(11)}").write_text("")
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, base="dev"),
                        details(11, "carol", H(11), T0 - 900, title="[batch] 2", files=(P9, "proofs/mo-1.lean")),
                        details(13, "dan", H(13), T0 - 90000, commits=2)],
                       listed=[(10, H(10), T0 - 9000, "dev"), (11, H(11), T0 - 900), (12, H(12), T0 - 5), (13, H(13), T0 - 90000)],
                       end=T0 + 7300)
        out = json.loads(subprocess.check_output([sys.executable, "-I", TOOL, "since", self.f.root], text=True,
                                                 env={**os.environ, "OMA_FILING_STALE_GO": "100"}))
        self.assertEqual(out, {"10": {"x": 1}, "11": {"since": iso(T0 - 900), "r": True}, "12": {"u": 1},
                               "13": {"since": iso(T0 + 7300), "r": False, "f": P9, "h": H(13)}})

    def test_filed_for_the_batch_job(self):
        d10, _ = details(10, "bob", H(11), T0 - 90000, commits=4, push=(T0 - 300, H(11)))
        d11, _ = details(11, "bob", H(12), T0 - 90000, commits=4)
        (self.f.work / "fixture.json").write_text(json.dumps({"prs": {"10": d10, "11": d11}, "pages": {}}))
        filed = lambda n, h: subprocess.run([sys.executable, "-I", TOOL, "filed", "example/test", str(n), h],
                                            capture_output=True, text=True, env=self.f.env())
        self.assertEqual((filed(10, H(11)).stdout.strip(), filed(11, H(12)).stdout.strip()), (iso(T0 - 300), f"now {iso(T0 - 90000)}"))
        self.assertEqual(filed(10, H(10)).returncode, 1)   # not at that head on GitHub: no time

    def test_two_pull_requests_on_one_head(self):
        self.f.refresh([details(10, "bob", H(10), T0 - 9000), details(20, "alice", H(10), T0 - 600)])
        o = self.f.open()["prs"]
        self.assertEqual((o["10"]["by"], o["20"]["by"]), ("bob", "alice"))
        self.assertEqual(self.f.decision(P9, "alice", 20, H(10), T0 + 60)[0].split()[:2], ["earlier", "10"])

    def test_retargeted_away_and_back_reads_its_files_again(self):
        self.f.refresh([details(10, "bob", H(10), T0 - 90000, files=("proofs/mo-1.lean",)), details(20, "alice", H(20), T0 - 600)],
                       listed=[(10, H(10), T0 - 90000, "main", "u1"), (20, H(20), T0 - 600)])
        # retargeted to dev: out; then back to main, its files now (against main) include mo-9
        self.f.refresh([details(10, "bob", H(10), T0 - 90000, base="dev", retarget=T0 - 400), details(20, "alice", H(20), T0 - 600)],
                       end=T0 + 900, listed=[(10, H(10), T0 - 90000, "dev", "u2"), (20, H(20), T0 - 600)])
        self.assertTrue(self.f.open()["prs"]["10"]["out"])
        self.f.refresh([details(10, "bob", H(10), T0 - 90000, retarget=T0 - 700, files=(P9,)), details(20, "alice", H(20), T0 - 600)],
                       end=T0 + 1800, listed=[(10, H(10), T0 - 90000, "main", "u3"), (20, H(20), T0 - 600)])
        self.assertEqual(self.f.open()["prs"]["10"]["files"], [P9])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 1860)[0].split()[:2], ["earlier", "10"])

    def test_reopened_retargeted_or_retitled_after_it_was_read(self):
        bob = details(10, "bob", H(10), T0 - 90000, base="dev")
        alice = details(20, "alice", H(20), T0 - 600)
        self.f.refresh([bob, alice], listed=[(10, H(10), T0 - 90000, "dev", "u1"), (20, H(20), T0 - 600)])
        self.assertTrue(self.f.open()["prs"]["10"]["out"])
        calls = self.f.gql_calls()
        # retargeted to main between listings: the listing says main and updated; read again (no files)
        bob = details(10, "bob", H(10), T0 - 90000, retarget=T0 - 100)
        self.f.refresh([bob, alice], end=T0 + 900, listed=[(10, H(10), T0 - 90000, "main", "u2"), (20, H(20), T0 - 600)])
        self.assertEqual(self.f.gql_calls(), calls + 1)
        o = self.f.open()["prs"]["10"]
        self.assertEqual((o.get("out"), o["filed"]), (None, T0 - 100))   # in, filed when retargeted: after alice
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 960), ["clear"])
        # closed and reopened between listings: a new filing
        alice2 = details(20, "alice", H(20), T0 - 600, reopen=T0 + 1000)
        self.f.refresh([bob, alice2], end=T0 + 1800, listed=[(10, H(10), T0 - 90000, "main", "u2"), (20, H(20), T0 - 600, "main", "u3")])
        self.assertEqual(self.f.open()["prs"]["20"]["filed"], T0 + 1000)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 1860)[0].split()[:2], ["earlier", "10"])
        # updated again but the read fails: unknown until read (not its old place)
        self.f.refresh([bob, alice2], end=T0 + 2000, fail=True,
                       listed=[(10, H(10), T0 - 90000, "main", "u4"), (20, H(20), T0 - 600, "main", "u3")])
        self.assertIsNone(self.f.open()["prs"]["10"]["files"])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 2060)[0].split()[0], "unknown")
        self.f.refresh([bob, alice2], end=T0 + 2100, listed=[(10, H(10), T0 - 90000, "main", "u2"), (20, H(20), T0 - 600, "main", "u3")])
        # nothing updated: nothing read
        calls = self.f.gql_calls()
        self.f.refresh([bob, alice2], end=T0 + 2700, listed=[(10, H(10), T0 - 90000, "main", "u2"), (20, H(20), T0 - 600, "main", "u3")])
        self.assertEqual(self.f.gql_calls(), calls)

    def test_many_files_not_a_batch_holds_nothing_and_is_not_paged(self):
        many = tuple(f"proofs/a-{i}.lean" for i in range(100))
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, files=many, more=(P9,)), details(20, "alice", H(20), T0 - 600)])
        self.assertEqual(self.f.gql_calls(), 1)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60), ["clear"])
        out = json.loads(subprocess.check_output([sys.executable, "-I", TOOL, "since", self.f.root], text=True))
        self.assertEqual(out["10"], {"x": 1})   # the site's view=earliest does not match it by its title either
        # retitled [batch] later: its files are read then, in the same listing
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, title="[batch] 101", files=many, more=(P9,)),
                        details(20, "alice", H(20), T0 - 600)], end=T0 + 900,
                       listed=[(10, H(10), T0 - 9000, "main", "u9"), (20, H(20), T0 - 600)])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 960)[0].split()[:2], ["earlier", "10"])
        # and back to a single title: several files, holds nothing again
        self.f.refresh([details(10, "bob", H(10), T0 - 9000, files=many, more=(P9,)), details(20, "alice", H(20), T0 - 600)],
                       end=T0 + 1800, listed=[(10, H(10), T0 - 9000, "main", "u10"), (20, H(20), T0 - 600)])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 1860), ["clear"])

    def test_a_missing_pull_request_or_a_low_budget(self):
        # #30 deleted since the listing: the others still read
        self.f.refresh([details(10, "bob", H(10), T0 - 9000), details(20, "alice", H(20), T0 - 600)],
                       listed=[(10, H(10), T0 - 9000), (20, H(20), T0 - 600), (30, H(30), T0 - 99999)])
        o = self.f.open()["prs"]
        self.assertEqual((o["10"]["by"], o["30"]["files"]), ("bob", None))
        # a low GraphQL budget: stops after the call that showed it; the merger's budget_low file: no call
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        f = Filing(Path(t.name))
        prs = [details(n, "bob", H(n), T0 - 9000) for n in range(100, 160)]
        f.refresh(prs, env={"GH_LEFT": "10"})
        self.assertEqual(f.gql_calls(), 1)
        (f.root / "budget_low").write_text("")
        f.refresh(prs, end=T0 + 900)
        self.assertEqual(f.gql_calls(), 1)

    def test_changed_and_not_read_again_starts_a_fresh_wait(self):
        # both read long ago; then both change (a comment, a reopening) and the reads fail: unknown for two hours from
        # then, not from their first sighting
        bob, alice = details(10, "bob", H(10), T0 - 30000), details(20, "alice", H(20), T0 - 25000)
        self.f.refresh([bob, alice], end=T0 - 20000, listed=[(10, H(10), T0 - 30000, "main", "a"), (20, H(20), T0 - 25000, "main", "a")])
        self.f.refresh([bob, alice], end=T0, fail=True, listed=[(10, H(10), T0 - 30000, "main", "b"), (20, H(20), T0 - 25000, "main", "b")])
        self.assertEqual(self.f.open()["prs"]["10"]["unread"], T0)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60)[0].split()[0], "unknown")
        self.f.refresh([bob, alice], end=T0 + 900, fail=True, listed=[(10, H(10), T0 - 30000, "main", "b"), (20, H(20), T0 - 25000, "main", "b")])
        self.assertEqual(self.f.open()["prs"]["10"]["unread"], T0)   # (kept while unread at this head)
        out = json.loads(subprocess.check_output([sys.executable, "-I", TOOL, "since", self.f.root], text=True))
        self.assertEqual(out["10"], {"u": 1})
        late = self.f.check(P9, "alice", 20, H(20), T0 + 7300)
        self.assertEqual(late[0], f"filed {iso(T0)}")   # its own fallback: not before the change was seen
        self.assertEqual([l.split()[0] for l in late[1:]], ["late", "late", "clear"])

    def test_retargeted_to_main_after_hours_with_a_failed_read_waits_fresh(self):
        listed = lambda base, upd: [(10, H(10), T0 - 90000, base, upd), (20, H(20), T0 - 600)]
        alice = details(20, "alice", H(20), T0 - 600)
        self.f.refresh([alice], end=T0 - 20000, listed=listed("dev", "a"))   # on dev for hours: out, never read
        self.assertNotIn("unread", self.f.open()["prs"]["10"])
        self.f.refresh([alice], end=T0, fail=True, listed=listed("main", "b"))   # retargeted; the read fails
        self.assertEqual(self.f.open()["prs"]["10"]["unread"], T0)
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60)[0].split()[0], "unknown")

    def test_own_head_unread_for_hours_goes_ahead_with_known_holds(self):
        self.f.warm()
        self.f.refresh([details(10, "bob", H(10), T0 - 9000)], listed=[(10, H(10), T0 - 9000), (20, H(20), T0 - 600)])
        self.assertEqual(self.f.decision(P9, "alice", 20, H(20), T0 + 60)[0].split()[0], "unknown")
        self.f.refresh([details(10, "bob", H(10), T0 - 9000)], end=T0 + 7200,
                       listed=[(10, H(10), T0 - 9000), (20, H(20), T0 - 600)])   # listings go on, the read keeps failing
        d = self.f.check(P9, "alice", 20, H(20), T0 + 7300)
        self.assertEqual(d[0], f"filed {iso(T0)}")
        self.assertEqual([l.split()[0] for l in d[1:]], ["late", "earlier"])


class FilingOrderVerdict(unittest.TestCase):
    setUp_site = harness.SiteReceiptYieldTest.setUp
    git = harness.SiteReceiptYieldTest.git
    run_verdict = harness.SiteReceiptYieldTest.run_verdict
    assert_merged = harness.SiteReceiptYieldTest.assert_merged

    def setUp(self):
        self.setUp_site()
        (self.source / ".github").mkdir()
        (self.source / ".github/merger-filing-order").write_text("on\n")
        self.git("add", ".")
        self.git("commit", "-qm", "filing order on")
        self.filing = Filing(self.root)

    def verdict(self, others=(), switch="on", me=None, site=None, answers=()):
        # a first run builds the pull request (its head); the listing is then read; the second run decides
        self.run_verdict(switch=None, extra_env={"OMA_FILING_DIR": None})
        self.assert_merged()
        (self.slot / "base/tools/filing_order.py").write_text(TOOL.read_text())   # main's copy (the slot's checkout)
        prs = list(others)
        if me is not False:
            prs.append(me or details(7, "alice", self.head, T0 - 600))
        self.filing.refresh(prs)
        (self.slot / "base/.github/merger-filing-order").write_text(switch + "\n")
        return self.again(site=site, answers=answers)

    def again(self, site=None, answers=()):
        return self.run_verdict(switch=site, fresh=False, answers=answers,
                                extra_env={"OMA_FILING_DIR": str(self.filing.dir)})

    def assert_held(self, pattern, comment):
        self.assertTrue((self.slot / "order_hold.flag").exists(), self.out)
        self.assertNotIn("/merge", self.calls)
        self.assertNotIn("state=closed", self.calls)
        self.assertFalse((self.slot / "reason.txt").exists())
        self.assertRegex(self.out, r"(?m)^held: filing order")   # merger_loop.sh filing_hold_save keys on this
        self.assertRegex(self.out, pattern)
        self.assertEqual("/comments -f body=Waiting: an earlier open" in self.calls, comment, self.calls)

    def test_held_for_an_earlier_pull_request_with_the_file(self):
        self.verdict([details(5, "bob", H(5), T0 - 90000)])
        self.assert_held(r"earlier #5 \(filed", comment=True)
        self.again()   # asked again: still held, the comment is not repeated
        self.assert_held(r"earlier #5", comment=False)

    def test_held_for_an_earlier_batch(self):
        self.verdict([details(5, "bob", H(5), T0 - 90000, title="[batch] 2 files", files=("proofs/mo-1.lean", P9))])
        self.assert_held(r"earlier #5 \(filed", comment=True)

    def test_later_rejected_own_or_other_file_lets_go(self):
        for other in (details(9, "bob", H(9), T0 - 60), details(5, "Alice", H(5), T0 - 90000),
                      details(5, "bob", H(5), T0 - 90000, files=("proofs/mo-1.lean",))):
            with self.subTest(other=other[0]["number"]):
                self.verdict([other])
                self.assert_merged()
        (self.root / "rejected.txt").write_text("5\n")
        (self.root / "done").mkdir(exist_ok=True)
        (self.root / "done" / f"pr.5.{H(5)}").write_text("")
        self.verdict([details(5, "bob", H(5), T0 - 90000)])
        self.assert_merged()

    def test_head_not_listed_yet_waits(self):
        self.verdict([details(5, "bob", H(5), T0 - 90000)], me=False)
        self.assert_held(r"not known yet", comment=False)

    def test_switch_off_or_no_filing_dir(self):
        for switch in ("off", "", "on 1000000000"):
            with self.subTest(switch=switch):
                self.verdict([details(5, "bob", H(5), T0 - 90000)], switch=switch)
                self.assert_merged()
        self.verdict([details(5, "bob", H(5), T0 - 90000)])
        self.run_verdict(switch=None, fresh=False, extra_env={"OMA_FILING_DIR": None})
        self.assert_merged()

    def test_site_receipt_compared_with_the_filing_time(self):
        # alice's #7 opened long ago (pr.json) but its current head was force-pushed at T0 - 300: bob's site receipt
        # at T0 - 3600 came first
        at = iso(T0 - 3600)[:-1] + ".000Z"
        self.verdict(me=False)   # builds the head
        me = details(7, "alice", self.head, T0 - 90000, commits=2, push=(T0 - 300, self.head))
        self.filing.refresh([me])
        self.again(site="on", answers=[harness.receipt(P9, at=at)])
        self.assertTrue((self.slot / "order_hold.flag").exists(), self.out)
        self.assertRegex(self.out, r"(?m)^held: site receipt ")
        # switch off: compared with the opening time, as before (the receipt is later: merged)
        (self.slot / "base/.github/merger-filing-order").write_text("off\n")
        self.again(site="on", answers=[harness.receipt(P9, at=at)])
        self.assert_merged()

    def test_switch_file_on_main(self):
        self.assertEqual((REPO / ".github/merger-filing-order").read_text().split(), ["on"])


if __name__ == "__main__":
    unittest.main()
