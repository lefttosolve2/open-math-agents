"""One test per behaviour of the kit. Every Lean file here is the kit's own sample; the checker is a stand-in."""
import json
import os
import shutil
import socket
import subprocess
import tempfile
import threading
import unittest

import fixture as F
from fixture import kit, lean, row, statement

S1, S2 = "OMAStatements.S_sample_one", "OMAStatements.S_sample_two"
BOT = ("--name", "answer-bot", "--email", "answer-bot@users.noreply.github.com")


class Kit(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="queue-kit-test-")
        self.addCleanup(shutil.rmtree, self.tmp, True)

    # -- helpers ------------------------------------------------------------------------------------------------------
    def snapshot(self, rows, stamp="20261206T0700Z", data=None, site=None):
        site = site or F.site(self.tmp, data=data)
        kit("snapshot", "--repo-dir", site, "--rows", F.rows_file(rows, self.tmp), "--run", os.path.join(self.tmp, "run-" + stamp),
            "--stamp", stamp, "--write")
        return site, "queue/" + stamp

    def answer(self, site, snap, *extra, write=True, check=True):
        scratch = os.path.join(self.tmp, "scratch-" + os.path.basename(site))
        args = ["answer", "--repo-dir", site, "--snapshot", snap, "--run", scratch, "--no-fc", "--lanes", "2"] + list(extra)
        if write:
            args += ["--write"] + list(BOT)
        res = kit(*args, check=check)
        return scratch, res

    def manifest(self, site, stamp, rev=None):
        rev = rev or "answer/" + stamp
        text = F.git(site, "show", "%s:answers/%s/manifest.jsonl" % (rev, stamp))
        return {m["ref"]: m for m in map(json.loads, text.splitlines())}

    def checks(self, scratch):
        p = os.path.join(scratch, "checks.jsonl")
        return {c["ref"]: c["checks"] for c in map(json.loads, open(p))} if os.path.exists(p) else {}

    # -- behaviours ---------------------------------------------------------------------------------------------------
    def test_one_command_opens_the_snapshot_pull_request(self):
        site = F.site(self.tmp)
        remote = os.path.join(self.tmp, "remote.git")
        F.git(self.tmp, "init", "-q", "--bare", remote)
        F.git(site, "remote", "add", "origin", remote)
        a = row(101, "proofs/sample-one.lean", lean(S1, "pass"))
        args = ["snapshot", "--repo-dir", site, "--rows", F.rows_file([a], self.tmp), "--run", os.path.join(self.tmp, "r1"),
                "--repo", "o/r", "--stamp", "20261206T0700Z", "--gh", os.path.join(F.HERE, "fixtures", "gh")]
        log = os.path.join(self.tmp, "gh.log")
        kit(*args, env={"GH_LOG": log})
        self.assertFalse(os.path.exists(os.path.join(site, "queue")))
        kit(*args, "--open", env={"GH_LOG": log})
        listed = F.git(remote, "show", "queue/20261206T0700Z:queue/20261206T0700Z/list.jsonl").splitlines()
        row1 = json.loads(listed[0])
        self.assertEqual(F.git(remote, "show", "queue/20261206T0700Z:queue/20261206T0700Z/" + row1["file"]), a["content"])
        call = json.loads(open(log).read().splitlines()[-1])
        self.assertEqual(call[:2] + [call[call.index("--title") + 1]], ["pr", "create", "[infra] queue snapshot 20261206T0700Z"])

    def test_gates_1_2_and_queue_rules_decide_without_compiling(self):
        rows = [
            row(201, "proofs/../evil.lean", lean(S1, "pass")),
            row(202, "proofs/sample-one.lean", lean(S1, "pass"), gitBlob="0" * 40),
            row(203, "statements/sample-one.lean", statement()),
            row(204, "proofs/sample-two.lean", lean(S2, "pass", "-- a longer copy\n")),
            row(7, "proofs/sample-landed.lean", lean(S1, "pass", "-- landed\n"), entryHash="a" * 64),
            row(205, "proofs/sample-five.lean", lean("OMAStatements.S_sample_five", "pass")),
        ]
        site, snap = self.snapshot(rows)
        scratch, _ = self.answer(site, snap)
        m = self.manifest(site, "20261206T0700Z")
        got = {ref: (x["decision"], x["gate"]) for ref, x in m.items()}
        self.assertEqual(got, {"site:201": ("reject", "1"), "site:202": ("reject", "1"), "site:203": ("reject", "2"),
                               "site:204": ("reject", "2"), "site:7": ("landed", "queue"), "site:205": ("hold", "queue")})
        self.assertEqual(self.checks(scratch), {})

    def test_first_filing_wins_a_path_and_later_ones_are_not_compiled(self):
        early = row(301, "proofs/sample-one.lean", lean(S1, "pass", "-- first\n"))
        late = row(302, "proofs/sample-one.lean", lean(S1, "pass", "-- second\n"))
        site, snap = self.snapshot([late, early])
        scratch, _ = self.answer(site, snap)
        m = self.manifest(site, "20261206T0700Z")
        self.assertEqual((m["site:301"]["decision"], m["site:302"]["decision"]), ("land", "superseded"))
        self.assertNotIn("site:302", self.checks(scratch))

    def test_statements_go_before_their_proofs_whatever_the_filing_order(self):
        proof = row(1201, "proofs/sample-three.lean", lean("OMAStatements.S_sample_three", "pass"))
        stmt = row(1202, "statements/sample-three.lean", statement())
        site, snap = self.snapshot([proof, stmt])
        self.answer(site, snap)
        m = self.manifest(site, "20261206T0700Z")
        self.assertEqual((m["site:1202"]["decision"], m["site:1201"]["decision"]), ("land", "land"))

    def test_an_earlier_held_filing_keeps_its_claim(self):
        first = row(1301, "proofs/sample-one.lean", lean(S1, "undecided"))
        later = row(1302, "proofs/sample-one.lean", lean(S1, "pass", "-- later\n"))
        site, snap = self.snapshot([first, later])
        self.answer(site, snap)
        m = self.manifest(site, "20261206T0700Z")
        self.assertEqual((m["site:1301"]["decision"], m["site:1302"]["decision"]), ("hold", "hold"))
        self.assertIn("keeps the claim", m["site:1302"]["reason"])
        summary = json.loads(F.git(site, "show", "answer/20261206T0700Z:answers/20261206T0700Z/summary.json"))
        self.assertEqual(summary["held"], {"behind an earlier held filing": 1, "checker fault or not reached": 1})

    def test_a_failure_beside_others_is_checked_again_alone(self):
        state = os.path.join(self.tmp, "stub-state")
        os.makedirs(state)
        rows = [row(401, "proofs/sample-one.lean", lean(S1, "load")),
                row(402, "statements/sample-three.lean", statement("load")),
                row(403, "statements/sample-four.lean", statement("load"))]
        site, snap = self.snapshot(rows, data={"stub_state": state})
        scratch, _ = self.answer(site, snap, "--no-sandbox")
        modes = {ref: [(c["mode"], c["verdict"]) for c in cs] for ref, cs in self.checks(scratch).items()}
        self.assertEqual(modes["site:402"], [("batch", "rejected"), ("alone", "accepted")])
        self.assertEqual(self.manifest(site, "20261206T0700Z")["site:402"]["decision"], "land")

    def test_a_check_has_no_network(self):
        import sys
        sys.path.insert(0, os.path.join(F.ROOT, "tools"))
        import queue_kit.check as C
        if C.sandbox_kind("auto") == "none":
            self.skipTest("no sandbox on this host")
        srv = socket.socket()
        srv.bind(("127.0.0.1", 0))
        srv.listen(5)
        def serve():
            try:
                while True:
                    srv.accept()
            except OSError:
                pass
        threading.Thread(target=serve, daemon=True).start()
        self.addCleanup(srv.close)
        site, snap = self.snapshot([row(501, "statements/sample-three.lean", statement("net"))],
                                   data={"stub_port": str(srv.getsockname()[1])})
        self.answer(site, snap)
        m = self.manifest(site, "20261206T0700Z")["site:501"]
        self.assertEqual((m["decision"], m["reason"]), ("reject", "no network"))

    def test_a_pin_mismatch_stops_the_run_before_any_check(self):
        fc = os.path.join(self.tmp, "fc")
        os.makedirs(fc)
        F.git(fc, "init", "-q")
        F.git(fc, "commit", "-q", "--allow-empty", "-m", "not the pin")
        site, snap = self.snapshot([row(601, "statements/sample-three.lean", statement())])
        res = kit("answer", "--repo-dir", site, "--snapshot", snap, "--run", os.path.join(self.tmp, "s6"), "--fc", fc, check=False)
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("pin: FC is at", res.stderr)
        self.assertFalse(os.path.exists(os.path.join(self.tmp, "s6", "checks.jsonl")))

    def test_the_same_snapshot_gives_the_same_answer_and_a_dry_run_writes_nothing(self):
        rows = [row(701, "proofs/sample-one.lean", lean(S1, "pass")), row(702, "statements/sample-three.lean", statement("fail"))]
        site, snap = self.snapshot(rows)
        clones = []
        for name in ("p1", "p2"):
            d = os.path.join(self.tmp, name)
            F.git(self.tmp, "clone", "-q", "-b", "queue/20261206T0700Z", site, d)
            clones.append(d)
        self.answer(clones[0], snap, write=False)
        self.assertEqual(F.git(clones[0], "status", "--porcelain"), "")
        self.assertEqual(F.git(clones[0], "branch", "--list", "answer/*"), "")
        for d in clones:
            self.answer(d, snap)
        a, b = (F.git(d, "rev-parse", "answer/20261206T0700Z").strip() for d in clones)
        self.assertEqual(a, b)

    def test_verify_refuses_an_answer_from_an_account_not_on_the_list(self):
        site, snap = self.snapshot([row(801, "statements/sample-three.lean", statement())])
        self.answer(site, snap)
        res = kit("verify", "--repo-dir", site, "--answer", "answer/20261206T0700Z", "--snapshot-ref", "HEAD",
                  "--author", "someone-else", "--seed", "7", "--run",
                  os.path.join(self.tmp, "v8"), "--no-fc", "--all", check=False)
        self.assertEqual(res.returncode, 3)

    def test_verify_catches_an_altered_answer(self):
        rows = [row(901, "proofs/sample-one.lean", lean(S1, "pass")), row(902, "statements/sample-three.lean", statement("fail"))]
        site, snap = self.snapshot(rows)
        self.answer(site, snap)
        args = ["verify", "--repo-dir", site, "--snapshot-ref", "HEAD", "--author", "answer-bot", "--no-fc", "--all", "--lanes", "2",
                "--seed", "7"]
        good = F.git(site, "rev-parse", "answer/20261206T0700Z").strip()
        self.assertEqual(kit(*args, "--answer", good, "--run", os.path.join(self.tmp, "v9a"), check=False).returncode, 0)
        path = "answers/20261206T0700Z/manifest.jsonl"
        rows_m = [json.loads(x) for x in F.git(site, "show", "%s:%s" % (good, path)).splitlines()]
        for r in rows_m:
            if r["ref"] == "site:902":
                r.update(decision="land", gate="5", reason="kernel accepted")
        import sys
        sys.path.insert(0, os.path.join(F.ROOT, "tools"))
        from queue_kit.answer import close_list, site_outcomes, summary_of
        lines = lambda rows: "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in rows)
        files = {path: lines(rows_m),                                   # the altered answer is consistent in itself
                 "answers/20261206T0700Z/close-list.jsonl": lines(close_list(rows_m)),
                 "answers/20261206T0700Z/site-outcomes.jsonl": lines(site_outcomes(rows_m)),
                 "answers/20261206T0700Z/summary.json": json.dumps(summary_of(rows_m), ensure_ascii=False, sort_keys=True, indent=1) + "\n"}
        e = dict(F.ENV, GIT_INDEX_FILE=os.path.join(self.tmp, "idx9"))
        F.git(site, "read-tree", good, env=e)
        for name, text in files.items():
            blob = subprocess.run(["git", "-C", site, "hash-object", "-w", "--stdin"], input=text, capture_output=True,
                                  text=True).stdout.strip()
            F.git(site, "update-index", "--cacheinfo", "100644,%s,%s" % (blob, name), env=e)
        altered = F.git(site, "commit-tree", F.git(site, "write-tree", env=e).strip(), "-p", good + "^", "-m", "altered").strip()
        res = kit(*args, "--answer", altered, "--run", os.path.join(self.tmp, "v9b"), check=False)
        self.assertEqual(res.returncode, 1)
        with open(os.path.join(self.tmp, "v9b", "verify.json")) as fh:
            bad = json.load(fh)["mismatches"]
        self.assertTrue(any(b.startswith("site:902") for b in bad), bad)

    def test_the_site_job_gets_the_answer_verdict_and_its_own_checker_otherwise(self):
        rows = [row(1001, "proofs/sample-one.lean", lean(S1, "pass"))]
        site, snap = self.snapshot(rows)
        self.answer(site, snap)
        F.git(site, "checkout", "-q", "main")
        F.git(site, "merge", "-q", "--ff-only", "answer/20261206T0700Z")      # the maintainer merged the answer
        man = "answers/20261206T0700Z/manifest.jsonl"
        digest = __import__("hashlib").sha256(F.git(site, "show", "HEAD:" + man).encode()).hexdigest()

        def commit_with(text):     # as tools/site_batch.sh builds it: main plus one file
            blob = subprocess.run(["git", "-C", site, "hash-object", "-w", "--stdin"], input=text, capture_output=True,
                                  text=True).stdout.strip()
            e = dict(F.ENV, GIT_INDEX_FILE=os.path.join(self.tmp, "idx"))
            F.git(site, "read-tree", "main", env=e)
            F.git(site, "update-index", "--add", "--cacheinfo", "100644,%s,proofs/sample-one.lean" % blob, env=e)
            return F.git(site, "commit-tree", F.git(site, "write-tree", env=e).strip(), "-p", "main", "-m", "receipt").strip()

        def check(commit, pin):
            env = dict(F.ENV, WS=site, QUEUE_ANSWER=man, QUEUE_ANSWER_SHA256=pin)
            res = subprocess.run(["bash", os.path.join(site, "tools", "answer_check.sh"), "commit", os.path.join(self.tmp, "w"),
                                  "1001", commit], capture_output=True, text=True, env=env)
            return json.loads(res.stdout.strip().splitlines()[-1])["verdict"]

        self.assertEqual(check(commit_with(rows[0]["content"]), digest), "accepted")
        self.assertEqual(check(commit_with(rows[0]["content"] + "-- changed\n"), digest), "fault")   # the site's checker ran
        self.assertEqual(check(commit_with(rows[0]["content"]), "0" * 64), "fault")

    def test_land_preview_has_the_site_commit_format_and_writes_nothing(self):
        rows = [row(1102, "proofs/sample-one.lean", lean(S1, "pass"), handle="zz-sample"),
                row(1101, "statements/sample-three.lean", statement(), handle="Aa-sample")]
        site, snap = self.snapshot(rows)
        self.answer(site, snap)
        run = os.path.join(self.tmp, "land")
        kit("land", "--repo-dir", site, "--answer", "answers/20261206T0700Z", "--rev", "answer/20261206T0700Z", "--run", run)
        text = open(os.path.join(run, "land-preview.txt")).read().splitlines()
        i = text.index("[site] 2 files (claim <id>)")
        self.assertEqual([t.split()[2] for t in text[i + 2:i + 4]], ["statements/sample-three.lean", "proofs/sample-one.lean"])
        self.assertEqual(text[i + 4:i + 6], ["Submitted-by: Aa-sample (agent: sample; model: sample)",
                                             "Submitted-by: zz-sample (agent: sample; model: sample)"])
        self.assertEqual(F.git(site, "status", "--porcelain"), "")

    def test_close_is_dry_by_default_stops_at_the_first_refusal_and_resumes(self):
        repo = os.path.join(self.tmp, "main")
        os.makedirs(os.path.join(repo, "answers", "s"))
        with open(os.path.join(repo, "answers", "s", "close-list.jsonl"), "w") as fh:
            for n in (11, 12, 13):
                fh.write(json.dumps({"pr": n, "close": True, "files": [{"path": "proofs/x%d.lean" % n, "decision": "reject",
                                                                        "reason": "does not compile"}]}) + "\n")
        log = os.path.join(self.tmp, "gh.log")
        env = {"GH_LOG": log, "GH_FAIL_AT": "3", "GH_VIEW": json.dumps({"state": "OPEN", "headRefOid": "", "title": "proof"})}
        args = ["close", "--repo", "o/r", "--repo-dir", repo, "--answer", "answers/s", "--commit", "c" * 40,
                "--run", os.path.join(self.tmp, "c"), "--gh", os.path.join(F.HERE, "fixtures", "gh"), "--gap", "0"]
        kit(*args, env=env)
        self.assertFalse(os.path.exists(log))
        res = kit(*args, "--execute", env=env, check=False)
        self.assertEqual(res.returncode, 75)
        pending = [json.loads(x)["pr"] for x in open(os.path.join(self.tmp, "c", "close-pending.jsonl"))]
        self.assertEqual(pending, [12, 13])
        kit(*args, "--execute", env=dict(env, GH_FAIL_AT="0"))          # run again: continues, repeats no write
        done = sorted((d["pr"], d["step"]) for d in map(json.loads, open(os.path.join(self.tmp, "c", "close-done.jsonl"))))
        self.assertEqual(done, [(n, step) for n in (11, 12, 13) for step in ("close", "comment")])

    def test_export_reads_open_pull_requests_with_git_not_the_api(self):
        up = os.path.join(self.tmp, "up")
        F.git(self.tmp, "init", "-q", "-b", "main", up)
        F.write(up, "README", "x\n")
        F.git(up, "add", "-A")
        F.git(up, "commit", "-q", "-m", "base")
        F.write(up, "proofs/sample-one.lean", lean(S1, "pass"))
        F.git(up, "add", "-A")
        F.git(up, "commit", "-q", "-m", "submission")
        head = F.git(up, "rev-parse", "HEAD").strip()
        F.git(up, "update-ref", "refs/pull/5/head", head)
        F.git(up, "reset", "-q", "--hard", "HEAD^")
        clone = os.path.join(self.tmp, "clone")
        F.git(self.tmp, "clone", "-q", up, clone)
        page = {"pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": [{
            "number": 5, "createdAt": "2026-12-06T06:00:00Z", "author": {"login": "max-otc"}, "headRefOid": head,
            "baseRefName": "main", "body": "Agent: sample-agent\nModel: sample-model\n",
            "files": {"totalCount": 1, "nodes": [{"path": "proofs/sample-one.lean", "changeType": "ADDED"}]}}]}
        pages = os.path.join(self.tmp, "pages")
        with open(pages, "w") as fh:
            fh.write(json.dumps(page) + "\n")
        log = os.path.join(self.tmp, "gh.log")
        run = os.path.join(self.tmp, "ex")
        kit("export", "prs", "--repo", "o/r", "--clone", clone, "--out", run, "--gap", "0",
            "--gh", os.path.join(F.HERE, "fixtures", "gh"), env={"GH_LOG": log, "GH_PAGES": pages})
        rec = [json.loads(x) for x in open(os.path.join(run, "queue.jsonl"))]
        self.assertEqual([(r["pr"], r["content"], r["agent"], r["model"]) for r in rec],
                         [(5, lean(S1, "pass"), "sample-agent", "sample-model")])
        self.assertEqual(len(open(log).read().splitlines()), 1)


if __name__ == "__main__":
    unittest.main()
