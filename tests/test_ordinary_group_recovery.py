"""Run the ordinary group leader and inspect the actual commits on a private Git remote."""
import base64
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


class OrdinaryGroupRecovery(unittest.TestCase):
    size = 5

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.origin = self.root / "origin.git"
        seed = self.root / "seed"
        git(self.root, "init", "-q", "--bare", "-b", "main", str(self.origin))
        git(self.root, "init", "-q", "-b", "main", str(seed))
        git(seed, "config", "user.name", "fixture")
        git(seed, "config", "user.email", "fixture@example.test")
        (seed / "proofs").mkdir()
        (seed / "proofs/base.lean").write_text("base\n")
        git(seed, "add", ".")
        git(seed, "commit", "-qm", "base")
        self.main = git(seed, "rev-parse", "HEAD")
        self.heads = {}
        for pr in range(1, self.size + 1):
            git(seed, "checkout", "-q", "--detach", self.main)
            (seed / f"proofs/{pr}.lean").write_text(f"accepted {pr}\n")
            git(seed, "add", ".")
            git(seed, "commit", "-qm", f"submission {pr}")
            self.heads[pr] = git(seed, "rev-parse", "HEAD")
        git(seed, "push", "-q", self.origin.as_uri(), "main",
            *(f"{sha}:refs/pull/{pr}/head" for pr, sha in self.heads.items()))
        self.shim = self.root / "bin"
        self.shim.mkdir()
        wrapper = self.shim / "git"
        wrapper.write_text("""#!/bin/sh
case " $* " in
  *" fetch "*" refs/oma/req/"*) echo slot >> "$ATTEMPTS.fetch-order" ;;
  *" fetch "*" --atomic "*) echo remote >> "$ATTEMPTS.fetch-order" ;;
esac
case " $* " in
  *" fetch "*" --atomic "*)
    if [ "$FAULT" = move-during-fetch ]; then
      "$REAL_GIT" --git-dir="$ORIGIN" update-ref refs/pull/3/head "$OTHER" || exit 1
    fi ;;
  *" push "*)
    for arg do tip=$arg; done
    echo "$tip" >> "$ATTEMPTS"
    count=$(wc -l < "$ATTEMPTS")
    if [ "$count" -eq 1 ] || [ "$FAULT" = permanent ] || { [ "$FAULT" = twice ] && [ "$count" -eq 2 ]; }; then
      case "$FAULT" in
        landed) "$REAL_GIT" "$@" || exit 1 ;;
        changed-head) "$REAL_GIT" --git-dir="$ORIGIN" update-ref refs/pull/2/head "$OTHER" || exit 1 ;;
        changed-main) "$REAL_GIT" --git-dir="$ORIGIN" update-ref refs/heads/main "$OTHER" || exit 1 ;;
        policy) echo "RPC failed: HTTP 403" >&2; exit 1 ;;
        limited) echo "RPC failed: HTTP 429" >&2; exit 1 ;;
        server) echo "The requested URL returned error: 502" >&2; exit 1 ;;
        none|move-during-fetch) exec "$REAL_GIT" "$@" ;;
      esac
      echo "RPC failed: connection reset" >&2
      exit 1
    fi ;;
esac
exec "$REAL_GIT" "$@"
""")
        wrapper.chmod(0o755)

    def run_group(self, fault="none", missing=(), remaining=900, fast=False, deadlines=None, resume=False,
                  local_slots=()):
        workspace = Path(tempfile.mkdtemp(dir=self.root))
        self.fetch_order = workspace / "attempts.fetch-order"
        work = workspace / "work_1"
        work.mkdir()
        base = work / "base"
        git(self.origin, "update-ref", "refs/heads/main", self.main)
        for pr, head in self.heads.items():
            git(self.origin, "update-ref", f"refs/pull/{pr}/head", head)
        git(work, "clone", "-q", "--depth=1", self.origin.as_uri(), str(base))
        git(base, "fetch", "-q", "--depth=1", "origin", "refs/pull/1/head")
        for pr in missing:
            git(self.origin, "update-ref", "-d", f"refs/pull/{pr}/head")
        (workspace / "base").symlink_to(base, target_is_directory=True)
        policy = base / ".github"
        policy.mkdir()
        (policy / "merger-push-gap").write_text("0\n")
        if fast:
            (policy / "merger-group-build").write_text("use 1 4102444800\n")
            (base / "tools").mkdir()
            shutil.copy(ROOT / "tools/group_commits.py", base / "tools")
        spool = workspace / "spool"
        (spool / "req").mkdir(parents=True)
        (spool / "res").mkdir()
        for pr, head in self.heads.items():
            name = f"1600000000000000{pr:03}.{pr}.{os.getpid()}"
            title = base64.b64encode(f"proof (#{pr})".encode()).decode()
            source = "-"
            if pr in local_slots:
                source = self.root / "seed/.git"
                git(source, "update-ref", f"refs/oma/req/{pr}", head)
            (spool / "req" / name).write_text(
                f"{pr}\t{head}\tproofs/{pr}.lean\tnew\t{os.getpid()}\t{title}\t{source}\n")
            if deadlines is not None:
                (spool / "req" / (".deadline." + name)).write_text(f"{int(time.time()) + deadlines[pr]}\n")
        # Call the production leader with its own lock, spool and spacing clock.
        script = (ROOT / "tools/git_merge.sh").read_text()
        settings = script[script.index("REFS_FAIL="):script.index("\nmerge_alone()")]
        leader = script[script.index("\ntry_group_build()"):script.index("\nfor (( ROUND=")]
        leader = leader.replace("/tmp/oma-last-group-push", '"$GITHUB_WORKSPACE/clock"')
        env = {k: v for k, v in os.environ.items() if not k.startswith("OMA_")}
        env.update(GITHUB_WORKSPACE=str(workspace), Q=str(spool), REAL_GIT=shutil.which("git"),
                   ORIGIN=str(self.origin), OTHER=self.heads[1], FAULT=fault,
                   ATTEMPTS=str(workspace / "attempts"), PATH=str(self.shim) + os.pathsep + env["PATH"],
                   OMA_VERDICT_DEADLINE=str(int(time.time()) + remaining))
        cmd = """
G="git -C base"; MAXCHAIN=60; RACE="non-fast-forward"; MYREPO=$(git -C base rev-parse --absolute-git-dir)
ID=(-c user.name=fixture -c user.email=fixture@example.test)
exec 8>"$GITHUB_WORKSPACE/main.lock"; flock 8; lead
"""
        for _ in range(2 if resume else 1):
            run = subprocess.run(["bash", "-u", "-c", settings + leader + cmd], cwd=work, env=env,
                                 capture_output=True, text=True, timeout=60)
            self.assertEqual(run.returncode, 0, run.stderr)
        results = {int(p.name.split(".")[1]): p.read_text().split() for p in (spool / "res").iterdir()}
        for row in (spool / "req").glob("[0-9]*"):
            self.assertTrue((row.parent / (".rq." + row.name)).is_file())
            results[int(row.name.split(".")[1])] = ["WAIT"]
        self.assertEqual(set(results), set(self.heads), run.stderr)
        return results, (workspace / "attempts").read_text().splitlines()

    def assert_published(self, results, expected):
        tip = self.main
        for pr in expected:
            status, commit = results[pr]
            self.assertEqual(status, "OK")
            self.assertEqual(git(self.origin, "show", "-s", "--format=%P", commit), f"{tip} {self.heads[pr]}")
            path = f"proofs/{pr}.lean"
            self.assertEqual(git(self.origin, "diff", "--name-only", tip, commit), path)
            self.assertEqual(git(self.origin, "rev-parse", f"{commit}:{path}"),
                             git(self.origin, "rev-parse", f"{self.heads[pr]}:{path}"))
            tip = commit
        self.assertEqual(git(self.origin, "rev-parse", "main"), tip)

    def test_missing_ref_does_not_split_healthy_heads(self):
        for fault, deferred in [("none", {4}), ("move-during-fetch", {3, 4}), ("server", {4})]:
            with self.subTest(fault=fault):
                outcomes, pushes = self.run_group(fault, missing={4})
                self.assertEqual({pr for pr, row in outcomes.items() if row[0] == "DEFER"}, deferred)
                self.assert_published(outcomes, [pr for pr in self.heads if pr not in deferred])
                self.assertEqual(len(pushes), 2 if fault == "server" else 1)
                self.assertEqual(len(set(pushes)), 1)

    def test_cached_worker_head_is_recovered_before_the_remaining_remote_heads(self):
        outcomes, pushes = self.run_group(missing={4}, local_slots={2})
        self.assertEqual(self.fetch_order.read_text().splitlines(), ["slot", "remote"])
        self.assertEqual(outcomes[4][0], "DEFER")
        self.assert_published(outcomes, [1, 2, 3, 5])
        self.assertEqual(len(pushes), 1)

    def test_same_verified_chain_is_retried_or_confirmed(self):
        for fault, fast, attempts in [("reset", False, 2), ("server", True, 2), ("landed", False, 1)]:
            with self.subTest(fault=fault):
                outcomes, pushes = self.run_group(fault, fast=fast)
                self.assert_published(outcomes, self.heads)
                self.assertEqual(len(pushes), attempts)
                self.assertEqual(len(set(pushes)), 1)

    def test_retry_is_bounded_and_requires_live_pins_and_time(self):
        for fault, remaining, attempts in [("changed-head", 900, 1), ("changed-main", 900, 1),
                                          ("policy", 900, 1), ("limited", 900, 1),
                                          ("permanent", 900, 2), ("reset", 20, 1)]:
            with self.subTest(fault=fault, remaining=remaining):
                outcomes, pushes = self.run_group(fault, remaining=remaining)
                for pr, row in outcomes.items():
                    self.assertEqual(row[0], "DEFER" if fault == "changed-head" and pr == 2 else "ALONE")
                self.assertEqual(len(pushes), attempts)
                self.assertEqual(len(set(pushes)), 1)
                expected = self.heads[1] if fault == "changed-main" else self.main
                self.assertEqual(git(self.origin, "rev-parse", "main"), expected)

    def test_one_short_deadline_does_not_split_the_rest(self):
        deadlines = {pr: (180 if pr == 1 else 800) for pr in self.heads}
        outcomes, pushes = self.run_group("permanent", deadlines=deadlines)
        self.assertEqual(outcomes[1][0], "ALONE")
        self.assertEqual({outcomes[pr][0] for pr in self.heads if pr != 1}, {"WAIT"})
        self.assertEqual(git(self.origin, "rev-parse", "main"), self.main)
        self.assertEqual(len(pushes), 2)
        self.assertEqual(len(set(pushes)), 1)
        recovered, pushes = self.run_group("twice", deadlines=deadlines, resume=True)
        self.assertEqual(recovered[1][0], "ALONE")
        self.assert_published(recovered, [pr for pr in self.heads if pr != 1])
        self.assertEqual(len(pushes), 3)
        exhausted, pushes = self.run_group("permanent", deadlines=deadlines, resume=True)
        self.assertEqual({row[0] for row in exhausted.values()}, {"ALONE"})
        self.assertEqual(len(pushes), 4)

    def test_individual_writer_can_take_the_lock_during_the_cooldown(self):
        base = self.root / "base"
        git(self.root, "clone", "-q", self.origin.as_uri(), str(base))
        (base / ".github").mkdir()
        (base / ".github/merger-push-gap").write_text("6\n")
        spool = self.root / "oma-merge-spool"
        (spool / "res").mkdir(parents=True)
        individual = spool / "res" / f"1600000000000000000.99.{os.getpid()}"
        individual.write_text("ALONE\t-\n")
        (self.root / "oma-last-group-push").write_text(f"{int(time.time())}\n")
        script = self.root / "worker.sh"
        script.write_text((ROOT / "tools/git_merge.sh").read_text().replace("/tmp/oma-", str(self.root / "oma-")))
        marker = self.root / "sleeping"
        sleep = self.shim / "sleep"
        sleep.write_text('#!/bin/sh\ntouch "$SLEEPING"\nexec /bin/sleep "$@"\n')
        sleep.chmod(0o755)
        env = {k: v for k, v in os.environ.items() if not k.startswith("OMA_")}
        env.update(GITHUB_WORKSPACE=str(self.root), PATH=str(self.shim) + os.pathsep + env["PATH"], REAL_GIT=shutil.which("git"),
                   MODE="new", PR="1", REPO="fixture/repo", HEAD_SHA=self.heads[1], FPATH="proofs/1.lean",
                   FAULT="none", ATTEMPTS=str(self.root / "attempts"), SLEEPING=str(marker))
        with subprocess.Popen(["bash", str(script)], cwd=self.root, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True) as worker:
            end = time.monotonic() + 5
            while not marker.exists() and time.monotonic() < end and worker.poll() is None:
                time.sleep(.03)
            self.assertTrue(marker.exists())
            subprocess.run(["bash", "-c", 'exec 8>"$1"; flock -n 8', "solo", str(self.root / "oma-git-merge-main.lock")],
                           check=True, env=env)
            self.assertEqual(git(self.origin, "rev-parse", "main"), self.main)
            individual.unlink()
            result, error = worker.communicate(timeout=15)
            self.assertEqual(worker.returncode, 0, error)
            self.assertEqual(git(self.origin, "rev-parse", "main"), result.strip())


if __name__ == "__main__":
    unittest.main()
