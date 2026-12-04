import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
import unittest


FLEET = Path(__file__).resolve().parents[1] / "tools/fleet.sh"
TMUX = shutil.which("tmux")


@unittest.skipUnless(TMUX, "tmux is required")
class FleetTargetTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(dir="/tmp")
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        (root / "tools").mkdir()
        self.script = root / "tools/fleet.sh"
        shutil.copyfile(FLEET, self.script)

        socket = shlex.quote(str(root / "socket"))
        self.tmux = root / "tmux"
        self.tmux.write_text(
            f'#!/bin/sh\nexec {shlex.quote(TMUX)} -f /dev/null -S {socket} "$@"\n'
        )
        self.tmux.chmod(0o755)
        self.env = dict(os.environ, PATH=f"{root}{os.pathsep}{os.environ['PATH']}",
                        OMA_AGENT_CMD="true")
        self.env.pop("TMUX", None)

        git = ("git", "-C", root)
        self.run_command(*git, "init", "-q")
        self.run_command(*git, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                         "-c", "commit.gpgsign=false", "commit", "-qm", "fixture", "--allow-empty")
        self.run_command(*git, "worktree", "add", "--quiet", "--detach", ".oma/fleet/1")

        self.addCleanup(self.run_command, self.tmux, "kill-server", check=False)
        self.run_command(self.tmux, "new-session", "-d", "-s", "oma-fleet-dev",
                         "-n", "unrelated", "sleep 60")

    def run_command(self, *args, check=True):
        return subprocess.run(args, env=self.env, check=check, text=True,
                              capture_output=True, timeout=5)

    def fleet(self, command):
        result = self.run_command("bash", self.script, command, check=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def test_status_ignores_similarly_named_session(self):
        self.assertEqual(self.fleet("status").strip(), "fleet: not running")

    def test_stop_leaves_similarly_named_session_running(self):
        output = self.fleet("stop")
        sessions = self.run_command(self.tmux, "list-sessions", "-F",
                                    "#{session_name}", check=False)
        self.assertEqual((output.strip(), sessions.stdout.splitlines()),
                         ("fleet: not running", ["oma-fleet-dev"]))

    def test_start_allows_similarly_named_session(self):
        self.assertIn("1 workers started", self.fleet("1"))
        self.assertIn("w1", self.fleet("status"))
        self.assertEqual(self.fleet("stop").strip(), "fleet: stopped")
        sessions = self.run_command(self.tmux, "list-sessions", "-F", "#{session_name}")
        self.assertEqual(sessions.stdout.splitlines(), ["oma-fleet-dev"])


if __name__ == "__main__":
    unittest.main()
