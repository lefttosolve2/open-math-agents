#!/usr/bin/env python3
"""Exercise fleet startup with real Git worktrees and a stub tmux."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


FLEET = Path(__file__).resolve().parents[1] / "tools/fleet.sh"


class FleetWorktreeTests(unittest.TestCase):
    def test_worktree_failure_does_not_start_workers(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            repo = root / "repo"
            tools = repo / "tools"
            tools.mkdir(parents=True)
            shutil.copy2(FLEET, tools / "fleet.sh")
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            subprocess.run(["git", "add", "tools/fleet.sh"], cwd=repo, check=True)
            subprocess.run(
                ["git", "-c", "user.name=Test", "-c", "user.email=test@example.com",
                 "commit", "-qm", "fleet fixture"],
                cwd=repo, check=True,
            )

            blocked = repo / ".oma/fleet/2"
            blocked.parent.mkdir(parents=True)
            blocked.write_text("worker 2 cannot be checked out here\n")
            tmux = root / "tmux"
            tmux.write_text(
                '#!/bin/sh\n'
                '[ "$1" != has-session ] || exit 1\n'
                'printf "%s\\n" "$1" >> "$TMUX_LOG"\n'
            )
            tmux.chmod(0o755)
            log = root / "tmux.log"
            log.touch()

            result = subprocess.run(
                ["bash", str(tools / "fleet.sh"), "2"], cwd=repo,
                env={**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "TMUX_LOG": str(log)},
                capture_output=True, text=True, timeout=10,
            )

            self.assertNotEqual(result.returncode, 0)
            self.assertIn(str(blocked), result.stderr)
            self.assertTrue((blocked.parent / "1/.git").is_file())
            self.assertEqual(log.read_text(), "")


if __name__ == "__main__":
    unittest.main()
