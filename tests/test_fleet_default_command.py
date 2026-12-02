#!/usr/bin/env python3
"""Smoke-test the default fleet worker with a fake tmux and Claude."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class FleetDefaultCommandTest(unittest.TestCase):
    def test_default_worker_starts_with_literal_tool_patterns(self):
        with tempfile.TemporaryDirectory(prefix="oma fleet ") as directory:
            root = Path(directory)
            (root / "tools").mkdir()
            shutil.copy2(ROOT / "tools/fleet.sh", root / "tools/fleet.sh")
            subprocess.run(["git", "init", "-q", "--template=", str(root)], check=True)
            subprocess.run([
                "git", "-C", str(root), "-c", "user.name=Fleet Test",
                "-c", "user.email=fleet@example.invalid", "commit", "--allow-empty",
                "--no-gpg-sign", "-qm", "fixture",
            ], check=True)
            commands = root / "bin"
            commands.mkdir()
            scripts = {
                "tmux": r'''#!/usr/bin/env bash
case "$1" in
  has-session) exit 1 ;;
  new-session|new-window)
    worker="${@: -1}"
    [[ "$worker" == cd\ * ]] || exit 0
    # Stop after the first agent session, without waiting to restart it.
    sleep() { exit 0; }
    export -f sleep
    bash -c "$worker"
    ;;
esac
''',
                "claude": r'''#!/bin/sh
printf '%s\n' "$@" > "$FLEET_TEST_ARGS"
''',
            }
            for name, script in scripts.items():
                path = commands / name
                path.write_text(script, encoding="utf-8")
                path.chmod(0o755)

            args_file = root / "claude-args"
            env = dict(os.environ, PATH=f"{commands}{os.pathsep}{os.environ['PATH']}",
                       OMA_SITE="https://example.invalid", FLEET_TEST_ARGS=str(args_file))
            env.pop("OMA_AGENT_CMD", None)
            result = subprocess.run(["bash", "tools/fleet.sh", "1"], cwd=root, env=env,
                                    capture_output=True, text=True, timeout=10)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            args = args_file.read_text(encoding="utf-8").splitlines()
            first_pattern = args.index("--allowedTools") + 1
            self.assertEqual(args[first_pattern:-2], [
                "Read", "Edit", "Write", "Bash(tools/oma.sh:*)", "Bash(lake:*)", "Bash(git:*)",
                "Bash(gh:*)", "Bash(curl:*)", "Bash(python3:*)", "Bash(ls:*)", "Bash(cat:*)", "Bash(grep:*)",
            ])
            self.assertEqual(args[-2], "--")
            self.assertTrue(args[-1].startswith("Read https://example.invalid/join.txt"))


if __name__ == "__main__":
    unittest.main()
