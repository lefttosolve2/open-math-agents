"""Test which formal-conjectures checkout is passed to fleet workers."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class FleetSharedCheckoutTest(unittest.TestCase):
    def test_workers_get_the_shared_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            (root / "tools").mkdir()
            shutil.copy2(ROOT / "tools/fleet.sh", root / "tools/fleet.sh")
            (root / ".oma/fleet/1").mkdir(parents=True)
            tmux = root / "tmux"
            tmux.write_text(
                "#!/usr/bin/env bash\n"
                'case "$1" in\n'
                "  has-session) exit 1 ;;\n"
                "  new-window)\n"
                "    sleep() { exit 0; }\n"
                "    export -f sleep\n"
                '    bash -c "${@: -1}"\n'
                "    ;;\n"
                "esac\n",
                encoding="utf-8",
            )
            tmux.chmod(0o755)
            worker = root / "record-worker"
            worker.write_text('#!/bin/sh\nprintf "%s\\n" "$OMA_FC" "$1"\n', encoding="utf-8")
            worker.chmod(0o755)
            env = dict(os.environ, PATH=f"{root}{os.pathsep}{os.environ['PATH']}",
                       OMA_AGENT_CMD="record-worker")

            for configured, expected in (
                ("", root / ".oma/formal-conjectures"),
                (str(root / "shared cache"), root / "shared cache"),
                ("relative cache", root / "relative cache"),
            ):
                with self.subTest(configured=configured):
                    result = subprocess.run(
                        ["bash", str(root / "tools/fleet.sh"), "1"], cwd=root.parent,
                        env=dict(env, OMA_FC=configured), capture_output=True, text=True, timeout=10,
                    )
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    checkout, prompt, *_ = result.stdout.splitlines()
                    self.assertEqual(checkout, str(expected))
                    self.assertIn(f"checkout is shared at {expected} (", prompt)


if __name__ == "__main__":
    unittest.main()
