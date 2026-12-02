#!/usr/bin/env python3
"""A checkout with no Lake on PATH cannot produce a compiler verdict."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class MissingLakeTest(unittest.TestCase):
    def test_missing_lake_is_a_fault(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            for directory in ("bin", "data", "proofs", "tools"):
                (root / directory).mkdir()
            for filename in ("check.sh", "lint.py"):
                shutil.copy2(ROOT / "tools" / filename, root / "tools")

            fc = root / "fc"
            subprocess.run(["git", "init", "-q", "--template=", fc], check=True)
            git = ["git", "-C", fc]
            subprocess.run(git + [
                "-c", "user.name=Checker Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "--allow-empty", "--no-gpg-sign", "-qm", "fixture",
            ], check=True)
            pin = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
            catalog = {
                "meta": {"upstreamCommit": pin},
                "problems": [{"id": "fixture", "kind": "open", "module": "Mathlib", "decl": "fixture"}],
            }
            (root / "data/catalog.json").write_text(json.dumps(catalog), encoding="utf-8")
            candidate = "proofs/fixture.lean"
            (root / candidate).write_text(
                "import Mathlib\n\ntheorem OMA.solution : type_of% @fixture := by\n  exact?\n",
                encoding="utf-8",
            )

            bin_dir = root / "bin"
            for command in ("basename", "cat", "dirname", "git", "head", "od", "rm", "tr"):
                (bin_dir / command).symlink_to(shutil.which(command))
            (bin_dir / "python3").symlink_to(sys.executable)
            # Keep Lake off PATH even on a machine with a complete Lean toolchain.
            timeout = bin_dir / "timeout"
            timeout.write_text('#!/bin/bash\nshift\nexec "$@"\n', encoding="utf-8")
            timeout.chmod(0o755)
            result = subprocess.run(
                [shutil.which("bash"), "tools/check.sh", candidate, "verdict.json"],
                cwd=root, env=dict(os.environ, PATH=str(bin_dir), OMA_FC=str(fc)),
                capture_output=True, text=True, timeout=20,
            )
            verdict = json.loads((root / "verdict.json").read_text(encoding="utf-8"))
            self.assertTrue(verdict["ok"], verdict)
            self.assertEqual(result.returncode, 2, verdict)
            self.assertEqual(verdict["verdict"], "fault")
            self.assertIn("lake is not on PATH", verdict["reason"])


if __name__ == "__main__":
    unittest.main()
