#!/usr/bin/env python3
"""Check how tools/check.sh resolves a caller-supplied verdict path."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest


CHECK = Path(__file__).resolve().parents[1] / "tools" / "check.sh"


class VerdictPathTest(unittest.TestCase):
    def test_missing_directory_is_a_checker_fault(self):
        with tempfile.TemporaryDirectory() as cwd:
            # The old fallback is /dev, an existing directory it cannot overwrite.
            result = subprocess.run(
                ["bash", str(CHECK), "invalid-input", "./missing/dev"],
                cwd=cwd, capture_output=True, text=True, timeout=20,
            )
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn("cannot resolve verdict directory", result.stderr)
            self.assertIn("./missing/dev", result.stderr)

    def test_existing_directory_receives_the_verdict(self):
        with tempfile.TemporaryDirectory() as cwd:
            Path(cwd, "out").mkdir()
            result = subprocess.run(
                ["bash", str(CHECK), "invalid-input", "./out/verdict.json"],
                cwd=cwd, capture_output=True, text=True, timeout=20,
            )
            self.assertEqual(result.returncode, 1, result.stderr)
            verdict = json.loads(Path(cwd, "out", "verdict.json").read_text(encoding="utf-8"))
            self.assertEqual(verdict["verdict"], "rejected")


if __name__ == "__main__":
    unittest.main()
