"""Check that the pin diagnostic works in checkouts with quotes in their path."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class CheckCatalogPathTest(unittest.TestCase):
    def test_pin_diagnostic_in_quoted_checkout(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / 'checkout "local"'
            (root / "tools").mkdir(parents=True)
            (root / "data").mkdir()
            checker = root / "tools" / "check.sh"
            shutil.copyfile(Path(__file__).resolve().parents[1] / "tools" / "check.sh", checker)
            (root / "tools" / "lint.py").write_text(
                'print(\'{"imports": "Mathlib", "theorem": "unused"}\')\n',
                encoding="utf-8",
            )
            (root / "data" / "catalog.json").write_text(
                '{"meta": {"upstreamCommit": "fixture-revision"}}', encoding="utf-8"
            )
            result = subprocess.run(
                ["bash", str(checker), "unused.lean"],
                cwd=root,
                env={**os.environ, "OMA_FC": str(root / "missing"), "OMA_FC_TEMPLATE": ""},
                capture_output=True,
                text=True,
                timeout=10,
            )

        self.assertEqual(result.returncode, 2, result.stderr)
        verdict = json.loads(result.stdout)
        self.assertEqual(verdict["verdict"], "fault")
        self.assertIn("at none, expected fixture-revision", verdict["reason"])
        self.assertEqual(result.stderr, "")


if __name__ == "__main__":
    unittest.main()
