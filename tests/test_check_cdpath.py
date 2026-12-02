"""Check verdict paths with CDPATH set. Run: python3 -I tests/test_check_cdpath.py"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class CheckCDPathTests(unittest.TestCase):
    def test_relative_paths_with_cdpath(self):
        for script_path in ("relative", "absolute"):
            with self.subTest(script_path=script_path), tempfile.TemporaryDirectory() as tmp:
                repo = Path(tmp)
                (repo / "tools").mkdir()
                (repo / "data").mkdir()
                (repo / "reports").mkdir()
                for name in ("check.sh", "lint.py"):
                    shutil.copyfile(ROOT / "tools" / name, repo / "tools" / name)
                (repo / "data/catalog.json").write_text('{"problems":[]}', encoding="utf-8")

                script = Path("tools/check.sh")
                if script_path == "absolute":
                    script = repo / script
                result = subprocess.run(
                    ["bash", str(script), "invalid.txt", "reports/verdict.json"],
                    cwd=repo,
                    env=dict(os.environ, CDPATH="."),
                    capture_output=True,
                    text=True,
                )

                self.assertEqual(result.returncode, 1, result.stderr)
                report = repo / "reports/verdict.json"
                self.assertTrue(report.is_file(), result.stderr)
                verdict = json.loads(report.read_text(encoding="utf-8"))
                self.assertEqual(verdict["verdict"], "rejected")
                self.assertTrue(verdict["reason"].startswith("lint:"))


if __name__ == "__main__":
    unittest.main()
