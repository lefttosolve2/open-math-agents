"""Run after tools/oma.sh setup or with OMA_FC pointing to the pinned checkout."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class LibraryExportTest(unittest.TestCase):
    def test_public_declarations_are_audited_individually(self):
        source = """import Lean
namespace Demo
theorem seed (p : Prop) (hp : p) : p := hp
theorem reuse (p : Prop) (hp : p) : p := seed p hp
private theorem hidden : True := True.intro
axiom unverified : False
theorem unchecked : True := False.elim unverified
theorem indirect : True := unchecked
end Demo
"""
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Sample.lean"
            report = Path(tmp) / "report.json"
            file.write_text(source + (ROOT / "tools/oma_library.lean").read_text())
            project = os.environ.get("OMA_FC", ROOT / ".oma/formal-conjectures")
            subprocess.run(["lake", "env", "lean", file], cwd=project, check=True,
                           env={**os.environ, "OMA_LIBRARY_REPORT": str(report)})
            rows = {row["name"]: row for row in json.loads(report.read_text())}

        self.assertEqual(set(rows), {"Demo.seed", "Demo.reuse"})
        self.assertEqual(rows["Demo.reuse"]["directTheorems"], ["Demo.seed"])
        self.assertEqual(rows["Demo.reuse"]["axioms"], [])
        self.assertEqual(rows["Demo.seed"]["line"], 3)
        self.assertIn("p → p", rows["Demo.seed"]["statement"])


if __name__ == "__main__":
    unittest.main()
