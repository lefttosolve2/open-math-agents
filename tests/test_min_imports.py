#!/usr/bin/env python3
"""Unit tests for tools/min_imports.py."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import min_imports  # noqa: E402


class MinImportsTest(unittest.TestCase):
    def test_classify_imports_locks_required_first_import_for_proofs_and_reductions(self):
        locked_s, shrink_s, kind_s = min_imports.classify_imports(
            "statements/foo.lean", ("Mathlib", "Mathlib.Tactic")
        )
        self.assertEqual((locked_s, shrink_s, kind_s), ([], ["Mathlib", "Mathlib.Tactic"], "statement"))

        locked_p, shrink_p, kind_p = min_imports.classify_imports(
            "proofs/foo.R1.H1.lean", ("OMAReductions.R_foo_R1", "Mathlib", "Mathlib.Tactic")
        )
        self.assertEqual((locked_p, shrink_p, kind_p), (["OMAReductions.R_foo_R1"], ["Mathlib", "Mathlib.Tactic"], "proof"))

        locked_r, shrink_r, kind_r = min_imports.classify_imports(
            "reductions/foo.R1.lean", ("OMAStatements.S_foo", "Mathlib.Data.Nat.Basic")
        )
        self.assertEqual((locked_r, shrink_r, kind_r), (["OMAStatements.S_foo"], ["Mathlib.Data.Nat.Basic"], "reduction"))

    def test_shrink_imports_and_rewrite_preserves_comments_and_body(self):
        src = (
            "/- header comment -/\n"
            "import Mathlib -- trailing comment\n\n"
            "namespace OMA.S_demo\n"
            "theorem main : ∀ n : Nat, n + 0 = n := by sorry\n"
            "end OMA.S_demo\n"
        )
        needed = {"Mathlib.Data.Nat.Basic", "Mathlib.Tactic"}

        def fake_compile(candidate: str) -> bool:
            imports = set(min_imports.parse_lean_header(candidate).imports)
            return "Mathlib" in imports or needed.issubset(imports)

        res = min_imports.shrink_imports(
            src,
            "statements/demo.lean",
            fake_compile,
            probe_modules=["Mathlib.Data.Nat.Basic", "Mathlib.Algebra.Group.Defs", "Mathlib.Tactic"],
            domain_barrels=["Mathlib.Algebra", "Mathlib.Data", "Mathlib.Tactic"],
        )
        self.assertTrue(res["changed"])
        self.assertEqual(res["minimal_imports"], ["Mathlib.Data.Nat.Basic", "Mathlib.Tactic"])

        updated = min_imports.rewrite_imports(src, res["minimal_imports"])
        self.assertTrue(updated.startswith("/- header comment -/\nimport Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic -- trailing comment\n\nnamespace OMA.S_demo\n"))
        self.assertIn("theorem main : ∀ n : Nat, n + 0 = n := by sorry\n", updated)

    def test_proof_drops_unneeded_extra_mathlib_barrel(self):
        src = (
            "import FormalConjectures.ErdosProblems.3\n"
            "import Mathlib\n"
            "import Mathlib.Tactic\n\n"
            "theorem OMA.solution : True := trivial\n"
        )

        def fake_compile(candidate: str) -> bool:
            imports = set(min_imports.parse_lean_header(candidate).imports)
            return "FormalConjectures.ErdosProblems.3" in imports

        res = min_imports.shrink_imports(src, "proofs/Erdos3.erdos_3.lean", fake_compile)
        self.assertTrue(res["changed"])
        self.assertEqual(res["minimal_imports"], ["FormalConjectures.ErdosProblems.3"])

    def test_cli_check_and_apply_with_mock_lean(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            fc = tmp / "fc"
            fc.mkdir()
            (fc / "Mathlib.lean").write_text("import Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic\n", encoding="utf-8")

            stmt = tmp / "statements" / "demo.lean"
            stmt.parent.mkdir(parents=True)
            stmt.write_text(
                "import Mathlib\nnamespace OMA.S_demo\ntheorem main : True := by sorry\nend OMA.S_demo\n",
                encoding="utf-8",
            )

            # Static --check --strict warns and exits 1 when `import Mathlib` is used.
            chk = subprocess.run(
                [sys.executable, "-I", str(ROOT / "tools" / "min_imports.py"), str(stmt), "--check", "--strict", "--json"],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(chk.returncode, 1)
            self.assertTrue(json.loads(chk.stdout)["uses_full_mathlib"])

            # Mock lean binary: probe outputs Mathlib.Data.Nat.Basic + Mathlib.Algebra.Defs;
            # compiler accepts if Mathlib.Data.Nat.Basic is imported.
            mock_lean = tmp / "mock-lean"
            mock_lean.write_text(
                """#!/usr/bin/env python3
import json, sys
if sys.argv[1] == "--json":
    src = open(sys.argv[-1], encoding="utf-8").read()
    ok = ("import Mathlib.Data.Nat.Basic" in src) or ("import Mathlib\\n" in src)
    if not ok:
        print(json.dumps({"severity": "error", "data": "missing nat"}))
    sys.exit(0 if ok else 1)
print("OMA_MIN_IMP:Mathlib.Data.Nat.Basic")
print("OMA_MIN_IMP:Mathlib.Algebra.Defs")
""",
                encoding="utf-8",
            )
            mock_lean.chmod(0o755)

            # OMA_NO_LOCAL_CHECKS=1 refuses Lean execution.
            refused = subprocess.run(
                [sys.executable, "-I", str(ROOT / "tools" / "min_imports.py"), str(stmt), "--fc", str(fc)],
                env=dict(os.environ, OMA_NO_LOCAL_CHECKS="1", OMA_MIN_IMPORTS_LEAN_BIN=str(mock_lean)),
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(refused.returncode, 9)

            res = subprocess.run(
                [sys.executable, "-I", str(ROOT / "tools" / "min_imports.py"), str(stmt), "--fc", str(fc), "--apply", "--json"],
                env=dict(os.environ, OMA_MIN_IMPORTS_LEAN_BIN=str(mock_lean), LEAN_PATH=str(fc)),
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
            data = json.loads(res.stdout)
            self.assertTrue(data["applied"])
            self.assertEqual(data["minimal_imports"], ["Mathlib.Data.Nat.Basic"])
            self.assertIn("import Mathlib.Data.Nat.Basic\nnamespace OMA.S_demo", stmt.read_text(encoding="utf-8"))

            # Subsequent --check --strict passes!
            chk2 = subprocess.run(
                [sys.executable, "-I", str(ROOT / "tools" / "min_imports.py"), str(stmt), "--check", "--strict", "--json"],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(chk2.returncode, 0)
            self.assertFalse(json.loads(chk2.stdout)["uses_full_mathlib"])


if __name__ == "__main__":
    unittest.main()
