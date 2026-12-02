#!/usr/bin/env python3
"""Check that a successful compile must also produce a verdict."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


CHECK = Path(__file__).resolve().parents[1] / "tools" / "check.sh"


class VerdictWriteTest(unittest.TestCase):
    def test_accepted_verdict_must_be_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("bin", "data", "fc", "tools", "out"):
                (root / name).mkdir()
            shutil.copy2(CHECK, root / "tools" / "check.sh")
            (root / "data" / "catalog.json").write_text('{"meta":{"upstreamCommit":"fixture"}}')
            (root / "tools" / "lint.py").write_text(
                "import json, sys\n"
                "kind = 'statement' if sys.argv[1].startswith('statements/') else 'proof'\n"
                "print(json.dumps(dict(ok=True, type=kind, imports='Mathlib', theorem='Fixture.main')))\n"
            )
            for name, body in (
                ("git", "printf 'fixture\\n'\n"),
                ("timeout", 'shift\nexec "$@"\n'),
                ("lake", '''grep '^#print "OMA_AUDIT_' "${@: -1}" || true
printf "'Fixture.main' does not depend on any axioms\\n"
'''),
            ):
                path = root / "bin" / name
                path.write_text("#!/usr/bin/env bash\n" + body)
                path.chmod(0o755)
            env = dict(os.environ, PATH=f"{root / 'bin'}{os.pathsep}{os.environ['PATH']}", OMA_FC=str(root / "fc"))

            for directory in ("proofs", "statements"):
                candidate = f"{directory}/fixture.lean"
                (root / directory).mkdir()
                (root / candidate).write_text("-- compiler fixture\n")
                (root / "fc" / "lakefile.toml").touch()
                for output, status in ((f"{directory}-verdict.json", 0), ("out", 2)):
                    with self.subTest(candidate=candidate, output=output):
                        result = subprocess.run(
                            ["bash", "tools/check.sh", candidate, output],
                            cwd=root, env=env, capture_output=True, text=True, timeout=10,
                        )
                        self.assertEqual(result.returncode, status, result.stderr)
                        if status == 0:
                            self.assertEqual(json.loads((root / output).read_text())["verdict"], "accepted")
                        else:
                            self.assertIn(f"/{output}:", result.stderr)


if __name__ == "__main__":
    unittest.main()
