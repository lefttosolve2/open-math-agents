#!/usr/bin/env python3
"""Tests for tools/check.sh fast local check path and tools/oma.sh setup improvements."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]

# Fake `lean` that supports `--run tools/oma_stage.lean`, `-o <olean> <src>`, and `--json ... <subfile>`.
FAKE_LEAN = r"""#!/usr/bin/env bash
set -eu
if [[ ${1:-} == --run ]]; then
  shift; script="$1"; shift
  # Minimal staging for test_fast_local_check: copy statements/ and reductions/ matching requested module.
  root="$1"; mod="$2"
  mkdir -p OMAStatements OMAReductions
  if [[ -d "$root/statements" ]]; then
    for f in "$root/statements"/*.lean; do
      [[ -e $f ]] || continue
      base="$(basename "$f" .lean)"
      dest="OMAStatements/S_${base//[^A-Za-z0-9]/_}.lean"
      cmp -s "$f" "$dest" 2>/dev/null || cp "$f" "$dest"
    done
  fi
  if [[ -d "$root/reductions" ]]; then
    for f in "$root/reductions"/*.lean; do
      [[ -e $f ]] || continue
      base="$(basename "$f" .lean)"
      dest="OMAReductions/R_${base//[^A-Za-z0-9]/_}.lean"
      cmp -s "$f" "$dest" 2>/dev/null || cp "$f" "$dest"
    done
  fi
  exit 0
fi
if [[ ${1:-} == -R ]]; then
  # Fast closure compilation: lean -R . -DautoImplicit=true -DrelaxedAutoImplicit=true -o <olean> <src>
  out=""
  while (( $# )); do
    if [[ $1 == -o ]]; then out="$2"; shift 2; continue; fi
    shift
  done
  mkdir -p "$(dirname "$out")"
  printf 'fake olean\n' > "$out"
  printf 'lean-compile:%s\n' "$out" >> "$OMA_TEST_TRACE"
  exit 0
fi
if [[ ${1:-} == --json ]]; then
  src="${@: -1}"
  printf 'lean-direct:%s\n' "$LEAN_PATH" >> "$OMA_TEST_TRACE"
  "$OMA_TEST_PYTHON" -I "$OMA_TEST_FAKE_LEAN_JSON" "$src" "$OMA_TEST_LOG"
  exit 0
fi
exit 95
"""

FAKE_LAKE = r"""#!/usr/bin/env bash
set -eu
if [[ ${1:-} == env && ${2:-} == printenv && ${3:-} == LEAN_PATH ]]; then
  printf 'lake-printenv\n' >> "$OMA_TEST_TRACE"
  printf '%s\n' "$OMA_TEST_LEAN_PATH"
  exit 0
fi
if [[ ${1:-} == build ]]; then
  printf 'lake-build:%s\n' "$2" >> "$OMA_TEST_TRACE"
  exit 0
fi
if [[ ${1:-} == env && ${2:-} == lean && ${3:-} == --json ]]; then
  src="${@: -1}"
  printf 'lake-env-lean\n' >> "$OMA_TEST_TRACE"
  "$OMA_TEST_PYTHON" -I "$OMA_TEST_FAKE_LEAN_JSON" "$src" "$OMA_TEST_LOG"
  exit 0
fi
exit 96
"""

FAKE_LEAN_JSON = r"""
import json, re, sys
src, log = sys.argv[1], open(sys.argv[2], encoding="utf-8").read()
nonce = re.findall(r"OMA_AUDIT_[0-9a-f]*", open(src, encoding="utf-8").read())[-1]
last = open(src, encoding="utf-8").read().count("\n")
log = log.replace("@NONCE@", nonce)
if nonce not in log:
    log = nonce + "\n" + log
seen = False
for line in log.splitlines():
    row = last - 1 if line == nonce else last if seen else 1
    seen = seen or line == nonce
    print(json.dumps({"caption": "", "data": line, "fileName": src, "pos": {"line": row, "column": 0}, "severity": "information"}))
"""


class FastLocalCheckTest(unittest.TestCase):
    def _make_fixture(self, tmp: Path):
        repo = tmp / "repo"
        fc = tmp / "fc"
        bin_dir = tmp / "bin"
        for d in ("data", "tools", "proofs", "statements", "reductions"):
            (repo / d).mkdir(parents=True)
        bin_dir.mkdir()
        subprocess.run(["git", "init", "-q", "--template=", fc], check=True)
        subprocess.run(
            ["git", "-C", fc, "-c", "user.name=T", "-c", "user.email=t@t",
             "commit", "--allow-empty", "--no-gpg-sign", "-qm", "pin"],
            check=True,
        )
        pin = subprocess.check_output(["git", "-C", fc, "rev-parse", "HEAD"], text=True).strip()
        (fc / "lakefile.toml").write_text('[package]\nname = "fc"\n', encoding="utf-8")
        (fc / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
        (fc / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)

        for rel in ("tools/check.sh", "tools/lint.py", "tools/oma_audit.lean",
                    "tools/oma_stage.lean", "data/extra.json", "data/placeholders.json"):
            shutil.copy2(ROOT / rel, repo / rel)
        catalog = json.loads((ROOT / "data" / "catalog.json").read_text(encoding="utf-8"))
        catalog["meta"]["upstreamCommit"] = pin
        (repo / "data" / "catalog.json").write_text(json.dumps(catalog), encoding="utf-8")

        (bin_dir / "lean").write_text(FAKE_LEAN, encoding="utf-8")
        (bin_dir / "lake").write_text(FAKE_LAKE, encoding="utf-8")
        (bin_dir / "lean").chmod(0o755)
        (bin_dir / "lake").chmod(0o755)
        (bin_dir / "fake_lean_json.py").write_text(FAKE_LEAN_JSON, encoding="utf-8")

        lean_path = (
            f"{fc / '.lake' / 'build' / 'lib' / 'lean'}:"
            f"{fc / '.lake' / 'packages' / 'mathlib' / '.lake' / 'build' / 'lib' / 'lean'}"
        )
        return repo, fc, bin_dir, lean_path

    def test_fast_closure_build_and_lean_path_cache(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            repo, fc, bin_dir, lean_path = self._make_fixture(tmp)
            # Pre-populate Mathlib.olean so external .olean exists.
            mathlib_ol = fc / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
            mathlib_ol.write_text("mathlib olean\n", encoding="utf-8")

            stmt_id = json.loads((repo / "data" / "extra.json").read_text(encoding="utf-8"))["problems"][0]["id"]
            s_mod = "S_" + "".join(c if c.isalnum() else "_" for c in stmt_id)
            r_mod = "R_" + "".join(c if c.isalnum() else "_" for c in f"{stmt_id}.R1")
            (repo / f"statements/{stmt_id}.lean").write_text(
                f"import Mathlib\nnamespace OMA.{s_mod}\ntheorem main : True := by sorry\nend OMA.{s_mod}\n",
                encoding="utf-8",
            )
            (repo / f"reductions/{stmt_id}.R1.lean").write_text(
                f"import OMAStatements.{s_mod}\nnamespace OMA.{r_mod}\n"
                f"def H1 : Prop := ∀ n : ℕ, n + 0 = n\ndef H2 : Prop := ∀ n : ℕ, 0 + n = n\n"
                f"theorem main : H1 → H2 → type_of% @OMA.{s_mod}.main := by sorry\nend OMA.{r_mod}\n",
                encoding="utf-8",
            )
            sub = f"proofs/{stmt_id}.R1.H1.lean"
            (repo / sub).write_text(
                f"import OMAReductions.{r_mod}\ntheorem OMA.solution : OMA.{r_mod}.H1 := by trivial\n",
                encoding="utf-8",
            )

            log_file = tmp / "lean.log"
            log_file.write_text("'OMA.solution' does not depend on any axioms\n", encoding="utf-8")
            trace = tmp / "trace.log"
            verdict = tmp / "verdict.json"
            env = dict(
                os.environ,
                PATH=f"{bin_dir}:{os.environ['PATH']}",
                OMA_FC=str(fc),
                OMA_TEST_TRACE=str(trace),
                OMA_TEST_LEAN_PATH=lean_path,
                OMA_TEST_LOG=str(log_file),
                OMA_TEST_PYTHON=sys.executable,
                OMA_TEST_FAKE_LEAN_JSON=str(bin_dir / "fake_lean_json.py"),
            )

            # Run 1: caches LEAN_PATH, compiles S_* then R_* directly, runs direct `lean --json` (NO `lake build`!)
            res1 = subprocess.run(["bash", "tools/check.sh", sub, str(verdict)], cwd=repo, env=env, capture_output=True, text=True)
            self.assertEqual(res1.returncode, 0, res1.stderr + verdict.read_text(encoding="utf-8"))
            self.assertEqual(json.loads(verdict.read_text(encoding="utf-8"))["verdict"], "accepted")
            lines1 = trace.read_text(encoding="utf-8").splitlines()
            self.assertIn("lake-printenv", lines1)
            self.assertFalse(any(line.startswith("lake-build:") for line in lines1), lines1)
            self.assertFalse(any(line == "lake-env-lean" for line in lines1), lines1)
            self.assertEqual(
                [line for line in lines1 if line.startswith("lean-compile:")],
                [
                    f"lean-compile:.lake/build/lib/lean/OMAStatements/{s_mod}.olean",
                    f"lean-compile:.lake/build/lib/lean/OMAReductions/{r_mod}.olean",
                ],
            )
            self.assertTrue(any(line.startswith("lean-direct:") for line in lines1), lines1)
            self.assertTrue((fc / ".lake" / "oma_lean_path.cache").is_file())

            # Run 2: LEAN_PATH cache hit, .oleans up-to-date -> zero `lake` calls and zero re-compiles!
            trace.unlink()
            res2 = subprocess.run(["bash", "tools/check.sh", sub, str(verdict)], cwd=repo, env=env, capture_output=True, text=True)
            self.assertEqual(res2.returncode, 0, res2.stderr)
            lines2 = trace.read_text(encoding="utf-8").splitlines()
            self.assertEqual(lines2, [f"lean-direct:{lean_path}"])

            # Run 3: OMA_NO_FAST_CHECK=1 falls back to canonical `lake build` and `lake env lean`.
            trace.unlink()
            res3 = subprocess.run(
                ["bash", "tools/check.sh", sub, str(verdict)],
                cwd=repo,
                env=dict(env, OMA_NO_FAST_CHECK="1"),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res3.returncode, 0, res3.stderr)
            lines3 = trace.read_text(encoding="utf-8").splitlines()
            self.assertEqual(lines3, [f"lake-build:OMAReductions.{r_mod}", "lake-env-lean"])

            # Run 4: Missing external .olean triggers safe fallback to `lake build`.
            mathlib_ol.unlink()
            trace.unlink()
            res4 = subprocess.run(["bash", "tools/check.sh", sub, str(verdict)], cwd=repo, env=env, capture_output=True, text=True)
            self.assertEqual(res4.returncode, 0, res4.stderr)
            lines4 = trace.read_text(encoding="utf-8").splitlines()
            self.assertIn(f"lake-build:OMAReductions.{r_mod}", lines4)
            self.assertIn("lake-env-lean", lines4)

            # Run 5: CI mode (OMA_CHECK_GIT_SOURCE=1) uses canonical `lake build` + `lake env lean`.
            mathlib_ol.write_text("mathlib olean\n", encoding="utf-8")
            subprocess.run(["git", "-C", repo, "init", "-qb", "main"], check=True)
            subprocess.run(["git", "-C", repo, "add", "."], check=True)
            subprocess.run(
                ["git", "-C", repo, "-c", "user.name=T", "-c", "user.email=t@t", "commit", "--no-gpg-sign", "-qm", "init"],
                check=True,
            )
            trace.unlink()
            res5 = subprocess.run(
                ["bash", "tools/check.sh", sub, str(verdict)],
                cwd=repo,
                env=dict(env, OMA_CHECK_GIT_SOURCE="1"),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res5.returncode, 0, res5.stderr)
            lines5 = trace.read_text(encoding="utf-8").splitlines()
            self.assertEqual(lines5, [f"lake-build:OMAReductions.{r_mod}", "lake-env-lean"])

    def test_oma_setup_prebuilds_and_configures_lakefile_idempotently(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            repo = tmp / "repo"
            fc = tmp / "fc"
            bin_dir = tmp / "bin"
            (repo / "tools").mkdir(parents=True)
            (repo / "data").mkdir(parents=True)
            bin_dir.mkdir()

            shutil.copy2(ROOT / "tools" / "oma.sh", repo / "tools" / "oma.sh")
            subprocess.run(["git", "init", "-q", "--template=", fc], check=True)
            (fc / "lakefile.toml").write_text('[package]\nname = "fc"\n', encoding="utf-8")
            subprocess.run(["git", "-C", fc, "add", "lakefile.toml"], check=True)
            subprocess.run(
                ["git", "-C", fc, "-c", "user.name=T", "-c", "user.email=t@t",
                 "commit", "--no-gpg-sign", "-qm", "fc pin"],
                check=True,
            )
            pin = subprocess.check_output(["git", "-C", fc, "rev-parse", "HEAD"], text=True).strip()
            (repo / "data" / "catalog.json").write_text(
                json.dumps({"meta": {"upstreamCommit": pin}}),
                encoding="utf-8",
            )

            lake_calls = tmp / "lake_calls.log"
            (bin_dir / "gh").write_text("#!/usr/bin/env bash\necho tester\n", encoding="utf-8")
            (bin_dir / "lake").write_text(
                f'#!/usr/bin/env bash\necho "$*" >> "{lake_calls}"\nexit 0\n',
                encoding="utf-8",
            )
            (bin_dir / "gh").chmod(0o755)
            (bin_dir / "lake").chmod(0o755)

            env = dict(os.environ, PATH=f"{bin_dir}:{os.environ['PATH']}", OMA_FC=str(fc))
            res1 = subprocess.run(["bash", "tools/oma.sh", "setup"], cwd=repo, env=env, capture_output=True, text=True)
            self.assertEqual(res1.returncode, 0, res1.stderr)
            calls = lake_calls.read_text(encoding="utf-8").splitlines()
            self.assertEqual(calls, ["exe cache get", "build FormalConjecturesUtil FormalConjecturesForMathlib"])
            lakefile = (fc / "lakefile.toml").read_text(encoding="utf-8")
            self.assertIn('name = "OMAReductions"', lakefile)
            self.assertIn('name = "OMAStatements"', lakefile)
            self.assertTrue((fc / "OMAReductions").is_dir())
            self.assertTrue((fc / "OMAStatements").is_dir())

            # Running setup a second time is idempotent on lakefile.toml.
            res2 = subprocess.run(["bash", "tools/oma.sh", "setup"], cwd=repo, env=env, capture_output=True, text=True)
            self.assertEqual(res2.returncode, 0, res2.stderr)
            self.assertEqual((fc / "lakefile.toml").read_text(encoding="utf-8"), lakefile)

    def test_oma_sh_daemon_min_imports_and_submit_uses_canonical_check(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            repo = tmp / "repo"
            fc = tmp / "fc"
            state = tmp / "state"
            bin_dir = tmp / "bin"
            for d in ("tools", "data", "proofs", "statements"):
                (repo / d).mkdir(parents=True)
            bin_dir.mkdir()

            for rel in ("tools/oma.sh", "tools/oma_daemon.py", "tools/oma_lean.py",
                        "tools/min_imports.py", "tools/lint.py", "tools/oma_audit.lean",
                        "data/extra.json", "data/placeholders.json"):
                shutil.copy2(ROOT / rel, repo / rel)

            subprocess.run(["git", "init", "-q", "--template=", fc], check=True)
            subprocess.run(
                ["git", "-C", fc, "-c", "user.name=T", "-c", "user.email=t@t",
                 "commit", "--allow-empty", "--no-gpg-sign", "-qm", "pin"],
                check=True,
            )
            pin = subprocess.check_output(["git", "-C", fc, "rev-parse", "HEAD"], text=True).strip()
            (fc / "lakefile.toml").write_text('[package]\nname = "fc"\n', encoding="utf-8")

            catalog = json.loads((ROOT / "data" / "catalog.json").read_text(encoding="utf-8"))
            catalog["meta"]["upstreamCommit"] = pin
            (repo / "data" / "catalog.json").write_text(json.dumps(catalog), encoding="utf-8")

            # Use a real git repo for `oma.sh submit` preflight up to $CHECK.
            subprocess.run(["git", "-C", repo, "init", "-qb", "main"], check=True)
            subprocess.run(["git", "-C", repo, "add", "."], check=True)
            subprocess.run(
                ["git", "-C", repo, "-c", "user.name=T", "-c", "user.email=t@t",
                 "commit", "--no-gpg-sign", "-qm", "init"],
                check=True,
            )

            prob = next(p for p in catalog["problems"] if p["id"] == "Erdos3.erdos_3.variants.gowers")
            sub = f"proofs/{prob['id']}.lean"
            (repo / sub).write_text(
                f"import {prob['module']}\nimport Mathlib\n\ntheorem OMA.solution : type_of% @{prob['decl']} := by trivial\n",
                encoding="utf-8",
            )

            # Test `oma.sh min-imports <id> --check --strict` detects `import Mathlib`.
            mi = subprocess.run(
                ["bash", "tools/oma.sh", "min-imports", prob["id"], "--check", "--strict", "--json"],
                cwd=repo, env=dict(os.environ, OMA_FC=str(fc)), capture_output=True, text=True,
            )
            self.assertEqual(mi.returncode, 1, mi.stderr + mi.stdout)
            self.assertTrue(json.loads(mi.stdout)["uses_full_mathlib"])

            # Test `oma.sh daemon` + `oma.sh check --daemon` using mock LSP server from test_oma_daemon.
            tests_dir = str(Path(__file__).resolve().parent)
            if tests_dir not in sys.path:
                sys.path.insert(0, tests_dir)
            from test_oma_daemon import MOCK_LSP_SERVER
            (tmp / "mock_lsp.py").write_text(MOCK_LSP_SERVER, encoding="utf-8")
            (bin_dir / "mock-lean").write_text(
                f'#!/usr/bin/env bash\nexec "{sys.executable}" -I "{tmp / "mock_lsp.py"}" "$1"\n',
                encoding="utf-8",
            )
            (bin_dir / "mock-lean").chmod(0o755)
            check_log = tmp / "canonical_check.log"
            (bin_dir / "stubcheck").write_text(
                f'#!/usr/bin/env bash\necho "$1" >> "{check_log}"\n'
                f'echo \'{{"verdict":"rejected","reason":"stub stop","log":""}}\' > "$2"\nexit 1\n',
                encoding="utf-8",
            )
            (bin_dir / "stubcheck").chmod(0o755)
            (bin_dir / "gh").write_text("#!/usr/bin/env bash\necho tester\n", encoding="utf-8")
            (bin_dir / "gh").chmod(0o755)

            env = dict(
                os.environ,
                PATH=f"{bin_dir}:{os.environ['PATH']}",
                OMA_FC=str(fc),
                OMA_STATE=str(state),
                OMA_CHECK=str(bin_dir / "stubcheck"),
                OMA_DAEMON_LEAN_BIN=str(bin_dir / "mock-lean"),
            )
            try:
                st = subprocess.run(["bash", "tools/oma.sh", "daemon", "start"], cwd=repo, env=env, capture_output=True, text=True, timeout=15)
                self.assertEqual(st.returncode, 0, st.stderr + st.stdout)
                # `oma.sh check --daemon` talks to daemon (does NOT call stubcheck).
                # Note: pass --no-stage implicitly? No, `oma_daemon.py` runs `lean --run oma_stage.lean` only for OMA* modules;
                # for FormalConjectures.* it checks external .olean and falls back to `lake build` if missing.
                # Create fake FormalConjectures .olean so daemon runs without calling `lake build`.
                rel_fc = prob["module"].replace(".", "/") + ".olean"
                ol = fc / ".lake" / "build" / "lib" / "lean" / rel_fc
                ol.parent.mkdir(parents=True, exist_ok=True)
                ol.write_text("fake fc olean\n", encoding="utf-8")
                (bin_dir / "lake").write_text(
                    f'#!/usr/bin/env bash\necho "{fc / ".lake" / "build" / "lib" / "lean"}"\n',
                    encoding="utf-8",
                )
                (bin_dir / "lake").chmod(0o755)

                chk_d = subprocess.run(["bash", "tools/oma.sh", "check", "--daemon", prob["id"]], cwd=repo, env=env, capture_output=True, text=True, timeout=15)
                self.assertEqual(chk_d.returncode, 0, chk_d.stderr + chk_d.stdout)
                self.assertIn("ACCEPTED:", chk_d.stdout)
                self.assertFalse(check_log.exists())

                # `oma.sh submit` still calls canonical `$CHECK` (stubcheck), NOT daemon!
                sub_res = subprocess.run(["bash", "tools/oma.sh", "submit", prob["id"]], cwd=repo, env=env, capture_output=True, text=True, timeout=15)
                self.assertNotEqual(sub_res.returncode, 0)
                self.assertTrue(check_log.is_file())
                self.assertIn(sub, check_log.read_text(encoding="utf-8"))
            finally:
                subprocess.run(["bash", "tools/oma.sh", "daemon", "stop"], cwd=repo, env=env, capture_output=True, text=True, timeout=10)


if __name__ == "__main__":
    unittest.main()
