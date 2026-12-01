#!/usr/bin/env python3
"""Exercise tools/check.sh with real lint and deterministic compiler output."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
ACCEPTED = "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
STATEMENT_ACCEPTED = "the statement compiles; it now needs a human review of the translation"
NO_AXIOMS = "'OMA.solution' does not depend on any axioms\n"
ALLOWED_AXIOMS = "'OMA.solution' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
LONG_WARNINGS = "Fixture.lean:1:1: warning: λ from fake Lean\n" * 5120

FAKE_LAKE = """#!/usr/bin/env bash
if [[ $1 == build ]]; then exit 0; fi
src="${@: -1}"
[[ $1 == env && $2 == lean && -s $src ]] || exit 97
printf '%s\n' "${*:3:$#-3}" > "$OMA_TEST_COMPILED.flags"
printf '%s' "$LEAN_PATH" > "$OMA_TEST_COMPILED.leanpath"
if [[ -n "$OMA_TEST_AUDIT_LINE" ]]; then
  grep -Fxq "$OMA_TEST_AUDIT_LINE" "$src" || exit 98
fi
: > "$OMA_TEST_COMPILED"
# Lean prints the checker's secret marker (`#print "OMA_AUDIT_..."`) before the axiom report; the audit reads only
# what follows it.
sed -n 's/^#print "\\(OMA_AUDIT_[0-9a-f]*\\)"$/\\1/p' "$src"
cat "$OMA_TEST_LOG"
exit "$OMA_TEST_COMPILER_EXIT"
"""

PYTHON_LAUNCHER = """#!/usr/bin/env bash
if [[ $1 == -I ]] && { [[ $2 == - ]] || [[ $2 == -c && $3 == *"does not depend on any axioms"* ]]; }; then
  case "$OMA_TEST_AUDIT_RESULT" in
    failed) printf '%s\\n' OK; exit 7 ;;
    empty) exit 0 ;;
    unrecognized) printf '%s\\n' 'unexpected audit result'; exit 0 ;;
  esac
fi
exec "$OMA_TEST_PYTHON" "$@"
"""

GREP_LAUNCHER = """#!/usr/bin/env bash
if [[ "$OMA_TEST_SCAN_FAILS" == 1 && "$*" == *": error"* ]]; then
  cat > /dev/null
  exit 2
fi
exec "$OMA_TEST_GREP" "$@"
"""


class CheckTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory()
        cls.addClassCleanup(scratch.cleanup)
        temp = Path(scratch.name)
        cls.root, cls.fc, cls.bin = (temp / name for name in ("repo", "fc", "bin"))
        for directory in ("data", "tools", "proofs", "statements"):
            (cls.root / directory).mkdir(parents=True)
        cls.bin.mkdir()
        subprocess.run(["git", "init", "-q", "--template=", cls.fc], check=True)
        git_fc = ["git", "-C", cls.fc]
        subprocess.run(
            git_fc + [
                "-c", "user.name=Checker Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "--allow-empty", "--no-gpg-sign", "-qm", "checker fixture",
            ],
            check=True,
        )
        pin = subprocess.check_output(git_fc + ["rev-parse", "HEAD"], text=True).strip()
        (cls.fc / "lakefile.toml").touch()

        for path in ("tools/check.sh", "tools/lint.py", "tools/oma_audit.lean",
                     "data/extra.json", "data/placeholders.json"):
            shutil.copy2(ROOT / path, cls.root / path)
        catalog = json.loads((ROOT / "data/catalog.json").read_text(encoding="utf-8"))
        catalog["meta"]["upstreamCommit"] = pin
        (cls.root / "data/catalog.json").write_text(json.dumps(catalog), encoding="utf-8")
        problems = {p["id"]: p for p in catalog["problems"]}
        proof = problems["Erdos3.erdos_3.variants.gowers"]
        cls.proof = f"proofs/{proof['id']}.lean"
        (cls.root / cls.proof).write_text(
            f"import {proof['module']}\n\n"
            f"theorem OMA.solution : type_of% @{proof['decl']} := by\n  exact?\n",
            encoding="utf-8",
        )
        value = problems["BusyBeaver.BB_6"]
        cls.value = f"proofs/{value['id']}.lean"
        cls.placeholder = "BusyBeaver.BB_6.answer"
        (cls.root / cls.value).write_text(
            f"import {value['module']}\n\ndef OMA.answer : ℕ := 0\n\n"
            f"theorem OMA.solution : {cls.placeholder} = OMA.answer → type_of% @{value['decl']} := by\n  exact?\n",
            encoding="utf-8",
        )
        statement = json.loads((cls.root / "data/extra.json").read_text(encoding="utf-8"))["problems"][0]["id"]
        namespace = "OMA.S_" + "".join(c if c.isalnum() else "_" for c in statement)
        cls.statement = f"statements/{statement}.lean"
        (cls.root / cls.statement).write_text(
            f"import Mathlib\n\nnamespace {namespace}\n\n"
            f"theorem main : ∀ n : ℕ, n + 0 = n := by\n  sorry\n\nend {namespace}\n",
            encoding="utf-8",
        )
        for command, body in (("lake", FAKE_LAKE), ("python3", PYTHON_LAUNCHER), ("grep", GREP_LAUNCHER)):
            (cls.bin / command).write_text(body, encoding="utf-8")
            (cls.bin / command).chmod(0o755)

    def check(
        self, log, status, verdict, reason, *,
        submission=None, audit_line="", compiler_exit=0, audit_result="", scan_fails=False, stdout=False,
        fc=None, template=None, shared_sources=False,
    ):
        submission = submission or self.proof
        with tempfile.TemporaryDirectory(dir=self.root) as tmp:
            work = Path(tmp)
            log_file = work / "compiler.log"
            log_file.write_text(log, encoding="utf-8")
            compiled = work / "compiled"
            verdict_file = work / "verdict.json"
            env = dict(
                os.environ,
                PATH=str(self.bin) + os.pathsep + os.environ["PATH"],
                LC_ALL="C.UTF-8",
                OMA_FC=str(fc or self.fc),
                OMA_TEST_COMPILED=str(compiled),
                OMA_TEST_LOG=str(log_file),
                OMA_TEST_COMPILER_EXIT=str(compiler_exit),
                OMA_TEST_AUDIT_LINE=audit_line,
                OMA_TEST_AUDIT_RESULT=audit_result,
                OMA_TEST_SCAN_FAILS=str(int(scan_fails)),
                OMA_TEST_PYTHON=sys.executable,
                OMA_TEST_GREP=shutil.which("grep"),
            )
            if template is not None:
                env["OMA_FC_TEMPLATE"] = str(template)
            if shared_sources:
                env["OMA_FC_SHARED_SOURCES"] = "1"
            command = ["bash", "tools/check.sh", submission]
            if not stdout:
                command.append(str(verdict_file.relative_to(self.root)))
            result = subprocess.run(
                command, cwd=self.root, env=env, capture_output=True, text=True, encoding="utf-8", timeout=20,
            )
            output = result.stdout if stdout else verdict_file.read_text(encoding="utf-8")
            data = json.loads(output)
            context = f"{data['verdict']} ({data['reason']!r}), stderr: {result.stderr!r}"
            self.assertTrue(data["ok"], context)
            self.assertTrue(compiled.is_file(), context)
            self.assertEqual(data["file"], submission)
            self.assertEqual(data["errors"], [])
            self.assertEqual(result.returncode, status, context)
            self.assertEqual(data["verdict"], verdict, context)
            self.assertEqual(data["reason"], reason)
            shown = "\n".join(line for line in data["log"].split("\n") if not line.startswith("OMA_AUDIT_"))
            self.assertEqual(shown, log.rstrip("\n")[-6000:])
            if not stdout:
                self.assertEqual(result.stdout, "")
            data["_flags"] = (work / "compiled.flags").read_text(encoding="utf-8").strip()
            data["_lean_path"] = (work / "compiled.leanpath").read_text(encoding="utf-8")
            return data

    def test_lint_failure_skips_batch_project_setup(self):
        with tempfile.TemporaryDirectory() as tmp:
            scratch = Path(tmp)
            output = scratch / "verdict.json"
            submission = self.root / "proofs" / "Unknown.proof.lean"
            submission.write_text("import Mathlib\n", encoding="utf-8")
            self.addCleanup(submission.unlink)
            result = subprocess.run(
                ["bash", "tools/check.sh", str(submission.relative_to(self.root)), str(output)],
                cwd=self.root, env=dict(os.environ, OMA_FC=str(scratch / "private"),
                                        OMA_FC_TEMPLATE=str(scratch / "missing-template")),
                capture_output=True, text=True, timeout=20,
            )
            data = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(data["verdict"], "rejected")
            self.assertTrue(data["reason"].startswith("lint:"), data)
            self.assertFalse((scratch / "private").exists())

    def test_batch_project_copies_trusted_build_and_writes_privately(self):
        for shared in (False, True) if sys.platform == "linux" else (False,):
            with self.subTest(shared=shared), tempfile.TemporaryDirectory() as tmp:
                scratch = Path(tmp)
                template, private = scratch / "template", scratch / "private"
                shutil.copytree(self.fc, template)
                (template / "lakefile.toml").write_text("[package]\n", encoding="utf-8")
                (template / "FormalConjectures").mkdir()
                (template / ".lake" / "build").mkdir(parents=True)
                (template / ".lake" / "build" / "marker").write_bytes(b"pinned build")
                (private / ".lake" / "packages").mkdir(parents=True)
                if shared:
                    # Stand-ins for the bind mounts made by Bubblewrap.
                    for name in (".git", "FormalConjectures"):
                        (private / name).symlink_to(template / name)
                self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, fc=private, template=template, shared_sources=shared)
                self.assertEqual((private / ".lake" / "build" / "marker").read_bytes(), b"pinned build")
                self.assertEqual((private / "FormalConjectures").is_symlink(), shared)
                self.assertIn("OMAStatements", (private / "lakefile.toml").read_text(encoding="utf-8"))
                self.assertEqual((template / "lakefile.toml").read_text(encoding="utf-8"), "[package]\n")

    def test_external_library(self):
        """A proof listed in tools/external_libs.txt may import its library: checked only when the library is
        installed at the listed commit and built for the current Lean and Mathlib pin, with its directory on
        LEAN_PATH; a fault otherwise, never a verdict (and the compiler is not run)."""
        commit, toolchain, mathlib = "1" * 40, "leanprover/lean4:v0", "2" * 40
        library = self.fc / ".lake" / "packages" / ".oma-extlib" / "TestLib"
        (library / "lib").mkdir(parents=True)
        self.addCleanup(shutil.rmtree, self.fc / ".lake")
        (library / "lib" / "TestLib.olean").touch()
        for name, text in (("lean-toolchain", toolchain + "\n"),
                           ("lake-manifest.json", json.dumps({"packages": [{"name": "mathlib", "rev": mathlib}]}))):
            (self.fc / name).write_text(text, encoding="utf-8")
            self.addCleanup((self.fc / name).unlink)
        listing = self.root / "tools" / "external_libs.txt"
        listing.write_text(
            f"library TestLib https://example.invalid/lib {commit} https://example.invalid/lib.tar.zst {'0' * 64} "
            f"{toolchain} {mathlib}\n"
            f"allow {Path(self.proof).stem} TestLib  # fixture\n",
            encoding="utf-8",
        )
        self.addCleanup(listing.unlink)
        proof = self.root / self.proof
        original = proof.read_text(encoding="utf-8")
        self.addCleanup(proof.write_text, original, encoding="utf-8")
        head, body = original.split("\n", 1)
        proof.write_text(f"{head}\nimport TestLib\n{body}", encoding="utf-8")

        def fault(reason):
            with tempfile.TemporaryDirectory(dir=self.root) as tmp:
                verdict = Path(tmp) / "verdict.json"
                compiled = Path(tmp) / "compiled"
                env = dict(
                    os.environ, PATH=str(self.bin) + os.pathsep + os.environ["PATH"], LC_ALL="C.UTF-8",
                    OMA_FC=str(self.fc), OMA_TEST_COMPILED=str(compiled), OMA_TEST_PYTHON=sys.executable,
                    OMA_TEST_GREP=shutil.which("grep"), OMA_TEST_AUDIT_RESULT="", OMA_TEST_SCAN_FAILS="0",
                )
                result = subprocess.run(
                    ["bash", "tools/check.sh", self.proof, str(verdict.relative_to(self.root))],
                    cwd=self.root, env=env, capture_output=True, text=True, encoding="utf-8", timeout=20,
                )
                data = json.loads(verdict.read_text(encoding="utf-8"))
                self.assertEqual((result.returncode, data["verdict"]), (2, "fault"), data)
                self.assertIn(reason, data["reason"])
                self.assertFalse(compiled.exists())

        fault("external library TestLib is not installed")
        (library / "COMMIT").write_text(commit + "\n", encoding="utf-8")
        fault("was built for Lean")  # installed, but no record of the pin it was built for
        (library / "PIN").write_text(f"{toolchain} {mathlib}\n", encoding="utf-8")
        data = self.check(ALLOWED_AXIOMS, 0, "accepted", ACCEPTED)
        self.assertEqual(data["extlib"], "TestLib")
        self.assertEqual(data["_lean_path"].split(os.pathsep)[0], str(library / "lib"))
        # the catalogue moves to another Lean: the old build must not be used, and must not read as "does not compile"
        (self.fc / "lean-toolchain").write_text("leanprover/lean4:v1\n", encoding="utf-8")
        fault("was built for Lean")

    def test_no_external_library_leaves_lean_path_alone(self):
        data = self.check(ALLOWED_AXIOMS, 0, "accepted", ACCEPTED)
        self.assertNotIn("extlib", data)
        self.assertEqual(data["_lean_path"], os.environ.get("LEAN_PATH", ""))

    def test_long_clean_log(self):
        self.check(LONG_WARNINGS + ALLOWED_AXIOMS, 0, "accepted", ACCEPTED)

    def test_value_question_report_before_tail(self):
        data = self.check(
            ALLOWED_AXIOMS + LONG_WARNINGS, 0, "accepted", ACCEPTED, submission=self.value,
            audit_line=f"#oma_axioms OMA.solution skipping {self.placeholder}",
        )
        self.assertEqual(data["skipAxiomsOf"], [self.placeholder])

    def test_forbidden_axiom(self):
        self.check(
            LONG_WARNINGS + "'OMA.solution' depends on axioms: [Classical.choice, sorryAx]\n",
            1, "rejected", "uses forbidden axioms: sorryAx",
        )

    def test_missing_report(self):
        self.check(
            "'OMAxsolution' does not depend on any axioms\n", 1, "rejected", "no axiom report for OMA.solution",
        )

    def test_early_compiler_error(self):
        diagnostic = "Fixture.lean:2:3: error: an error even though Lean exited zero\n"
        for submission, report in ((self.proof, ALLOWED_AXIOMS), (self.statement, "")):
            with self.subTest(submission=submission):
                self.check(
                    diagnostic + LONG_WARNINGS + report, 1, "rejected", "compiler reported errors",
                    submission=submission,
                )

    def test_audit_process_failure(self):
        for output, reason in (
            ("failed", "axiom audit failed"),
            ("empty", "axiom audit returned an unexpected result"),
            ("unrecognized", "axiom audit returned an unexpected result"),
        ):
            with self.subTest(output=output):
                self.check(NO_AXIOMS, 2, "fault", reason, audit_result=output)

    def test_diagnostic_scan_failure(self):
        self.check(NO_AXIOMS, 2, "fault", "compiler diagnostic scan failed", scan_fails=True)

    def test_no_axioms(self):
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)

    @unittest.skipUnless(sys.platform == "linux", "verify stdout redirection on the Linux runner")
    def test_stdout_verdict(self):
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED, stdout=True)

    def test_statement(self):
        data = self.check("warning: declaration uses sorry\n", 0, "accepted", STATEMENT_ACCEPTED, submission=self.statement)
        # built later as a library with formal-conjectures' leanOptions: compiled here with the same (#126030)
        self.assertEqual(data["_flags"], "-DautoImplicit=false -DrelaxedAutoImplicit=false")

    def test_merged_libraries_keep_submission_options(self):
        # merged files were checked with autoImplicit on: their library build must not be stricter (#44017)
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        lakefile = (self.fc / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn('[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\n'
                      'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n', lakefile)
        # a checkout prepared by the previous check.sh (library without options) is upgraded, once
        (self.fc / "lakefile.toml").write_text('[package]\n\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\n',
                                               encoding="utf-8")
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)
        lakefile = (self.fc / "lakefile.toml").read_text(encoding="utf-8")
        self.assertEqual(lakefile.count("leanOptions"), 1, lakefile)
        self.assertIn('globs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n', lakefile)

    def test_proof_keeps_default_options(self):
        self.assertEqual(self.check(NO_AXIOMS, 0, "accepted", ACCEPTED)["_flags"], "")

    def test_compiler_exit(self):
        for code, reason in ((1, "does not compile"), (124, "timeout: over 30 minutes")):
            with self.subTest(code=code):
                self.check("compiler output\n", 1, "rejected", reason, compiler_exit=code)


if __name__ == "__main__":
    unittest.main()
