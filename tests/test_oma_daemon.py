#!/usr/bin/env python3
"""Unit and smoke tests for tools/oma_lean.py and tools/oma_daemon.py."""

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
sys.path.insert(0, str(ROOT / "tools"))

import oma_lean  # noqa: E402


# Minimal JSON-RPC LSP mock server speaking `Content-Length` framing for fast daemon lifecycle tests.
MOCK_LSP_SERVER = r"""
import json, re, sys

docs = {}
def send(obj):
    b = json.dumps(obj, separators=(",", ":")).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(b)}\r\n\r\n".encode("ascii") + b)
    sys.stdout.buffer.flush()

def recv():
    hdr = {}
    while True:
        line = sys.stdin.buffer.readline().decode("ascii")
        if not line:
            return None
        if line in ("\r\n", "\n"):
            break
        if ":" in line:
            k, v = line.split(":", 1)
            hdr[k.strip().lower()] = v.strip()
    n = int(hdr["content-length"])
    return json.loads(sys.stdin.buffer.read(n).decode("utf-8"))

log_path = sys.argv[2] if len(sys.argv) > 2 else None
while True:
    msg = recv()
    if msg is None:
        break
    method = msg.get("method")
    if log_path and method:
        with open(log_path, "a", encoding="utf-8") as f:
            f.write(method + "\n")
    if method == "initialize":
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {"capabilities": {}}})
    elif method == "shutdown":
        send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
    elif method == "exit":
        break
    elif method == "textDocument/didOpen":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], td["text"])
    elif method == "textDocument/didChange":
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], msg["params"]["contentChanges"][0]["text"])
    elif method == "textDocument/didClose":
        docs.pop(msg["params"]["textDocument"]["uri"], None)
    elif method == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver = msg["params"]["version"]
        _, text = docs.get(uri, (ver, ""))
        lines = text.splitlines()
        nonce_line = len(lines) - 2
        audit_line = len(lines) - 1
        nonces = re.findall(r"OMA_AUDIT_[0-9a-f]+", text)
        nonce = nonces[-1] if nonces else ""
        diags = []
        if "TRIGGER_ERROR" in text:
            err_line = next(i for i, l in enumerate(lines) if "TRIGGER_ERROR" in l)
            diags.append({"severity": 1, "message": "mock error", "range": {"start": {"line": err_line, "character": 0}, "end": {"line": err_line, "character": 1}}})
        elif "TRIGGER_CRASH" in text:
            sys.exit(1)
        elif "FORBIDDEN_AXIOM" in text:
            diags.append({"severity": 3, "message": nonce, "range": {"start": {"line": nonce_line, "character": 0}, "end": {"line": nonce_line, "character": 6}}})
            diags.append({"severity": 3, "message": "'OMA.solution' depends on axioms: [sorryAx]", "range": {"start": {"line": audit_line, "character": 0}, "end": {"line": audit_line, "character": 6}}})
        else:
            diags.append({"severity": 3, "message": nonce, "range": {"start": {"line": nonce_line, "character": 0}, "end": {"line": nonce_line, "character": 6}}})
            diags.append({"severity": 3, "message": "'OMA.solution' does not depend on any axioms", "range": {"start": {"line": audit_line, "character": 0}, "end": {"line": audit_line, "character": 6}}})
        send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": diags}})
        send({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"""


class OmaLeanUnitTest(unittest.TestCase):
    def test_wrapper_and_audit_parity(self):
        audit_path = ROOT / "tools" / "oma_audit.lean"
        lint_proof = {
            "type": "proof",
            "theorem": "OMA.solution",
            "target": "type_of% @Erdos3.erdos_3",
            "imports": "FormalConjectures.ErdosProblems.3",
        }
        src = "import FormalConjectures.ErdosProblems.3\n\ntheorem OMA.solution : type_of% @Erdos3.erdos_3 := by trivial\n"
        wrapped = oma_lean.build_submission_wrapper(src, lint_proof, audit_path, nonce="OMA_AUDIT_deadbeef")
        self.assertEqual(wrapped.guard, "example : type_of% @_root_.Erdos3.erdos_3 := _root_.OMA.solution")
        self.assertEqual(wrapped.inserted_added, 0)

        # Accepted case
        msgs = [
            {"caption": "", "data": "OMA_AUDIT_deadbeef", "fileName": "sub.lean", "pos": {"line": wrapped.audit_line - 1, "column": 0}, "severity": "information"},
            {"caption": "", "data": "'OMA.solution' depends on axioms: [propext, Classical.choice]", "fileName": "sub.lean", "pos": {"line": wrapped.audit_line, "column": 0}, "severity": "information"},
        ]
        rc, verdict, reason, _ = oma_lean.evaluate_messages(msgs, wrapped, "sub.lean", Path("/tmp"))
        self.assertEqual((rc, verdict), (0, "accepted"), reason)

        # Forged marker on wrong line is rejected
        forged = [
            {"caption": "", "data": "OMA_AUDIT_deadbeef", "fileName": "sub.lean", "pos": {"line": 1, "column": 0}, "severity": "information"},
            {"caption": "", "data": "'OMA.solution' does not depend on any axioms", "fileName": "sub.lean", "pos": {"line": wrapped.audit_line, "column": 0}, "severity": "information"},
        ]
        rc_f, verdict_f, reason_f, _ = oma_lean.evaluate_messages(forged, wrapped, "sub.lean", Path("/tmp"))
        self.assertEqual((rc_f, verdict_f, reason_f), (1, "rejected", "no axiom report for OMA.solution"))

        # Forbidden axiom rejected
        bad_msgs = [
            {"caption": "", "data": "OMA_AUDIT_deadbeef", "fileName": "sub.lean", "pos": {"line": wrapped.audit_line - 1, "column": 0}, "severity": "information"},
            {"caption": "", "data": "'OMA.solution' depends on axioms: [sorryAx, propext]", "fileName": "sub.lean", "pos": {"line": wrapped.audit_line, "column": 0}, "severity": "information"},
        ]
        rc_b, verdict_b, reason_b, _ = oma_lean.evaluate_messages(bad_msgs, wrapped, "sub.lean", Path("/tmp"))
        self.assertEqual((rc_b, verdict_b, reason_b), (1, "rejected", "uses forbidden axioms: sorryAx"))

    def test_reduction_and_value_line_remapping(self):
        audit_path = ROOT / "tools" / "oma_audit.lean"
        lint_val = {
            "type": "proof",
            "theorem": "OMA.solution",
            "target": "type_of% @BusyBeaver.BB_6",
            "skipAxiomsOf": ["BusyBeaver.BB_6.answer"],
        }
        src = "import FormalConjectures.Other.BB\n\ndef OMA.answer : Nat := 0\n\ntheorem OMA.solution : BusyBeaver.BB_6.answer = OMA.answer → type_of% @BusyBeaver.BB_6 := by trivial\n"
        wrapped = oma_lean.build_submission_wrapper(
            src, lint_val, audit_path, nonce="OMA_AUDIT_cafe", inject_auto_implicit_false=True
        )
        # Line 3 in original source ("def OMA.answer") shifted by wrapped.inserted_added in wrapped.text.
        raw_line = 3 + wrapped.inserted_added
        self.assertEqual(wrapped.text.splitlines()[raw_line - 1], "def OMA.answer : Nat := 0")
        msgs = [
            {"caption": "", "data": "boom", "fileName": "sub.lean", "pos": {"line": raw_line, "column": 4}, "severity": "error"}
        ]
        rc, verdict, reason, log = oma_lean.evaluate_messages(msgs, wrapped, "sub.lean", Path("/tmp"), returncode=1)
        self.assertEqual((rc, verdict, reason), (1, "rejected", "does not compile"))
        self.assertIn("sub.lean:3:4: error: boom", log)


class OmaDaemonMockTest(unittest.TestCase):
    def _setup_repo(self, tmp: Path):
        repo = tmp / "repo"
        fc = tmp / "fc"
        state = tmp / "state"
        bin_dir = tmp / "bin"
        for d in ("tools", "data", "proofs", "statements"):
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

        for rel in ("tools/oma_daemon.py", "tools/oma_lean.py", "tools/lint.py",
                    "tools/oma_audit.lean", "data/extra.json", "data/placeholders.json"):
            shutil.copy2(ROOT / rel, repo / rel)
        catalog = json.loads((ROOT / "data" / "catalog.json").read_text(encoding="utf-8"))
        catalog["meta"]["upstreamCommit"] = pin
        (repo / "data" / "catalog.json").write_text(json.dumps(catalog), encoding="utf-8")

        lsp_log = tmp / "lsp_methods.log"
        (tmp / "mock_lsp.py").write_text(MOCK_LSP_SERVER, encoding="utf-8")
        (bin_dir / "mock-lean").write_text(
            f'#!/usr/bin/env bash\nexec "{sys.executable}" -I "{tmp / "mock_lsp.py"}" "$1" "{lsp_log}"\n',
            encoding="utf-8",
        )
        (bin_dir / "mock-lean").chmod(0o755)
        return repo, fc, state, bin_dir, lsp_log, catalog

    def test_daemon_lifecycle_incremental_didchange_and_crash_recovery(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            repo, fc, state, bin_dir, lsp_log, catalog = self._setup_repo(tmp)
            prob = next(p for p in catalog["problems"] if p["id"] == "Erdos3.erdos_3.variants.gowers")
            sub = f"proofs/{prob['id']}.lean"
            (repo / sub).write_text(
                f"import {prob['module']}\n\ntheorem OMA.solution : type_of% @{prob['decl']} := by trivial\n",
                encoding="utf-8",
            )
            env = dict(
                os.environ,
                OMA_FC=str(fc),
                OMA_STATE=str(state),
                OMA_DAEMON_LEAN_BIN=str(bin_dir / "mock-lean"),
            )

            # OMA_NO_LOCAL_CHECKS=1 refuses to run.
            refused = subprocess.run(
                [sys.executable, "-I", "tools/oma_daemon.py", "start"],
                cwd=repo, env=dict(env, OMA_NO_LOCAL_CHECKS="1"), capture_output=True, text=True,
            )
            self.assertEqual(refused.returncode, 9)

            try:
                st = subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "start"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=15,
                )
                self.assertEqual(st.returncode, 0, st.stderr + st.stdout)

                verdict_file = tmp / "v.json"
                # Check 1 -> didOpen
                c1 = subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "check", sub, str(verdict_file), "--no-stage"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=15,
                )
                self.assertEqual(c1.returncode, 0, c1.stderr + verdict_file.read_text(encoding="utf-8"))
                self.assertEqual(json.loads(verdict_file.read_text(encoding="utf-8"))["verdict"], "accepted")

                # Check 2 (edit body, same imports) -> didChange (NOT didOpen!)
                (repo / sub).write_text(
                    f"import {prob['module']}\n\n-- edit\ntheorem OMA.solution : type_of% @{prob['decl']} := by trivial\n",
                    encoding="utf-8",
                )
                c2 = subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "check", sub, str(verdict_file), "--no-stage"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=15,
                )
                self.assertEqual(c2.returncode, 0, c2.stderr)
                methods = lsp_log.read_text(encoding="utf-8").splitlines()
                self.assertEqual(methods.count("textDocument/didOpen"), 1, methods)
                self.assertEqual(methods.count("textDocument/didChange"), 1, methods)

                # Check 3: forbidden axiom rejected
                (repo / sub).write_text(
                    f"import {prob['module']}\n\n-- FORBIDDEN_AXIOM\ntheorem OMA.solution : type_of% @{prob['decl']} := by trivial\n",
                    encoding="utf-8",
                )
                c3 = subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "check", sub, str(verdict_file), "--no-stage"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=15,
                )
                self.assertEqual(c3.returncode, 1)
                self.assertIn("uses forbidden axioms: sorryAx", json.loads(verdict_file.read_text(encoding="utf-8"))["reason"])

                # Check 4: compiler error rejected
                (repo / sub).write_text(
                    f"import {prob['module']}\n\n-- TRIGGER_ERROR\ntheorem OMA.solution : type_of% @{prob['decl']} := by trivial\n",
                    encoding="utf-8",
                )
                c4 = subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "check", sub, str(verdict_file), "--no-stage"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=15,
                )
                self.assertEqual(c4.returncode, 1)
                self.assertIn(":3:0: error: mock error", json.loads(verdict_file.read_text(encoding="utf-8"))["log"])

                # Check 5: LSP crash recovers cleanly on subsequent check
                (repo / sub).write_text(
                    f"import {prob['module']}\n\n-- TRIGGER_CRASH\ntheorem OMA.solution : type_of% @{prob['decl']} := by trivial\n",
                    encoding="utf-8",
                )
                c5 = subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "check", sub, str(verdict_file), "--no-stage"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=15,
                )
                self.assertEqual(c5.returncode, 1)

                (repo / sub).write_text(
                    f"import {prob['module']}\n\ntheorem OMA.solution : type_of% @{prob['decl']} := by trivial\n",
                    encoding="utf-8",
                )
                c6 = subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "check", sub, str(verdict_file), "--no-stage"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=15,
                )
                self.assertEqual(c6.returncode, 0, c6.stderr + verdict_file.read_text(encoding="utf-8"))

                status = subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "status", "--json"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=10,
                )
                self.assertEqual(status.returncode, 0)
                st_json = json.loads(status.stdout)
                self.assertTrue(st_json["running"])
                self.assertGreaterEqual(st_json["checks_served"], 6)
            finally:
                subprocess.run(
                    [sys.executable, "-I", "tools/oma_daemon.py", "stop"],
                    cwd=repo, env=env, capture_output=True, text=True, timeout=10,
                )


def _find_lean() -> str | None:
    found = shutil.which("lean")
    if found:
        return found
    elan_lean = Path.home() / ".elan" / "bin" / "lean"
    return str(elan_lean) if elan_lean.is_file() else None


class OmaDaemonRealLeanTest(unittest.TestCase):
    @unittest.skipUnless(_find_lean() is not None, "requires lean toolchain")
    def test_real_lean_server_auto_implicit_and_axiom_audit(self):
        lean_bin = _find_lean()
        assert lean_bin is not None
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            scratch = tmp / "scratch"
            client = oma_lean and __import__("oma_daemon").LeanLspClient(lean_bin, scratch, "")
            client.start()
            try:
                audit_path = ROOT / "tools" / "oma_audit.lean"
                uri = (scratch / "RealSub.lean").as_uri()

                # 1. Valid statement (Init only): accepted with -DautoImplicit=false injected.
                lint_stmt = {"type": "statement", "theorem": "OMA.S_test.main", "target": "", "imports": "Mathlib"}
                stmt_ok = "namespace OMA.S_test\ntheorem main : ∀ n : Nat, n = n := by sorry\nend OMA.S_test\n"
                w1 = oma_lean.build_submission_wrapper(stmt_ok, lint_stmt, audit_path, inject_auto_implicit_false=True)
                diags1 = client.elaborate_document(uri, w1.text, ["Init"], timeout=30)
                msgs1 = oma_lean.lsp_diagnostics_to_messages(diags1, "RealSub.lean")
                rc1, v1, r1, _ = oma_lean.evaluate_messages(msgs1, w1, "RealSub.lean", tmp)
                self.assertEqual((rc1, v1), (0, "accepted"), r1)

                # 2. Statement relying on autoImplicit (unbound `n`) is REJECTED.
                stmt_bad = "namespace OMA.S_test\ntheorem main : n = n := by sorry\nend OMA.S_test\n"
                w2 = oma_lean.build_submission_wrapper(stmt_bad, lint_stmt, audit_path, inject_auto_implicit_false=True)
                diags2 = client.elaborate_document(uri, w2.text, ["Init"], timeout=30)
                msgs2 = oma_lean.lsp_diagnostics_to_messages(diags2, "RealSub.lean")
                rc2, v2, r2, log2 = oma_lean.evaluate_messages(msgs2, w2, "RealSub.lean", tmp)
                self.assertEqual((rc2, v2), (1, "rejected"), r2 + "\n" + log2)
                self.assertIn("autoImplicit", log2)

                # 3. Proof-shaped check verifies #print axioms + statement guard.
                proof_ok = "theorem OMA.solution : ∀ n : Nat, n ≤ n := fun n => Nat.le_refl n\n"
                lint_self = {"type": "proof", "theorem": "OMA.solution", "target": "type_of% @OMA.solution", "imports": "Init"}
                w3 = oma_lean.build_submission_wrapper(proof_ok, lint_self, audit_path, inject_auto_implicit_false=True)
                diags3 = client.elaborate_document(uri, w3.text, ["Init"], timeout=30)
                msgs3 = oma_lean.lsp_diagnostics_to_messages(diags3, "RealSub.lean")
                rc3, v3, r3, log3 = oma_lean.evaluate_messages(msgs3, w3, "RealSub.lean", tmp)
                self.assertEqual((rc3, v3), (0, "accepted"), r3 + "\n" + log3)
            finally:
                client.stop()


if __name__ == "__main__":
    unittest.main()
