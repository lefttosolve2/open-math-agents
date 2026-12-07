#!/usr/bin/env python3
"""Persistent warm Lean LSP daemon (`lean --server`) for fast local proof iteration."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import queue
import signal
import socket
import subprocess
import sys
import threading
import time
from typing import Any

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from oma_lean import (  # noqa: E402
    build_submission_wrapper,
    configure_merged_libraries,
    evaluate_messages,
    find_olean,
    is_builtin_module,
    is_merged_module,
    lsp_diagnostics_to_messages,
    module_to_relpath,
    parse_lean_header,
    resolve_lean_binary,
    resolve_lean_path,
)


DEFAULT_IDLE_SECONDS = 1800
DEFAULT_CHECK_TIMEOUT = 1800


def _root_dir() -> Path:
    return TOOLS_DIR.parent


def _state_dir(root: Path) -> Path:
    return Path(os.environ.get("OMA_STATE", root / ".oma"))


def _fc_dir(root: Path, state: Path) -> Path:
    return Path(os.environ.get("OMA_FC", state / "formal-conjectures"))


def _daemon_paths(state: Path) -> tuple[Path, Path, Path, Path]:
    return (
        state / "daemon.sock",
        state / "daemon.pid",
        state / "daemon.log",
        state / "daemon_scratch",
    )


def _read_rss_mb(pid: int) -> int | None:
    status = Path(f"/proc/{pid}/status")
    try:
        for line in status.read_text(encoding="utf-8").splitlines():
            if line.startswith("VmRSS:"):
                kb = int(line.split()[1])
                return (kb + 512) // 1024
    except (OSError, ValueError, IndexError):
        pass
    return None


def _process_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


class LspTransportError(RuntimeError):
    """Raised when the underlying `lean --server` process exits or misbehaves."""


class LeanLspClient:
    """Thread-safe JSON-RPC client speaking LSP to a single `lean --server` process."""

    def __init__(self, lean_bin: str, scratch_dir: Path, lean_path: str) -> None:
        self.lean_bin = lean_bin
        self.scratch_dir = scratch_dir
        self.lean_path = lean_path
        self.scratch_dir.mkdir(parents=True, exist_ok=True)
        self._proc: subprocess.Popen[bytes] | None = None
        self._write_lock = threading.Lock()
        self._state_lock = threading.Lock()
        self._next_id = 1
        self._pending: dict[int, queue.Queue[dict[str, Any]]] = {}
        self._diagnostics: dict[tuple[str, int], list[dict[str, Any]]] = {}
        self._stderr_lines: list[str] = []
        self._reader_thread: threading.Thread | None = None
        self._stderr_thread: threading.Thread | None = None
        self._open_uri: str | None = None
        self._open_version: int = 0
        self._open_header_key: Any = None
        self._closed = False

    def start(self) -> None:
        """Spawn `lean --server` and complete the LSP `initialize`/`initialized` handshake."""
        env = dict(os.environ)
        if self.lean_path:
            env["LEAN_PATH"] = self.lean_path
        self._proc = subprocess.Popen(
            [self.lean_bin, "--server"],
            cwd=str(self.scratch_dir),
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
        self._closed = False
        self._reader_thread = threading.Thread(target=self._read_loop, daemon=True)
        self._stderr_thread = threading.Thread(target=self._stderr_loop, daemon=True)
        self._reader_thread.start()
        self._stderr_thread.start()
        self._request(
            "initialize",
            {
                "processId": os.getpid(),
                "rootUri": self.scratch_dir.resolve().as_uri(),
                "capabilities": {},
            },
            timeout=60,
        )
        self._notify("initialized", {})

    @property
    def pid(self) -> int | None:
        return self._proc.pid if self._proc is not None else None

    def is_alive(self) -> bool:
        return self._proc is not None and self._proc.poll() is None and not self._closed

    def _send_raw(self, payload: dict[str, Any]) -> None:
        proc = self._proc
        if proc is None or proc.stdin is None or proc.poll() is not None:
            raise LspTransportError("lean --server is not running")
        body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
        with self._write_lock:
            try:
                proc.stdin.write(header + body)
                proc.stdin.flush()
            except OSError as exc:
                raise LspTransportError(f"failed writing to lean --server: {exc}") from exc

    def _notify(self, method: str, params: Any) -> None:
        self._send_raw({"jsonrpc": "2.0", "method": method, "params": params})

    def _request(self, method: str, params: Any, *, timeout: float) -> dict[str, Any]:
        with self._state_lock:
            req_id = self._next_id
            self._next_id += 1
            waiter: queue.Queue[dict[str, Any]] = queue.Queue(maxsize=1)
            self._pending[req_id] = waiter
        try:
            self._send_raw({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
            try:
                resp = waiter.get(timeout=timeout)
            except queue.Empty as exc:
                raise TimeoutError(f"LSP request {method} timed out after {timeout}s") from exc
        finally:
            with self._state_lock:
                self._pending.pop(req_id, None)
        if "error" in resp and "result" not in resp:
            raise LspTransportError(f"LSP error on {method}: {resp['error']}")
        return resp

    def _read_frame(self) -> dict[str, Any] | None:
        proc = self._proc
        if proc is None or proc.stdout is None:
            return None
        headers: dict[str, str] = {}
        while True:
            line = proc.stdout.readline()
            if not line:
                return None
            if line in (b"\r\n", b"\n"):
                break
            decoded = line.decode("ascii", errors="replace")
            if ":" in decoded:
                k, v = decoded.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        length_str = headers.get("content-length")
        if not length_str or not length_str.isdigit():
            return None
        length = int(length_str)
        body = proc.stdout.read(length)
        if len(body) < length:
            return None
        return json.loads(body.decode("utf-8", errors="replace"))

    def _read_loop(self) -> None:
        try:
            while True:
                msg = self._read_frame()
                if msg is None:
                    break
                if "method" in msg and "id" in msg:
                    # Reply promptly to server-to-client requests (e.g. workspace/inlayHint/refresh).
                    try:
                        self._send_raw({"jsonrpc": "2.0", "id": msg["id"], "result": None})
                    except LspTransportError:
                        break
                    continue
                if "method" not in msg and "id" in msg:
                    with self._state_lock:
                        waiter = self._pending.get(msg["id"])
                    if waiter is not None:
                        waiter.put(msg)
                    continue
                if msg.get("method") == "textDocument/publishDiagnostics":
                    params = msg.get("params") or {}
                    uri = params.get("uri")
                    version = params.get("version")
                    diags = params.get("diagnostics") or []
                    if isinstance(uri, str) and isinstance(version, int):
                        with self._state_lock:
                            self._diagnostics[(uri, version)] = list(diags)
        finally:
            self._closed = True
            with self._state_lock:
                for waiter in self._pending.values():
                    try:
                        waiter.put_nowait({"error": {"message": "lean --server exited"}})
                    except queue.Full:
                        pass

    def _stderr_loop(self) -> None:
        proc = self._proc
        if proc is None or proc.stderr is None:
            return
        for raw in iter(proc.stderr.readline, b""):
            text = raw.decode("utf-8", errors="replace").rstrip("\r\n")
            with self._state_lock:
                self._stderr_lines.append(text)
                if len(self._stderr_lines) > 200:
                    self._stderr_lines = self._stderr_lines[-200:]

    def drain_stderr(self) -> str:
        with self._state_lock:
            out = "\n".join(self._stderr_lines)
            self._stderr_lines.clear()
            return out

    def elaborate_document(
        self,
        uri: str,
        text: str,
        header_key: Any,
        *,
        timeout: float,
    ) -> list[dict[str, Any]]:
        """Open or incrementally update `<uri>` and return its final LSP diagnostics."""
        if not self.is_alive():
            raise LspTransportError("lean --server is not running")

        self.drain_stderr()
        need_open = self._open_uri != uri or self._open_header_key != header_key
        if self._open_uri is not None and need_open:
            self._notify("textDocument/didClose", {"textDocument": {"uri": self._open_uri}})
            self._open_uri = None
            self._open_header_key = None

        self._open_version += 1
        version = self._open_version
        with self._state_lock:
            self._diagnostics.pop((uri, version), None)

        if need_open:
            self._notify(
                "textDocument/didOpen",
                {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "lean4",
                        "version": version,
                        "text": text,
                    }
                },
            )
            self._open_uri = uri
            self._open_header_key = header_key
        else:
            self._notify(
                "textDocument/didChange",
                {
                    "textDocument": {"uri": uri, "version": version},
                    "contentChanges": [{"text": text}],
                },
            )

        self._request(
            "textDocument/waitForDiagnostics",
            {"uri": uri, "version": version},
            timeout=timeout,
        )
        with self._state_lock:
            diags = list(self._diagnostics.pop((uri, version), []))
        return diags

    def stop(self) -> None:
        """Gracefully shut down `lean --server` and terminate its process group if needed."""
        proc = self._proc
        if proc is None:
            return
        if proc.poll() is None:
            try:
                self._request("shutdown", None, timeout=3)
                self._notify("exit", None)
            except Exception:
                pass
            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except OSError:
                    proc.terminate()
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except OSError:
                        proc.kill()
                    proc.wait(timeout=2)
        for stream in (proc.stdin, proc.stdout, proc.stderr):
            if stream is not None:
                try:
                    stream.close()
                except OSError:
                    pass
        self._proc = None
        self._closed = True


class OmaDaemonServer:
    """Unix socket server managing one warm Lean LSP worker for bounded RAM."""

    def __init__(
        self,
        root: Path,
        state: Path,
        fc: Path,
        *,
        idle_seconds: int = DEFAULT_IDLE_SECONDS,
        lean_bin: str | None = None,
        lean_path: str | None = None,
    ) -> None:
        self.root = root
        self.state = state
        self.fc = fc
        self.idle_seconds = idle_seconds
        self.sock_path, self.pid_path, self.log_path, self.scratch_dir = _daemon_paths(state)
        self.lean_bin = lean_bin or os.environ.get("OMA_DAEMON_LEAN_BIN") or resolve_lean_binary(fc)
        self.lean_path = lean_path if lean_path is not None else resolve_lean_path(fc)
        self.started_at = time.time()
        self.checks_served = 0
        self._lsp: LeanLspClient | None = None
        self._lsp_lock = threading.Lock()
        self._stop_event = threading.Event()
        self._last_activity = time.time()

    def _ensure_lsp(self) -> LeanLspClient:
        if self._lsp is None or not self._lsp.is_alive():
            if self._lsp is not None:
                self._lsp.stop()
            client = LeanLspClient(self.lean_bin, self.scratch_dir, self.lean_path)
            client.start()
            self._lsp = client
        return self._lsp

    def _handle_check(self, req: dict[str, Any]) -> dict[str, Any]:
        lint_data = req["lint"]
        src = str(req["source"])
        sub_name = str(req["sub_name"])
        dep_mtimes = req.get("dep_mtimes") or []
        timeout = float(req.get("timeout") or DEFAULT_CHECK_TIMEOUT)
        audit_lean = self.root / "tools" / "oma_audit.lean"

        wrapped = build_submission_wrapper(
            src,
            lint_data,
            audit_lean,
            inject_auto_implicit_false=True,
        )
        imports = parse_lean_header(src).imports
        header_key = [list(imports), dep_mtimes]
        safe_name = "".join(c if c.isalnum() or c in "._-" else "_" for c in sub_name)
        uri = (self.scratch_dir.resolve() / f"OMASubmission_daemon_{safe_name}.lean").as_uri()

        with self._lsp_lock:
            lsp = self._ensure_lsp()
            try:
                diags = lsp.elaborate_document(uri, wrapped.text, header_key, timeout=timeout)
                stderr_text = lsp.drain_stderr()
                messages = lsp_diagnostics_to_messages(diags, sub_name)
                rc, verdict, reason, log = evaluate_messages(
                    messages,
                    wrapped,
                    sub_name,
                    self.fc,
                    returncode=0,
                    stderr_text=stderr_text,
                )
            except TimeoutError:
                stderr_text = lsp.drain_stderr()
                lsp.stop()
                self._lsp = None
                rc, verdict, reason, log = evaluate_messages(
                    [],
                    wrapped,
                    sub_name,
                    self.fc,
                    returncode=124,
                    stderr_text=stderr_text,
                )
            except LspTransportError as exc:
                proc_rc = lsp._proc.poll() if lsp._proc is not None else None
                stderr_text = lsp.drain_stderr() or str(exc)
                lsp.stop()
                self._lsp = None
                code = 2 if proc_rc is None else (128 - proc_rc if proc_rc < 0 else proc_rc or 2)
                rc, verdict, reason, log = evaluate_messages(
                    [],
                    wrapped,
                    sub_name,
                    self.fc,
                    returncode=code,
                    stderr_text=stderr_text,
                )

        self.checks_served += 1
        out = dict(lint_data)
        out.update(
            verdict=verdict,
            reason=reason,
            log=log[-6000:],
        )
        return {"ok": True, "exit_code": rc, "verdict": out}

    def _dispatch(self, req: dict[str, Any]) -> dict[str, Any]:
        self._last_activity = time.time()
        op = req.get("op")
        if op == "ping":
            return {"ok": True, "pid": os.getpid()}
        if op == "status":
            lsp_pid = self._lsp.pid if self._lsp and self._lsp.is_alive() else None
            return {
                "ok": True,
                "pid": os.getpid(),
                "lsp_pid": lsp_pid,
                "lsp_rss_mb": _read_rss_mb(lsp_pid) if lsp_pid else None,
                "daemon_rss_mb": _read_rss_mb(os.getpid()),
                "open_uri": self._lsp._open_uri if self._lsp else None,
                "checks_served": self.checks_served,
                "uptime_seconds": round(time.time() - self.started_at, 1),
                "fc": str(self.fc),
            }
        if op == "shutdown":
            self._stop_event.set()
            return {"ok": True}
        if op == "check":
            return self._handle_check(req)
        return {"ok": False, "error": f"unknown op: {op}"}

    def serve(self) -> int:
        """Bind Unix socket, warm `lean --server`, and serve requests until stopped/idle."""
        self.state.mkdir(parents=True, exist_ok=True)
        self.scratch_dir.mkdir(parents=True, exist_ok=True)
        if self.sock_path.exists():
            self.sock_path.unlink()

        with self._lsp_lock:
            self._ensure_lsp()

        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            sock.bind(str(self.sock_path))
            os.chmod(self.sock_path, 0o600)
            sock.listen(8)
            sock.settimeout(1.0)
            self.pid_path.write_text(f"{os.getpid()}\n", encoding="utf-8")

            def _on_signal(_signum: int, _frame: Any) -> None:
                self._stop_event.set()

            signal.signal(signal.SIGTERM, _on_signal)
            signal.signal(signal.SIGINT, _on_signal)

            while not self._stop_event.is_set():
                if self.idle_seconds > 0 and (time.time() - self._last_activity) >= self.idle_seconds:
                    break
                try:
                    conn, _ = sock.accept()
                except socket.timeout:
                    continue
                with conn:
                    raw = b""
                    while not raw.endswith(b"\n"):
                        chunk = conn.recv(65536)
                        if not chunk:
                            break
                        raw += chunk
                    if not raw.strip():
                        continue
                    try:
                        req = json.loads(raw.decode("utf-8"))
                        resp = self._dispatch(req)
                    except Exception as exc:
                        resp = {"ok": False, "error": str(exc)}
                    conn.sendall((json.dumps(resp, ensure_ascii=False) + "\n").encode("utf-8"))
        finally:
            sock.close()
            if self._lsp is not None:
                self._lsp.stop()
            for p in (self.sock_path, self.pid_path):
                try:
                    if p.exists():
                        p.unlink()
                except OSError:
                    pass
        return 0


def _rpc_call(sock_path: Path, payload: dict[str, Any], *, timeout: float = 10.0) -> dict[str, Any]:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
        sock.settimeout(timeout)
        sock.connect(str(sock_path))
        sock.sendall((json.dumps(payload, ensure_ascii=False) + "\n").encode("utf-8"))
        chunks: list[bytes] = []
        while True:
            data = sock.recv(65536)
            if not data:
                break
            chunks.append(data)
            if b"\n" in data:
                break
        raw = b"".join(chunks).decode("utf-8").strip()
        return json.loads(raw)


def _check_no_local_checks() -> None:
    if os.environ.get("OMA_NO_LOCAL_CHECKS", "0") != "0":
        print(
            "OMA_NO_LOCAL_CHECKS=1: tools/oma_daemon.py refuses to start: no Lean check on this runner",
            file=sys.stderr,
        )
        raise SystemExit(9)


def _ensure_fc_pinned(root: Path, fc: Path) -> str | None:
    want = json.loads((root / "data" / "catalog.json").read_text(encoding="utf-8"))["meta"]["upstreamCommit"]
    have = subprocess.run(
        ["git", "-C", str(fc), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    ).stdout.strip() or "none"
    if have != want:
        return f"formal-conjectures checkout is at {have}, expected {want} (run tools/oma.sh setup)"
    return None


def _prepare_module_and_mtimes(
    root: Path,
    fc: Path,
    file_rel: str,
    lint_data: dict[str, Any],
) -> tuple[bool, str, list[list[Any]]]:
    """Stage & build missing merged modules, matching tools/check.sh invariants."""
    configure_merged_libraries(fc)
    module = str(lint_data["imports"])
    if module != "Mathlib" and not module.startswith("FormalConjectures."):
        stage_res = subprocess.run(
            ["lean", "--run", str(root / "tools" / "oma_stage.lean"), str(root), module],
            cwd=str(fc),
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        if stage_res.returncode != 0:
            return False, f"could not stage merged Lean modules: {stage_res.stderr or stage_res.stdout}", []

    lean_path = resolve_lean_path(fc)
    search_dirs = [Path(d) for d in lean_path.split(os.pathsep) if d]
    lean_bin = resolve_lean_binary(fc)

    if module == "Mathlib":
        # Check Mathlib.olean exists before running.
        if find_olean("Mathlib", search_dirs) is None:
            build_res = subprocess.run(
                ["lake", "build", "Mathlib"],
                cwd=str(fc),
                capture_output=True,
                text=True,
                check=False,
                timeout=1200,
            )
            if build_res.returncode != 0:
                return False, f"could not build imported module Mathlib: {build_res.stderr or build_res.stdout}", []
        olean = find_olean("Mathlib", search_dirs)
        return True, "", [["Mathlib", olean.stat().st_mtime_ns if olean else 0]]

    # Walk closure of `module` to verify external .oleans and build missing local merged modules.
    pending = [module]
    visited: set[str] = set()
    local_deps: dict[str, tuple[Path, list[str]]] = {}
    external_mtimes: dict[str, int] = {}
    missing_external = False

    while pending:
        mod = pending.pop()
        if mod in visited or is_builtin_module(mod):
            continue
        visited.add(mod)
        if is_merged_module(mod):
            rel = module_to_relpath(mod)
            if rel is None or not (fc / f"{rel}.lean").is_file():
                missing_external = True
                break
            src_path = fc / f"{rel}.lean"
            imps = list(parse_lean_header(src_path.read_text(encoding="utf-8")).imports)
            local_deps[mod] = (src_path, imps)
            pending.extend(imps)
        else:
            olean = find_olean(mod, search_dirs)
            rel = module_to_relpath(mod)
            src_path = fc / f"{rel}.lean" if rel else None
            if olean is None or (
                src_path is not None
                and src_path.is_file()
                and olean.stat().st_mtime_ns < src_path.stat().st_mtime_ns
            ):
                missing_external = True
                break
            external_mtimes[mod] = olean.stat().st_mtime_ns
            if src_path is not None and src_path.is_file() and mod.startswith("FormalConjectures"):
                pending.extend(parse_lean_header(src_path.read_text(encoding="utf-8")).imports)

    if missing_external:
        build_res = subprocess.run(
            ["lake", "build", module],
            cwd=str(fc),
            capture_output=True,
            text=True,
            check=False,
            timeout=1200,
        )
        if build_res.returncode != 0:
            return False, f"could not build imported module {module}: {build_res.stderr or build_res.stdout}", []
        olean = find_olean(module, search_dirs)
        return True, "", [[module, olean.stat().st_mtime_ns if olean else time.time_ns()]]

    # Topologically build missing/stale local merged modules directly with `lean`.
    order: list[str] = []
    state_mark: dict[str, int] = {}

    def dfs(m: str) -> bool:
        st = state_mark.get(m, 0)
        if st == 2:
            return True
        if st == 1:
            return False
        state_mark[m] = 1
        for dep in local_deps[m][1]:
            if dep in local_deps and not dfs(dep):
                return False
        state_mark[m] = 2
        order.append(m)
        return True

    if module in local_deps and not dfs(module):
        return False, f"dependency cycle in {module}", []

    build_lib = fc / ".lake" / "build" / "lib" / "lean"
    env = dict(os.environ, LEAN_PATH=lean_path)
    built_mtimes: dict[str, int] = dict(external_mtimes)
    for mod in order:
        src_path, imps = local_deps[mod]
        rel = module_to_relpath(mod)
        assert rel is not None
        olean = build_lib / f"{rel}.olean"
        up_to_date = olean.is_file() and olean.stat().st_mtime_ns >= src_path.stat().st_mtime_ns
        if up_to_date:
            omtime = olean.stat().st_mtime_ns
            for dep in imps:
                if dep in built_mtimes and built_mtimes[dep] > omtime:
                    up_to_date = False
                    break
        if not up_to_date:
            olean.parent.mkdir(parents=True, exist_ok=True)
            res = subprocess.run(
                [
                    lean_bin,
                    "-R",
                    str(fc),
                    "-DautoImplicit=true",
                    "-DrelaxedAutoImplicit=true",
                    "-o",
                    str(olean),
                    str(src_path),
                ],
                cwd=str(fc),
                env=env,
                capture_output=True,
                text=True,
                check=False,
                timeout=300,
            )
            if res.returncode != 0:
                return False, f"could not build imported module {module}: {res.stderr or res.stdout}", []
        built_mtimes[mod] = olean.stat().st_mtime_ns

    # Include mtimes of the submission's own imports so edits to upstream modules reload cleanly.
    sub_path = root / file_rel
    if sub_path.is_file():
        for imp in parse_lean_header(sub_path.read_text(encoding="utf-8")).imports:
            if imp not in built_mtimes and not is_builtin_module(imp):
                ol = find_olean(imp, search_dirs)
                if ol is not None:
                    built_mtimes[imp] = ol.stat().st_mtime_ns

    return True, "", [[k, built_mtimes[k]] for k in sorted(built_mtimes)]


def cmd_start(args: argparse.Namespace) -> int:
    _check_no_local_checks()
    root = _root_dir()
    state = _state_dir(root)
    fc = _fc_dir(root, state)
    sock_path, pid_path, log_path, _ = _daemon_paths(state)

    if sock_path.exists():
        try:
            resp = _rpc_call(sock_path, {"op": "ping"}, timeout=2.0)
            if resp.get("ok"):
                print(f"oma-daemon: already running (pid {resp.get('pid')})")
                return 0
        except OSError:
            pass

    if not args.allow_unpinned:
        err = _ensure_fc_pinned(root, fc)
        if err:
            print(f"oma-daemon: {err}", file=sys.stderr)
            return 2

    configure_merged_libraries(fc)

    if args.foreground:
        server = OmaDaemonServer(root, state, fc, idle_seconds=args.idle_seconds)
        return server.serve()

    state.mkdir(parents=True, exist_ok=True)
    log_handle = log_path.open("ab")
    cmd = [
        sys.executable,
        "-I",
        str(Path(__file__).resolve()),
        "start",
        "--foreground",
        "--idle-seconds",
        str(args.idle_seconds),
    ]
    if args.allow_unpinned:
        cmd.append("--allow-unpinned")
    proc = subprocess.Popen(
        cmd,
        cwd=str(root),
        stdin=subprocess.DEVNULL,
        stdout=log_handle,
        stderr=subprocess.STDOUT,
        start_new_session=True,
    )
    deadline = time.time() + 30.0
    while time.time() < deadline:
        if proc.poll() is not None:
            print(f"oma-daemon: failed to start (see {log_path})", file=sys.stderr)
            return 1
        if sock_path.exists():
            try:
                resp = _rpc_call(sock_path, {"op": "ping"}, timeout=2.0)
                if resp.get("ok"):
                    print(f"oma-daemon: started (pid {resp.get('pid')}, socket {sock_path})")
                    return 0
            except OSError:
                pass
        time.sleep(0.1)
    print(f"oma-daemon: timed out waiting for socket {sock_path}", file=sys.stderr)
    return 1


def cmd_stop(_args: argparse.Namespace) -> int:
    root = _root_dir()
    state = _state_dir(root)
    sock_path, pid_path, _, _ = _daemon_paths(state)
    stopped = False
    if sock_path.exists():
        try:
            _rpc_call(sock_path, {"op": "shutdown"}, timeout=5.0)
            stopped = True
        except OSError:
            pass
    if pid_path.is_file():
        try:
            pid = int(pid_path.read_text(encoding="utf-8").strip())
        except ValueError:
            pid = 0
        if pid > 0 and _process_alive(pid):
            if not stopped:
                try:
                    os.kill(pid, signal.SIGTERM)
                except OSError:
                    pass
            deadline = time.time() + 8.0
            while time.time() < deadline and _process_alive(pid):
                time.sleep(0.1)
            if _process_alive(pid):
                try:
                    os.kill(pid, signal.SIGKILL)
                except OSError:
                    pass
            stopped = True
    for p in (sock_path, pid_path):
        try:
            if p.exists():
                p.unlink()
        except OSError:
            pass
    print("oma-daemon: stopped" if stopped else "oma-daemon: not running")
    return 0


def cmd_status(args: argparse.Namespace) -> int:
    root = _root_dir()
    state = _state_dir(root)
    sock_path, _, _, _ = _daemon_paths(state)
    if not sock_path.exists():
        if args.json:
            print(json.dumps({"running": False, "socket": str(sock_path)}))
        else:
            print("oma-daemon: stopped")
        return 1
    try:
        resp = _rpc_call(sock_path, {"op": "status"}, timeout=3.0)
    except OSError:
        if args.json:
            print(json.dumps({"running": False, "socket": str(sock_path)}))
        else:
            print("oma-daemon: stopped (stale socket)")
        return 1
    resp["running"] = True
    if args.json:
        print(json.dumps(resp))
    else:
        rss = resp.get("lsp_rss_mb")
        rss_str = f"{rss} MB" if rss is not None else "unknown"
        print(
            f"oma-daemon: running (pid {resp.get('pid')}, lsp_pid {resp.get('lsp_pid')}, "
            f"lsp_rss {rss_str}, checks {resp.get('checks_served')}, uptime {resp.get('uptime_seconds')}s)"
        )
    return 0


def _write_verdict(out_path: str | None, data: dict[str, Any]) -> None:
    payload = json.dumps(data, ensure_ascii=False)
    if out_path:
        Path(out_path).write_text(payload + "\n", encoding="utf-8")
    else:
        print(payload)


def cmd_check(args: argparse.Namespace) -> int:
    _check_no_local_checks()
    root = _root_dir()
    state = _state_dir(root)
    fc = _fc_dir(root, state)
    sock_path, _, _, _ = _daemon_paths(state)

    lint_proc = subprocess.run(
        [sys.executable, "-I", str(root / "tools" / "lint.py"), args.file, str(root / "data" / "catalog.json")],
        cwd=str(root),
        capture_output=True,
        text=True,
        check=False,
    )
    try:
        lint_data = json.loads(lint_proc.stdout)
    except ValueError:
        _write_verdict(
            args.verdict,
            {"file": args.file, "verdict": "fault", "reason": "lint produced invalid JSON", "log": lint_proc.stderr[-6000:]},
        )
        return 2
    if lint_proc.returncode != 0:
        out = dict(lint_data)
        out.update(
            verdict="rejected",
            reason="lint: " + "; ".join(lint_data.get("errors") or []),
            log="",
        )
        _write_verdict(args.verdict, out)
        return 1

    err = _ensure_fc_pinned(root, fc)
    if err:
        out = dict(lint_data)
        out.update(verdict="fault", reason=err, log="")
        _write_verdict(args.verdict, out)
        return 2

    if not args.no_stage:
        ok, prep_err, dep_mtimes = _prepare_module_and_mtimes(root, fc, args.file, lint_data)
        if not ok:
            out = dict(lint_data)
            out.update(verdict="fault", reason=prep_err, log="")
            _write_verdict(args.verdict, out)
            return 2
    else:
        dep_mtimes = []

    if not sock_path.exists():
        if not args.auto_start:
            out = dict(lint_data)
            out.update(verdict="fault", reason="oma-daemon is not running (run tools/oma.sh daemon start)", log="")
            _write_verdict(args.verdict, out)
            return 2
        rc = cmd_start(
            argparse.Namespace(
                foreground=False,
                idle_seconds=int(os.environ.get("OMA_DAEMON_IDLE_SECONDS", DEFAULT_IDLE_SECONDS)),
                allow_unpinned=False,
            )
        )
        if rc != 0:
            out = dict(lint_data)
            out.update(verdict="fault", reason="could not start oma-daemon", log="")
            _write_verdict(args.verdict, out)
            return 2

    src_path = Path(args.file)
    if not src_path.is_absolute():
        src_path = root / src_path
    src_text = src_path.read_text(encoding="utf-8", errors="surrogateescape")
    timeout = float(os.environ.get("OMA_DAEMON_CHECK_TIMEOUT", DEFAULT_CHECK_TIMEOUT))

    try:
        resp = _rpc_call(
            sock_path,
            {
                "op": "check",
                "lint": lint_data,
                "source": src_text,
                "sub_name": Path(args.file).name,
                "dep_mtimes": dep_mtimes,
                "timeout": timeout,
            },
            timeout=timeout + 30.0,
        )
    except OSError as exc:
        out = dict(lint_data)
        out.update(verdict="fault", reason=f"oma-daemon connection failed: {exc}", log="")
        _write_verdict(args.verdict, out)
        return 2

    if not resp.get("ok"):
        out = dict(lint_data)
        out.update(verdict="fault", reason=str(resp.get("error") or "oma-daemon failed"), log="")
        _write_verdict(args.verdict, out)
        return 2

    _write_verdict(args.verdict, resp["verdict"])
    return int(resp["exit_code"])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Persistent warm Lean LSP daemon for OMA")
    sub = parser.add_subparsers(dest="command", required=True)

    p_start = sub.add_parser("start", help="Start the warm Lean LSP daemon")
    p_start.add_argument("--foreground", action="store_true")
    p_start.add_argument(
        "--idle-seconds",
        type=int,
        default=int(os.environ.get("OMA_DAEMON_IDLE_SECONDS", DEFAULT_IDLE_SECONDS)),
    )
    p_start.add_argument("--allow-unpinned", action="store_true")

    sub.add_parser("stop", help="Stop the running Lean LSP daemon")

    p_status = sub.add_parser("status", help="Show daemon status")
    p_status.add_argument("--json", action="store_true")

    p_check = sub.add_parser("check", help="Check a submission file using the daemon")
    p_check.add_argument("file")
    p_check.add_argument("verdict", nargs="?")
    p_check.add_argument("--auto-start", action="store_true")
    p_check.add_argument("--no-stage", action="store_true")

    args = parser.parse_args(argv)
    if args.command == "start":
        return cmd_start(args)
    if args.command == "stop":
        return cmd_stop(args)
    if args.command == "status":
        return cmd_status(args)
    if args.command == "check":
        return cmd_check(args)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
