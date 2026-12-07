#!/usr/bin/env python3
"""Shared Lean wrapper, diagnostic, axiom-audit, and LEAN_PATH helpers for OMA tools."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
from typing import Any


ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
BUILTIN_ROOTS = ("Init", "Std", "Lean", "Lake")
MERGED_PREFIXES = ("OMAStatements.", "OMAReductions.")
_IMPORT_MOD_RE = re.compile(r"(?:«[^»]*»|[^\s«/-])+")
_IMPORT_KW_RE = re.compile(r"import[ \t\r\n]")
_AXIOM_SHAPED_RE = re.compile(r"depends? on (any )?axioms")
_MISSING_OLEAN_RE = re.compile(
    r"^object file '(?:([^']*)/)?\.lake/build/lib/lean/([^']*)\.olean' of module \S+ does not exist"
)
_UNKNOWN_PREFIX_RE = re.compile(r"^unknown module prefix '\W*(\w+)\W*'")
_UNREADABLE_OLEAN_RE = re.compile(r"^failed to read file '[^']*\.olean'")
_ERROR_LINE_RE = re.compile(r"(?:^|:)[0-9]+:[0-9]+: error", re.M)


@dataclass(frozen=True)
class HeaderParseResult:
    """Parsed Lean file header imports and insertion offset."""

    imports: tuple[str, ...]
    header_end: int
    import_spans: tuple[tuple[int, int, str], ...]


@dataclass(frozen=True)
class WrappedSubmission:
    """Wrapped submission buffer plus metadata needed to audit diagnostics."""

    text: str
    nonce: str
    theorem: str
    sub_type: str
    audit_line: int
    inserted_after: int
    inserted_added: int
    guard: str


def parse_lean_header(src: str) -> HeaderParseResult:
    """Scan whitespace, comments, and `import` lines exactly as Lean's parser does."""
    i, end, n = 0, 0, len(src)
    imports: list[str] = []
    spans: list[tuple[int, int, str]] = []
    while i < n:
        if src[i] in " \t\r\n":
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j + 1
        elif src.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                elif src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                else:
                    i += 1
            if depth:
                break
        elif _IMPORT_KW_RE.match(src[i : i + 7]):
            stmt_start = i
            i += 7
            while i < n and src[i] in " \t\r\n":
                i += 1
            m = _IMPORT_MOD_RE.match(src, i)
            if not m:
                break
            mod = m.group(0)
            i = end = m.end()
            imports.append(mod)
            spans.append((stmt_start, end, mod))
        else:
            break
    return HeaderParseResult(
        imports=tuple(imports),
        header_end=end,
        import_spans=tuple(spans),
    )


def statement_guard(lint_data: dict[str, Any]) -> str:
    """Build the `_root_` statement guard matching tools/check.sh verbatim."""
    target = str(lint_data.get("target") or "")
    thm = str(lint_data.get("theorem") or "")
    sub_type = str(lint_data.get("type") or "")
    if not target or not thm or sub_type == "statement":
        return ""
    if target.startswith("type_of% @"):
        root = "type_of% @_root_." + target[len("type_of% @") :]
    else:
        root = "_root_." + target
    if sub_type == "reduction":
        ns = thm[: -len(".main")]
        hyps = lint_data.get("hypotheses") or []
        chain = "".join(f"_root_.{ns}.H{i} → " for i in range(1, len(hyps) + 1))
        return f"example : {chain}{root} := _root_.{thm}"
    skip = lint_data.get("skipAxiomsOf") or []
    if skip:
        return f"example : _root_.{skip[0]} = _root_.OMA.answer → {root} := _root_.{thm}"
    if thm.endswith(".disproof"):
        return f"example : ¬ ({root}) := _root_.{thm}"
    return f"example : {root} := _root_.{thm}"


def build_submission_wrapper(
    src: str,
    lint_data: dict[str, Any],
    audit_lean_path: Path,
    *,
    nonce: str | None = None,
    inject_auto_implicit_false: bool = False,
) -> WrappedSubmission:
    """Build the wrapped Lean file buffer matching tools/check.sh invariants."""
    sub_type = str(lint_data.get("type") or "")
    thm = str(lint_data.get("theorem") or "")
    skip = [str(s) for s in (lint_data.get("skipAxiomsOf") or []) if s]
    guard = statement_guard(lint_data)
    marker = nonce or f"OMA_AUDIT_{secrets.token_hex(16)}"

    parsed = parse_lean_header(src)
    insert_parts: list[str] = []
    if inject_auto_implicit_false and sub_type in ("reduction", "statement"):
        insert_parts.append(
            "set_option autoImplicit false\nset_option relaxedAutoImplicit false"
        )
    if skip:
        insert_parts.append(audit_lean_path.read_text(encoding="utf-8"))

    if insert_parts:
        block = "\n".join(insert_parts)
        after_line = src[: parsed.header_end].count("\n") + 1
        added_lines = block.count("\n") + 2
        body = src[: parsed.header_end] + "\n" + block + "\n" + src[parsed.header_end :]
    else:
        after_line = 0
        added_lines = 0
        body = src

    if skip:
        root_skip = "".join(f" _root_.{s}" for s in skip)
        tail = f'\n{guard}\n#print "{marker}"\n#oma_axioms _root_.{thm} skipping{root_skip}\n'
    else:
        tail = f'\n{guard}\n#print "{marker}"\n#print axioms _root_.{thm}\n'

    wrapped = body + tail
    audit_line = wrapped.count("\n")
    return WrappedSubmission(
        text=wrapped,
        nonce=marker,
        theorem=thm,
        sub_type=sub_type,
        audit_line=audit_line,
        inserted_after=after_line,
        inserted_added=added_lines,
        guard=guard,
    )


def format_lean_messages(
    messages: list[dict[str, Any]],
    sub_name: str,
    inserted_after: int,
    inserted_added: int,
    stderr_text: str = "",
) -> str:
    """Format Lean JSON/LSP messages into standard compiler log with original line numbers."""
    out: list[str] = []
    for msg in messages:
        try:
            text = str(msg["data"])
            sev = str(msg["severity"])
            caption = msg.get("caption")
            if caption:
                text = f"{caption}:\n{text}"
            if sev != "information":
                pos = msg["pos"]
                line = int(pos["line"])
                col = int(pos["column"])
                fname = str(msg["fileName"])
                if inserted_added and fname == sub_name and line >= inserted_after + inserted_added:
                    line -= inserted_added
                text = f"{fname}:{line}:{col}: {sev}: {text}"
        except (KeyError, TypeError, ValueError):
            text = json.dumps(msg, ensure_ascii=False)
        out.append(text[:-1] if text.endswith("\n") else text)
    while out and not out[-1]:
        out.pop()
    if stderr_text:
        out.append(stderr_text)
    return "\n".join(out)


def _library_exists(root: str, fc_dir: Path) -> bool:
    if root in BUILTIN_ROOTS:
        return True
    candidates = [fc_dir] + [p for p in (fc_dir / ".lake" / "packages").glob("*") if p.is_dir()]
    for base in candidates:
        if (base / f"{root}.lean").is_file() or (base / root).is_dir():
            return True
    return False


def detect_infrastructure_error(
    messages: list[dict[str, Any]],
    sub_name: str,
    fc_dir: Path,
    stderr_text: str = "",
) -> str:
    """Detect missing/unreadable .olean or Lean OOM matching tools/check.sh."""
    if re.search(r"^INTERNAL PANIC: out of memory", stderr_text, re.M):
        return "Lean ran out of memory"
    for msg in messages:
        if not isinstance(msg, dict) or msg.get("severity") != "error" or msg.get("fileName") != sub_name:
            continue
        text = str(msg.get("data", ""))
        if _UNREADABLE_OLEAN_RE.match(text):
            return "an imported module's compiled file (.olean) is missing or unreadable"
        m = _MISSING_OLEAN_RE.match(text)
        if m:
            pkg_prefix = Path(m.group(1)) if m.group(1) else fc_dir
            if not pkg_prefix.is_absolute():
                pkg_prefix = fc_dir / pkg_prefix
            if (pkg_prefix / f"{m.group(2)}.lean").is_file():
                return "an imported module's compiled file (.olean) is missing or unreadable"
        m = _UNKNOWN_PREFIX_RE.match(text)
        if m and _library_exists(m.group(1), fc_dir):
            return "an imported module's compiled file (.olean) is missing or unreadable"
    return ""


def audit_axioms(
    messages: list[dict[str, Any]],
    thm: str,
    nonce: str,
    sub_name: str,
    audit_line: int,
) -> str:
    """Audit `#print axioms` / `#oma_axioms` messages matching tools/check.sh verbatim."""

    def at_line(m: dict[str, Any], line: int) -> bool:
        pos = m.get("pos")
        return (
            m.get("fileName") == sub_name
            and m.get("severity") == "information"
            and not m.get("caption")
            and isinstance(pos, dict)
            and pos.get("line") == line
            and pos.get("column") == 0
        )

    marks = [
        i
        for i, m in enumerate(messages)
        if isinstance(m, dict) and m.get("data") == nonce and at_line(m, audit_line - 1)
    ]
    if len(marks) != 1:
        return "NOAX"

    reports = [
        m
        for m in messages[marks[0] + 1 :]
        if isinstance(m, dict) and _AXIOM_SHAPED_RE.search(str(m.get("data", "")))
    ]
    if len(reports) != 1:
        return "NOAX"

    report_msg = reports[0]
    if not at_line(report_msg, audit_line):
        return "NOAX"

    quoted_thm = re.escape("'" + thm + "'")
    report = str(report_msg.get("data", "")).rstrip()
    if re.fullmatch(quoted_thm + r" does not depend on any axioms", report):
        return "OK"
    match = re.fullmatch(quoted_thm + r" depends on axioms: \[([^\]]*)\]", report)
    if not match:
        return "NOAX"
    axioms = {a.strip() for a in match.group(1).replace("\n", " ").split(",") if a.strip()}
    bad = axioms - ALLOWED_AXIOMS
    return "OK" if not bad else "BAD " + ", ".join(sorted(bad))


def evaluate_messages(
    messages: list[dict[str, Any]],
    wrapped: WrappedSubmission,
    sub_name: str,
    fc_dir: Path,
    *,
    returncode: int = 0,
    stderr_text: str = "",
) -> tuple[int, str, str, str]:
    """Produce `(exit_code, verdict, reason, log)` from Lean messages."""
    log = format_lean_messages(
        messages,
        sub_name,
        wrapped.inserted_after,
        wrapped.inserted_added,
        stderr_text=stderr_text,
    )
    infra = detect_infrastructure_error(messages, sub_name, fc_dir, stderr_text=stderr_text)
    if infra and returncode == 1:
        return 2, "fault", f"checker infrastructure: {infra} (Lean exit 1)", log
    if infra and returncode == 0 and any(
        isinstance(m, dict) and m.get("severity") == "error" for m in messages
    ):
        return 2, "fault", f"checker infrastructure: {infra}", log
    if returncode == 124:
        return 1, "rejected", "timeout: over 30 minutes", log
    if returncode == 1:
        return 1, "rejected", "does not compile", log
    if returncode > 128:
        return 1, "rejected", f"does not compile (exit {returncode}: killed)", log
    if returncode != 0:
        return 1, "rejected", f"does not compile (exit {returncode})", log
    if _ERROR_LINE_RE.search(log):
        return 1, "rejected", "compiler reported errors", log
    if wrapped.sub_type == "statement":
        return (
            0,
            "accepted",
            "the statement compiles; it now needs a human review of the translation",
            log,
        )
    ax = audit_axioms(
        messages, wrapped.theorem, wrapped.nonce, sub_name, wrapped.audit_line
    )
    if ax == "OK":
        return (
            0,
            "accepted",
            "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
            log,
        )
    if ax == "NOAX":
        return 1, "rejected", f"no axiom report for {wrapped.theorem}", log
    if ax.startswith("BAD "):
        return 1, "rejected", f"uses forbidden axioms: {ax[4:]}", log
    return 2, "fault", "axiom audit returned an unexpected result", log


def lsp_diagnostics_to_messages(
    diagnostics: list[dict[str, Any]],
    sub_name: str,
) -> list[dict[str, Any]]:
    """Convert LSP `publishDiagnostics` entries into `lean --json` message dicts."""
    sev_map = {1: "error", 2: "warning", 3: "information", 4: "hint"}
    out: list[dict[str, Any]] = []
    for diag in diagnostics:
        if not isinstance(diag, dict):
            continue
        rng = diag.get("range") or {}
        start = rng.get("start") or {}
        line = int(start.get("line", 0)) + 1
        col = int(start.get("character", 0))
        sev = sev_map.get(diag.get("severity"), "information")
        out.append(
            {
                "caption": "",
                "data": str(diag.get("message", "")),
                "fileName": sub_name,
                "pos": {"line": line, "column": col},
                "severity": sev,
            }
        )
    return out


def configure_merged_libraries(fc_dir: Path) -> None:
    """Idempotently add OMAReductions and OMAStatements to `<fc>/lakefile.toml`."""
    lakefile = fc_dir / "lakefile.toml"
    text = lakefile.read_text(encoding="utf-8") if lakefile.is_file() else ""
    changed = False
    for lib in ("OMAReductions", "OMAStatements"):
        (fc_dir / lib).mkdir(parents=True, exist_ok=True)
        opts = "leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
        globs = f'globs = ["{lib}.+"]'
        if f'name = "{lib}"' not in text:
            text += f'\n[[lean_lib]]\nname = "{lib}"\n{globs}\n{opts}\n'
            changed = True
        elif f"{globs}\n{opts}" not in text:
            text = text.replace(f"{globs}\n", f"{globs}\n{opts}\n", 1)
            changed = True
    if changed:
        lakefile.write_text(text, encoding="utf-8")


def _fc_fingerprint(fc_dir: Path, lean_bin: str) -> str:
    head = subprocess.run(
        ["git", "-C", str(fc_dir), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    ).stdout.strip()
    parts = [head, lean_bin]
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        p = fc_dir / name
        if p.is_file():
            st = p.stat()
            parts.append(f"{name}:{st.st_mtime_ns}:{st.st_size}")
        else:
            parts.append(f"{name}:missing")
    return hashlib.sha256("|".join(parts).encode("utf-8")).hexdigest()


def resolve_lean_binary(fc_dir: Path) -> str:
    """Resolve the pinned Lean binary for `<fc_dir>` (bypassing elan shim cwd sensitivity)."""
    lean_cmd = shutil.which("lean")
    if not lean_cmd:
        return ""
    res = subprocess.run(
        [lean_cmd, "--print-prefix"],
        cwd=str(fc_dir),
        capture_output=True,
        text=True,
        check=False,
        timeout=15,
    )
    if res.returncode == 0:
        prefix = res.stdout.strip()
        candidate = Path(prefix) / "bin" / "lean"
        if candidate.is_file():
            return str(candidate)
    return lean_cmd


def resolve_lean_path(fc_dir: Path, *, use_cache: bool = True) -> str:
    """Return `LEAN_PATH` for `<fc_dir>`, caching by workspace fingerprint."""
    lean_bin = resolve_lean_binary(fc_dir)
    cache_file = fc_dir / ".lake" / "oma_lean_path.cache"
    fp = _fc_fingerprint(fc_dir, lean_bin)
    if use_cache and cache_file.is_file():
        try:
            raw = json.loads(cache_file.read_text(encoding="utf-8"))
            if raw.get("fingerprint") == fp:
                cached = str(raw.get("lean_path") or "")
                dirs = [d for d in cached.split(os.pathsep) if d]
                if dirs and all(os.path.isdir(d) for d in dirs):
                    return cached
        except (OSError, ValueError, TypeError):
            pass
    lake_cmd = shutil.which("lake")
    if not lake_cmd:
        return ""
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    res = subprocess.run(
        [lake_cmd, "env", "printenv", "LEAN_PATH"],
        cwd=str(fc_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    if res.returncode != 0:
        return ""
    lean_path = res.stdout.strip()
    if use_cache and lean_path and (fc_dir / ".lake").is_dir():
        try:
            tmp = cache_file.with_name(f".oma_lean_path.{os.getpid()}.tmp")
            tmp.write_text(
                json.dumps({"fingerprint": fp, "lean_path": lean_path}),
                encoding="utf-8",
            )
            os.replace(tmp, cache_file)
        except OSError:
            pass
    return lean_path


def module_to_relpath(module: str) -> str | None:
    """Convert a Lean module name without guillemets to a relative slash path."""
    if not module or "«" in module or "»" in module or "/" in module or "\\" in module:
        return None
    parts = module.split(".")
    if any(not p or p in (".", "..") for p in parts):
        return None
    return "/".join(parts)


def is_builtin_module(module: str) -> bool:
    """Return True for Lean toolchain standard libraries."""
    return any(module == root or module.startswith(root + ".") for root in BUILTIN_ROOTS)


def is_merged_module(module: str) -> bool:
    """Return True for OMAStatements.* or OMAReductions.* modules."""
    return module.startswith(MERGED_PREFIXES)


def find_olean(module: str, search_dirs: list[Path]) -> Path | None:
    """Locate `<module>.olean` in `<search_dirs>`."""
    rel = module_to_relpath(module)
    if rel is None:
        return None
    for directory in search_dirs:
        candidate = directory / f"{rel}.olean"
        if candidate.is_file():
            return candidate
    return None
