#!/usr/bin/env python3
"""Check and shrink `import Mathlib` to minimal concrete `Mathlib.*` submodules."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Callable

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from oma_lean import (  # noqa: E402
    parse_lean_header,
    resolve_lean_binary,
    resolve_lean_path,
)


_PROBE_SNIPPET = """
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modNames := env.allImportedModuleNames
  let mut needed : NameHashSet := {}
  for (_, cinfo) in env.constants.map₂.toList do
    for u in cinfo.getUsedConstantsAsSet.toList do
      if let some idx := env.getModuleIdxFor? u then
        if h : idx.toNat < modNames.size then
          let m := modNames[idx.toNat]
          if m.getRoot == `Mathlib then
            needed := needed.insert m
  for m in (needed.toList.mergeSort (fun a b => a.toString < b.toString)) do
    IO.println s!"OMA_MIN_IMP:{m}"
"""


def _root_dir() -> Path:
    return TOOLS_DIR.parent


def _default_fc(root: Path) -> Path:
    state = Path(os.environ.get("OMA_STATE", root / ".oma"))
    return Path(os.environ.get("OMA_FC", state / "formal-conjectures"))


def classify_imports(rel_path: str, imports: tuple[str, ...]) -> tuple[list[str], list[str], str]:
    """Split `<imports>` into `(locked, shrinkable, kind)` according to OMA lint rules."""
    norm = rel_path.replace("\\", "/")
    if norm.startswith("statements/"):
        kind = "statement"
    elif norm.startswith("reductions/"):
        kind = "reduction"
    elif norm.startswith("proofs/"):
        kind = "proof"
    else:
        kind = "other"

    if not imports:
        return [], [], kind
    if kind in ("proof", "reduction"):
        return [imports[0]], list(imports[1:]), kind
    return [], list(imports), kind


def rewrite_imports(src: str, new_imports: list[str]) -> str:
    """Replace the import statements in `<src>` while preserving comments and body."""
    parsed = parse_lean_header(src)
    if not parsed.import_spans:
        block = "\n".join(f"import {m}" for m in new_imports)
        return f"{block}\n\n{src}" if block else src

    first_start = parsed.import_spans[0][0]
    last_end = parsed.import_spans[-1][1]
    prefix = src[:first_start]
    suffix = src[last_end:]
    block = "\n".join(f"import {m}" for m in new_imports)
    return prefix + block + suffix


def _is_strict_kind(kind: str) -> bool:
    return kind in ("statement", "reduction")


def discover_top_mathlib_barrels(fc_dir: Path) -> list[str]:
    """Read top-level `Mathlib.*` barrel modules from `Mathlib.lean` if present."""
    candidates: list[Path] = [
        fc_dir / ".lake" / "packages" / "mathlib" / "Mathlib.lean",
        fc_dir / "Mathlib.lean",
    ]
    for path in candidates:
        if path.is_file():
            parsed = parse_lean_header(path.read_text(encoding="utf-8", errors="replace"))
            # Group by second-level domain (e.g. Mathlib.Algebra, Mathlib.Data, Mathlib.Tactic)
            seen: list[str] = []
            seen_set: set[str] = set()
            for mod in parsed.imports:
                parts = mod.split(".")
                top = ".".join(parts[:2]) if len(parts) >= 2 else mod
                if top not in seen_set:
                    seen_set.add(top)
                    seen.append(top)
            # Prioritize Mathlib.Tactic first/last cleanly.
            return seen
    return ["Mathlib.Tactic"]


def _probe_needed_modules(
    src: str,
    lean_bin: str,
    lean_path: str,
    fc_dir: Path,
    *,
    strict_auto_implicit: bool,
    timeout: float = 300.0,
) -> list[str]:
    """Run a local Lean probe to collect `Mathlib.*` modules owning used constants."""
    parsed = parse_lean_header(src)
    extra = "\nimport Lean\n"
    if strict_auto_implicit:
        extra += "set_option autoImplicit false\nset_option relaxedAutoImplicit false\n"
    probe_src = src[: parsed.header_end] + extra + src[parsed.header_end :] + "\n" + _PROBE_SNIPPET

    env = dict(os.environ)
    if lean_path:
        env["LEAN_PATH"] = lean_path
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(fc_dir), delete=False, encoding="utf-8") as tmp:
        tmp.write(probe_src)
        tmp_path = Path(tmp.name)
    try:
        res = subprocess.run(
            [lean_bin, str(tmp_path)],
            cwd=str(fc_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
            timeout=timeout,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    found: list[str] = []
    for line in res.stdout.splitlines():
        if line.startswith("OMA_MIN_IMP:"):
            mod = line[len("OMA_MIN_IMP:") :].strip()
            if mod and mod not in found:
                found.append(mod)
    return found


def make_lean_compiler(
    lean_bin: str,
    lean_path: str,
    fc_dir: Path,
    *,
    strict_auto_implicit: bool,
    timeout: float = 180.0,
) -> Callable[[str], bool]:
    """Return a predicate testing whether a Lean source compiles cleanly."""
    env = dict(os.environ)
    if lean_path:
        env["LEAN_PATH"] = lean_path
    opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if strict_auto_implicit else []

    def compiles(candidate_src: str) -> bool:
        with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", dir=str(fc_dir), delete=False, encoding="utf-8"
        ) as tmp:
            tmp.write(candidate_src)
            tmp_path = Path(tmp.name)
        try:
            res = subprocess.run(
                [lean_bin, "--json", *opts, str(tmp_path)],
                cwd=str(fc_dir),
                env=env,
                capture_output=True,
                text=True,
                check=False,
                timeout=timeout,
            )
        finally:
            tmp_path.unlink(missing_ok=True)
        if res.returncode != 0:
            return False
        for line in res.stdout.splitlines():
            try:
                msg = json.loads(line)
            except ValueError:
                continue
            if isinstance(msg, dict) and msg.get("severity") == "error":
                return False
        return True

    return compiles


def shrink_imports(
    src: str,
    rel_path: str,
    compiles_fn: Callable[[str], bool],
    *,
    probe_modules: list[str] | None = None,
    domain_barrels: list[str] | None = None,
) -> dict[str, Any]:
    """Find a minimal compiling import list by combining probe candidates and greedy pruning."""
    parsed = parse_lean_header(src)
    locked, shrinkable, kind = classify_imports(rel_path, parsed.imports)
    original = list(parsed.imports)

    if not shrinkable:
        return {
            "ok": True,
            "changed": False,
            "kind": kind,
            "original_imports": original,
            "minimal_imports": original,
            "reason": "no shrinkable Mathlib imports",
        }

    # Deduplicate while preserving order.
    dedup_shrink: list[str] = []
    for mod in shrinkable:
        if mod not in locked and mod not in dedup_shrink:
            dedup_shrink.append(mod)

    has_barrel = "Mathlib" in dedup_shrink
    candidate: list[str] | None = None

    if has_barrel:
        # 1) Try removing `Mathlib` altogether if locked imports already suffice.
        without_barrel = [m for m in dedup_shrink if m != "Mathlib"]
        if (locked or without_barrel) and compiles_fn(rewrite_imports(src, locked + without_barrel)):
            candidate = without_barrel

        # 2) Try probe-discovered submodules (+ Mathlib.Tactic fallback).
        if candidate is None and probe_modules:
            probe_list = list(dict.fromkeys([*without_barrel, *probe_modules]))
            if compiles_fn(rewrite_imports(src, locked + probe_list)):
                candidate = probe_list
            elif "Mathlib.Tactic" not in probe_list:
                with_tactic = [*probe_list, "Mathlib.Tactic"]
                if compiles_fn(rewrite_imports(src, locked + with_tactic)):
                    candidate = with_tactic

        # 3) Try coarse domain barrels if Mathlib.lean is available.
        if candidate is None and domain_barrels:
            barrels = list(dict.fromkeys([*without_barrel, *domain_barrels]))
            if barrels and compiles_fn(rewrite_imports(src, locked + barrels)):
                candidate = barrels

    if candidate is None:
        candidate = list(dedup_shrink)

    # Greedily prune redundant shrinkable imports from back to front.
    kept = list(candidate)
    idx = len(kept) - 1
    while idx >= 0:
        if kind == "statement" and not locked and len(kept) <= 1:
            break
        trial = kept[:idx] + kept[idx + 1 :]
        if (locked or trial) and compiles_fn(rewrite_imports(src, locked + trial)):
            kept = trial
        idx -= 1

    final_imports = locked + kept
    return {
        "ok": True,
        "changed": final_imports != original,
        "kind": kind,
        "original_imports": original,
        "minimal_imports": final_imports,
        "reason": "shrunk" if final_imports != original else "already minimal",
    }


def check_file_imports(rel_path: str, src: str) -> dict[str, Any]:
    """Static check reporting whether `<src>` imports the full `Mathlib` barrel."""
    parsed = parse_lean_header(src)
    locked, shrinkable, kind = classify_imports(rel_path, parsed.imports)
    has_barrel = "Mathlib" in shrinkable
    return {
        "file": rel_path,
        "kind": kind,
        "imports": list(parsed.imports),
        "locked_imports": locked,
        "shrinkable_imports": shrinkable,
        "uses_full_mathlib": has_barrel,
        "warning": (
            f"{rel_path}: imports full `Mathlib` (~3-4 GB RAM); run "
            f"`python3 -I tools/min_imports.py {rel_path} --apply` to shrink to concrete `Mathlib.*` submodules"
            if has_barrel
            else ""
        ),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Check or shrink `import Mathlib` to minimal concrete `Mathlib.*` submodules."
    )
    parser.add_argument("file", help="Path to a .lean file (e.g. statements/foo.lean)")
    parser.add_argument("--check", action="store_true", help="Static check for broad `import Mathlib`")
    parser.add_argument("--strict", action="store_true", help="Exit 1 with --check if `import Mathlib` is used")
    parser.add_argument("--apply", action="store_true", help="Rewrite the file's imports in place")
    parser.add_argument("--json", action="store_true", help="Print machine-readable JSON output")
    parser.add_argument("--fc", default=None, help="Path to pinned formal-conjectures checkout")
    args = parser.parse_args(argv)

    root = _root_dir()
    file_path = Path(args.file)
    if not file_path.is_absolute():
        file_path = root / file_path
    if not file_path.is_file():
        print(f"min_imports: file not found: {args.file}", file=sys.stderr)
        return 2

    try:
        rel_path = str(file_path.resolve().relative_to(root.resolve())).replace("\\", "/")
    except ValueError:
        rel_path = args.file

    src = file_path.read_text(encoding="utf-8")
    static = check_file_imports(rel_path, src)

    if args.check:
        if args.json:
            print(json.dumps(static, ensure_ascii=False))
        elif static["uses_full_mathlib"]:
            print(f"warning: {static['warning']}", file=sys.stderr)
        else:
            print(f"min_imports: {rel_path}: ok ({', '.join(static['imports'])})")
        return 1 if (args.strict and static["uses_full_mathlib"]) else 0

    if os.environ.get("OMA_NO_LOCAL_CHECKS", "0") != "0":
        print(
            "OMA_NO_LOCAL_CHECKS=1: tools/min_imports.py refuses to run Lean on this runner",
            file=sys.stderr,
        )
        return 9

    fc_dir = Path(args.fc) if args.fc else _default_fc(root)
    if not fc_dir.is_dir():
        print(f"min_imports: formal-conjectures not found at {fc_dir} (run tools/oma.sh setup)", file=sys.stderr)
        return 2

    lean_bin = os.environ.get("OMA_MIN_IMPORTS_LEAN_BIN") or resolve_lean_binary(fc_dir)
    if not lean_bin:
        print("min_imports: lean binary not found on PATH", file=sys.stderr)
        return 2
    lean_path = os.environ.get("LEAN_PATH") or resolve_lean_path(fc_dir)

    strict_auto = _is_strict_kind(static["kind"])
    probe_mods: list[str] = []
    if static["uses_full_mathlib"]:
        probe_mods = _probe_needed_modules(
            src, lean_bin, lean_path, fc_dir, strict_auto_implicit=strict_auto
        )
    barrels = discover_top_mathlib_barrels(fc_dir) if static["uses_full_mathlib"] else []
    compiles_fn = make_lean_compiler(
        lean_bin, lean_path, fc_dir, strict_auto_implicit=strict_auto
    )
    result = shrink_imports(
        src,
        rel_path,
        compiles_fn,
        probe_modules=probe_mods,
        domain_barrels=barrels,
    )
    result["file"] = rel_path

    if args.apply and result["changed"]:
        new_src = rewrite_imports(src, result["minimal_imports"])
        file_path.write_text(new_src, encoding="utf-8")
        result["applied"] = True
    else:
        result["applied"] = False

    if args.json:
        print(json.dumps(result, ensure_ascii=False))
    else:
        orig_s = ", ".join(result["original_imports"])
        min_s = ", ".join(result["minimal_imports"])
        if result["changed"]:
            verb = "updated" if result["applied"] else "suggested"
            print(f"min_imports: {rel_path}: {verb} [{orig_s}] -> [{min_s}]")
        else:
            print(f"min_imports: {rel_path}: already minimal [{min_s}]")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
