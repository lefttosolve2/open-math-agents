#!/usr/bin/env python3
"""Independent, hash-bound Lean review of one fixed graph-helper bundle.

This does not invoke the catalog checker, grant worker ownership, or publish a
mathematical target. It only records actual compiler and explicit-guard evidence.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys

REPOSITORY = "tharunekam/open-math-agents"
BRANCH = "refs/heads/research/controller-checks/graph-blowup-20261130"
PREFIX = "research/controller-checks/graph-blowup"
FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
ROOT = Path(os.environ.get("GITHUB_WORKSPACE", ".")).absolute()
CONTROL, FC, OUT = (ROOT / p for p in ("control", "fc", "graph-evidence"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_json(name, value):
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def command(args, cwd, timeout=120):
    env = {k: os.environ[k] for k in ("PATH", "ELAN_HOME", "LEAN_NUM_THREADS", "LANG") if k in os.environ}
    return subprocess.run(args, cwd=cwd, env=env, capture_output=True, timeout=timeout, check=True).stdout.decode()


def git(path, *args):
    return command(["git", "-C", str(path), *args], ROOT).strip()


def stripped(text):
    output, i, depth = [], 0, 0
    while i < len(text):
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            output.append(" " * (j - i))
            i = j
        elif text.startswith("/-", i):
            output.append("  ")
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            output.append("  ")
            depth -= 1
            i += 2
        else:
            if depth == 0:
                output.append(text[i])
            else:
                output.append("\n" if text[i] == "\n" else " ")
            i += 1
    require(depth == 0, "unterminated source comment")
    return "".join(output)


def source_policy(raw, is_guard):
    require(b'"' not in raw, "this fixed proof bundle permits no quoted text or string literals")
    text = stripped(raw.decode("utf-8"))
    require(not re.search(r"\b(sorry|admit|axiom|axioms|native_decide|unsafe|partial|run_tac|run_cmd|elab|macro|syntax|initialize|implemented_by|extern)\b|#|\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)", text), "forbidden proof or executable construct")
    imports = re.findall(r"^\s*import\s+(.+)$", text, re.M)
    if is_guard:
        require(not imports, "guard must not import modules")
    else:
        require(imports and all(re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)*", x) for line in imports for x in line.split()), "only pinned Mathlib imports allowed")
    return text


def input_bytes(name, record):
    relative = PREFIX + "/" + name
    raw = (CONTROL / relative).read_bytes()
    require(0 < len(raw) <= 262144, "source/guard size outside bound")
    fields = git(CONTROL, "ls-tree", "HEAD", "--", relative).split()
    require(len(fields) == 4 and fields[0] == "100644" and fields[1] == "blob", "not a regular committed input")
    require(fields[2] == blob(raw) == record["git_blob"] and digest(raw) == record["sha256"], "input identity mismatch")
    return raw


def prepare():
    require(not OUT.exists(), "evidence directory must be fresh for this run")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "wrong repository")
    require(os.environ.get("GITHUB_REF") == BRANCH and os.environ.get("GITHUB_EVENT_NAME") == "push", "wrong event or branch")
    head = git(CONTROL, "rev-parse", "HEAD")
    require(head == os.environ.get("GITHUB_SHA") and re.fullmatch(r"[0-9a-f]{40}", head), "event/checkout mismatch")
    require(not git(CONTROL, "diff", "--name-only", "HEAD"), "modified control checkout")
    raw = (CONTROL / PREFIX / "manifest.json").read_bytes()
    manifest = json.loads(raw)
    require(manifest["schema_version"] == 1 and manifest["purpose"] == "independent_graph_helper_review", "wrong manifest")
    require(set(manifest["inputs"]) == {"Source.lean", "Guard.lean"}, "unexpected inputs")
    pairs = manifest["declarations"]
    require(1 <= len(pairs) <= 32, "unbounded declaration list")
    names = [p[k] for p in pairs for k in ("name", "guard_name")]
    require(len(set(names)) == len(names) and all(re.fullmatch(NAME, x) for x in names), "bad or duplicate declaration")
    source = input_bytes("Source.lean", manifest["inputs"]["Source.lean"])
    guard = input_bytes("Guard.lean", manifest["inputs"]["Guard.lean"])
    source_policy(source, False)
    guard_code = source_policy(guard, True)
    require('"' not in guard_code, "guard string literals are not permitted")
    require(all(re.search(r"(?<![\w'.])" + re.escape("_root_." + p["name"]) + r"(?![\w'.])", guard_code) for p in pairs), "guard omits exact source reference")
    suffix = "\n".join("#print axioms _root_." + n for n in names) + "\n"
    assembled = source + b"\n" + guard + b"\n" + suffix.encode()
    OUT.mkdir(parents=True, exist_ok=True)
    for name, data in (("manifest.json", raw), ("Source.lean", source), ("Guard.lean", guard), ("Combined.lean", assembled), ("audit-suffix.lean", suffix.encode())):
        (OUT / name).write_bytes(data)
    write_json("inputs.json", {"head_sha": head, "source_sha256": digest(source), "guard_sha256": digest(guard), "assembled_sha256": digest(assembled), "expected_reports": names, "manifest_sha256": digest(raw)})


def environment(label):
    require(git(FC, "rev-parse", "HEAD") == FC_PIN, "formal-conjectures pin mismatch")
    require(not git(FC, "diff", "--name-only", "HEAD"), "modified dependency host")
    require((FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "toolchain pin mismatch")
    packages = json.loads((FC / "lake-manifest.json").read_bytes())["packages"]
    actual = {}
    for package in packages:
        path = FC / ".lake/packages" / package["name"]
        actual[package["name"]] = git(path, "rev-parse", "HEAD")
        require(actual[package["name"]] == package["rev"], "package revision mismatch")
        require(not git(path, "diff", "--name-only", "HEAD"), "modified package source")
    require(actual.get("mathlib") == MATHLIB_PIN, "Mathlib mismatch")
    versions = {tool: command([tool, "--version"], FC).strip() for tool in ("elan", "lake", "lean")}
    require("version 4.33.1," in versions["lean"] and LEAN_COMMIT in versions["lean"], "actual compiler mismatch")
    write_json("environment-" + label + ".json", {"versions": versions, "packages": actual, "formal_conjectures": FC_PIN})


def parse_reports(text, expected):
    matches = re.findall(r"^'([^'\r\n]+)'[ \t]+(?:depends on axioms:[ \t]*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$", text, re.M)
    require(len(matches) == len(expected) and {n for n, _ in matches} == set(expected), "missing, extra or duplicate axiom report")
    reports = {name: sorted(a.strip() for a in axioms.split(",") if a.strip()) for name, axioms in matches}
    require(all(set(a) <= ALLOWED for a in reports.values()), "unapproved transitive axiom")
    return reports


def check():
    inputs = json.loads((OUT / "inputs.json").read_bytes())
    assembled = (OUT / "Combined.lean").read_bytes()
    require(digest(assembled) == inputs["assembled_sha256"], "compiled source mismatch")
    args = ["lake", "env", "lean", str(OUT / "Combined.lean")]
    env = {k: os.environ[k] for k in ("PATH", "ELAN_HOME", "LEAN_NUM_THREADS", "LANG") if k in os.environ}
    with (OUT / "proof.log").open("wb") as log:
        process = subprocess.Popen(args, cwd=FC, env=env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=600)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            code = 124
    write_json("invocation.json", {"argv": args, "cwd": str(FC), "exit_code": code, "assembled_sha256": digest(assembled)})
    text = (OUT / "proof.log").read_text(errors="replace")
    print(text)
    require(code == 0, "Lean compilation failed")
    reports = parse_reports(text, inputs["expected_reports"])
    environment("after")
    require(digest((OUT / "Combined.lean").read_bytes()) == inputs["assembled_sha256"], "source changed during check")
    write_json("result.json", {"status": "kernel_checked", "scope": "named_graph_helper_declarations_and_explicit_guards", "official_checked": False, "catalog_acceptance": False, "parent_conjecture_closed": False, "worker_or_target_ownership_claimed": False, "source_sha256": inputs["source_sha256"], "guard_sha256": inputs["guard_sha256"], "head_sha": inputs["head_sha"], "axioms": reports, "exit_code": code, "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "finished_at": datetime.now(timezone.utc).isoformat()})


def finalize():
    OUT.mkdir(parents=True, exist_ok=True)
    if not (OUT / "result.json").exists():
        write_json("result.json", {"status": "not_verified", "official_checked": False, "catalog_acceptance": False, "parent_conjecture_closed": False})
    entries = [digest(p.read_bytes()) + "  " + p.name for p in sorted(OUT.iterdir()) if p.is_file() and p.name != "SHA256SUMS"]
    (OUT / "SHA256SUMS").write_text("\n".join(entries) + "\n")
    print((OUT / "result.json").read_text())


if __name__ == "__main__":
    operation = sys.argv[1]
    if operation == "prepare":
        prepare()
    elif operation == "environment":
        environment("before")
    elif operation == "check":
        check()
    elif operation == "finalize":
        finalize()
    else:
        raise ValueError("unknown fixed operation")
