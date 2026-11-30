#!/usr/bin/env python3
"""Read-only hosted execution of the pinned, unchanged coordination.py CLI.

The trusted workflow supplies files fetched at the immutable event commit.
A proposal is data only: adoption requires a fresh external CAS and readback.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
import urllib.error
import urllib.request

REPOSITORY = "tharunekam/open-math-agents"
CONTROL_BRANCH = "research/math-fleet-control"
CONTROL_PATH = "research/math-fleet/CONTROL.json"
REQUEST_PATH = "research/math-fleet/hosted-coordinator/request.json"
SOURCE_COMMIT = "95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff"
SOURCE_PATH = "research/math-fleet/tools/coordination.py"
SOURCE_BLOB = "065eb9ba371c29a2939d478e430c22b78ea36a1b"
SOURCE_SHA256 = "d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0"
REF_ENDPOINT = "/git/ref/heads/" + CONTROL_BRANCH
API_ROOT = "https://api.github.com/repos/" + REPOSITORY


class PlannerError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise PlannerError(message)


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def decode_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result

    def nonfinite(_):
        raise PlannerError("nonfinite JSON number")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=nonfinite)


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec="microseconds").replace("+00:00", "Z")


def verified_source(raw):
    require(git_blob(raw) == SOURCE_BLOB and sha256(raw) == SOURCE_SHA256,
            "original coordinator integrity mismatch")
    raw.decode("utf-8")
    return raw


def parse_request(raw, expected_blob):
    require(re.fullmatch(r"[0-9a-f]{40}", expected_blob) is not None, "invalid request blob")
    require(git_blob(raw) == expected_blob, "request integrity mismatch")
    request = decode_json(raw)
    require(type(request) is dict and set(request) == {"schema_version", "action"},
            "request requires only schema_version and action")
    require(type(request["schema_version"]) is int and request["schema_version"] == 1,
            "unsupported request schema")
    require(type(request["action"]) is dict, "action must be an object")
    require("now" not in request["action"], "caller-supplied now is forbidden")
    return request


class RefuseRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise PlannerError("GitHub redirect refused")


class GitHubReader:
    def __init__(self, token):
        require(isinstance(token, str) and bool(token), "read-only GH_TOKEN is required")
        self._token = token
        self._opener = urllib.request.build_opener(RefuseRedirect())

    def get(self, endpoint):
        content_pattern = r"/contents/" + re.escape(CONTROL_PATH) + r"\?ref=[0-9a-f]{40}"
        require(endpoint == REF_ENDPOINT or re.fullmatch(content_pattern, endpoint),
                "GitHub endpoint outside fixed read-only scope")
        req = urllib.request.Request(API_ROOT + endpoint, method="GET", headers={
            "Authorization": "Bearer " + self._token,
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "math-fleet-hosted-coordinator"})
        try:
            with self._opener.open(req, timeout=20) as response:
                raw = response.read(2_000_001)
            require(len(raw) <= 2_000_000, "GitHub response too large")
            return decode_json(raw)
        except urllib.error.HTTPError as exc:
            raise PlannerError("GitHub GET failed with HTTP " + str(exc.code)) from None
        except urllib.error.URLError:
            raise PlannerError("GitHub GET transport failure") from None


def control_head(reader):
    ref = reader.get(REF_ENDPOINT)
    require(type(ref) is dict, "invalid control ref response")
    require(ref.get("ref") == "refs/heads/" + CONTROL_BRANCH, "unexpected control ref")
    obj = ref.get("object", {})
    head = obj.get("sha", "")
    require(obj.get("type") == "commit" and re.fullmatch(r"[0-9a-f]{40}", head),
            "invalid control commit")
    return head


def read_control(reader):
    head = control_head(reader)
    file = reader.get("/contents/" + CONTROL_PATH + "?ref=" + head)
    require(type(file) is dict and file.get("type") == "file" and file.get("path") == CONTROL_PATH
            and file.get("encoding") == "base64" and isinstance(file.get("content"), str)
            and isinstance(file.get("sha"), str), "unexpected CONTROL response")
    raw = base64.b64decode("".join(file["content"].split()), validate=True)
    require(git_blob(raw) == file.get("sha"), "CONTROL integrity mismatch")
    decode_json(raw)
    return head, file["sha"], raw


def run_original(source, control, action, head, blob):
    verified_source(source)
    require(git_blob(control) == blob, "CONTROL integrity mismatch")
    with tempfile.TemporaryDirectory(prefix="math-fleet-plan-") as directory:
        root = Path(directory)
        program, state, action_file = (root / name for name in ("coordination.py", "CONTROL.json", "action.json"))
        program.write_bytes(source)
        state.write_bytes(control)
        action_file.write_text(json.dumps(action, ensure_ascii=False, allow_nan=False) + "\n", encoding="utf-8")
        codes = {}
        for command in ("plan", "verify-proposal"):
            output = root / (command + ".json")
            option, input_file = ("--action", action_file) if command == "plan" else ("--proposal", root / "plan.json")
            argv = [sys.executable, "-I", str(program), command, "--state", str(state),
                    "--blob-sha", blob, "--head-sha", head, option, str(input_file), "--output", str(output)]
            try:
                process = subprocess.run(argv, capture_output=True, timeout=20, cwd=root,
                                         env={"PATH": os.defpath, "LANG": "C.UTF-8"})
            except subprocess.TimeoutExpired:
                raise PlannerError("original coordinator timed out") from None
            codes[command] = process.returncode
            if process.returncode:
                try:
                    reason = decode_json(process.stderr).get("error", "request rejected")
                except (ValueError, UnicodeError):
                    reason = "request rejected"
                raise PlannerError("original coordinator rejected request: " + str(reason)[:400])
            require(not process.stdout and not process.stderr, "unexpected coordinator process output")
        proposal = decode_json((root / "plan.json").read_bytes())
        verification = decode_json((root / "verify-proposal.json").read_bytes())
    require(proposal.get("remote_write_performed") is False, "unexpected proposal write claim")
    require(verification == {"valid_for_snapshot": True, "remote_write_performed": False,
                             "requires_remote_cas_and_readback": True}, "proposal verification failed")
    return proposal, verification, codes


def build_receipt(request_raw, request_commit, request_blob, source, reader):
    require(re.fullmatch(r"[0-9a-f]{40}", request_commit), "invalid request commit")
    request = parse_request(request_raw, request_blob)
    verified_source(source)
    head, blob, control = read_control(reader)
    generated = utc_now()
    action = dict(request["action"], now=generated)
    proposal, verification, codes = run_original(source, control, action, head, blob)
    require(control_head(reader) == head, "CONTROL head changed during planning; re-plan")
    return {
        "schema_version": 1, "kind": "math_fleet_coordination_plan",
        "repository": REPOSITORY, "control_branch": CONTROL_BRANCH,
        "generated_at": generated, "completed_at": utc_now(),
        "request": {"commit": request_commit, "path": REQUEST_PATH, "blob_sha": request_blob,
                    "sha256": sha256(request_raw), "text": request_raw.decode("utf-8")},
        "coordinator": {"commit": SOURCE_COMMIT, "path": SOURCE_PATH, "blob_sha": SOURCE_BLOB,
                        "sha256": SOURCE_SHA256, "text": source.decode("utf-8")},
        "control": {"head_sha": head, "path": CONTROL_PATH, "blob_sha": blob,
                    "sha256": sha256(control), "text": control.decode("utf-8")},
        "action": action, "proposal": proposal, "verification": verification,
        "original_exit_codes": codes, "snapshot_still_current_at_completion": True,
        "remote_write_performed": False}


def emit_receipt(receipt):
    raw = json.dumps(receipt, ensure_ascii=False, allow_nan=False, separators=(",", ":")) + "\n"
    digest = sha256(raw.encode("utf-8"))
    chunks = [raw[i:i + 400] for i in range(0, len(raw), 400)]
    lines = []
    for index, chunk in enumerate(chunks):
        record = {"index": index, "count": len(chunks), "sha256": digest, "text": chunk}
        line = "MATHFLEET_COORDINATOR_RECEIPT " + json.dumps(record, ensure_ascii=False, separators=(",", ":"))
        require(len(line) <= 1024, "receipt frame exceeds limit")
        lines.append(line)
    for line in lines:
        print(line, flush=True)
    print("MATHFLEET_COORDINATOR_DONE " + json.dumps(
        {"count": len(chunks), "sha256": digest, "bytes": len(raw.encode("utf-8"))},
        separators=(",", ":")), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("request", "request-commit", "request-blob", "coordinator"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    try:
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "unexpected repository")
        require(os.environ.get("GITHUB_SHA") == args.request_commit, "request must match event SHA")
        require(os.environ.get("GITHUB_EVENT_NAME") == "push", "only push events are supported")
        receipt = build_receipt(Path(args.request).read_bytes(), args.request_commit, args.request_blob,
                                Path(args.coordinator).read_bytes(), GitHubReader(os.environ.get("GH_TOKEN")))
        emit_receipt(receipt)
        return 0
    except (ValueError, OSError, KeyError, TypeError, UnicodeError) as exc:
        print(json.dumps({"error": str(exc), "remote_write_performed": False}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
