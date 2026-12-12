"""Public GitHub filing, landing and checker facts from a sealed provider capture.

Rows describe one PR and must include the top-level repository name. The provider
adapter supplies captured_pr, captured_check and the independently read tree
paths. This module does not contact GitHub or infer mathematical authorship.
"""

from datetime import datetime
import hashlib
import re
from urllib.parse import quote


ROLE_DIRECTORIES = {"proofs": "proof", "statements": "statement"}
SHA = re.compile(r"[0-9a-f]{40}")
REPOSITORY = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*/[A-Za-z0-9_.-]+")
LOGIN = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*(?:\[bot\])?")
GITHUB = "https://github.com/"


def _positive_id(value):
    return type(value) is int and value > 0


def _matches(pattern, value):
    return isinstance(value, str) and pattern.fullmatch(value) is not None


def _relative_path(path):
    if not isinstance(path, str) or "\\" in path:
        return False
    return (all(part not in ("", ".", "..") for part in path.split("/"))
            and all(32 <= ord(ch) != 127 for ch in path)
            and all(not 0xD800 <= ord(ch) <= 0xDFFF for ch in path))


def _role(path):
    if _relative_path(path):
        prefix, _, filename = path.partition("/")
        if filename.endswith(".lean") and filename.rsplit("/", 1)[-1] != ".lean":
            return ROLE_DIRECTORIES.get(prefix)
    return None


def _timestamp(value):
    if not isinstance(value, str):
        return None
    try:
        instant = datetime.fromisoformat(value.removesuffix("Z") + "+00:00"
                                        if value.endswith("Z") else value)
        return instant if instant.utcoffset() is not None else None
    except (ValueError, OverflowError):
        return None


def _dict_or_empty(value):
    return value if isinstance(value, dict) else {}


def _reasons(checks):
    return [message for ok, message in checks if not ok]


def _pr_reference(record, pr):
    repo = record.get("repository")
    number = record.get("pr_number")
    valid_repo = _matches(REPOSITORY, repo) and repo.split("/")[1] not in (".", "..")
    url = f"{GITHUB}{repo}/pull/{number}" if valid_repo and _positive_id(number) else None
    valid = (url is not None and record.get("pr_url") == pr.get("url") == url
             and _positive_id(pr.get("number")) and number == pr["number"])
    return url if valid else None


def _filer(record, pr, pr_url):
    login, user_id = pr.get("filer_login"), pr.get("filer_account_id")
    reasons = _reasons([
        (pr_url, "The captured PR number or repository URL is missing or disagrees."),
        (_matches(LOGIN, login) and record.get("submitter") == login,
         "The captured PR filer login is missing or disagrees."),
        (_positive_id(user_id) and _positive_id(record.get("account_id"))
         and record["account_id"] == user_id,
         "The captured PR filer account ID is missing or disagrees."),
    ])
    return {
        "status": "unknown" if reasons else "verified",
        "login": None if reasons else login,
        "account_id": None if reasons else user_id,
        "url": pr_url,
        "reasons": reasons,
    }


def _source_status(source, head_blob):
    if source is None:
        return "missing"
    if not _matches(SHA, head_blob) or not isinstance(source, bytes):
        return "unknown"
    header = f"blob {len(source)}\0".encode("ascii")
    return "verified" if hashlib.sha1(header + source).hexdigest() == head_blob else "mismatch"


def _known_change_path(record, path):
    if "known_paths_at_change" not in record:
        return True
    paths = record["known_paths_at_change"]
    return (isinstance(paths, list) and all(_relative_path(item) for item in paths)
            and len(paths) == len(set(paths)) and path in paths)


def _landing(record, pr, pr_url, head_ok, source):
    path, head, merge = record.get("path"), record.get("pr_head"), record.get("merge_commit")
    blob = record.get("head_blob")
    role = _role(path)
    paths_match = bool(role) and record.get("pr_head_path") == record.get("merge_path") == path
    merge_ok = _matches(SHA, merge) and pr.get("merge") == merge
    parents = record.get("merge_parents")
    lineage_ok = (isinstance(parents, list) and len(parents) == 2
                  and all(_matches(SHA, item) for item in parents)
                  and parents[1] == head and len({*parents, merge}) == 3) if merge_ok else False
    merged_at = _timestamp(pr.get("merged_at"))
    change = record.get("change_at_merge")
    merge_url = head_url = None
    if pr_url and paths_match and merge_ok and head_ok:
        base_url = pr_url.rsplit("/pull/", 1)[0]
        suffix = quote(path, safe="/")
        merge_url = f"{base_url}/blob/{merge}/{suffix}"
        head_url = f"{base_url}/blob/{head}/{suffix}"
    source_status = _source_status(source, blob)
    reasons = _reasons([
        (pr_url, "The captured PR number or repository URL is missing or disagrees."),
        (head_ok, "The filed head does not match the captured PR head."),
        (merge_ok, "The merge commit does not match the captured PR merge."),
        (merged_at is not None and _timestamp(record.get("public_merged_at")) == merged_at,
         "The public merge timestamp is missing or disagrees."),
        (lineage_ok, "The recorded merge lacks the filed head as a distinct second parent."),
        (paths_match, "The submitted and merged tree paths must match one trusted Lean file."),
        (_known_change_path(record, path),
         "The changed-path inventory is malformed, contains duplicates or omits this path."),
        (change in ("added", "modified"), "The merge has no verified addition or modification of this file."),
        (_matches(SHA, blob) and record.get("merge_blob") == blob,
         "The two trees lack matching Git blob IDs for the file."),
        (merge_url is not None and record.get("file_url") == merge_url,
         "The archived file URL does not identify this exact merge and path."),
        (source_status in ("verified", "missing"),
         "The available source bytes could not be bound to the submitted Git blob."),
    ])
    verified = not reasons
    return {
        "status": "verified" if verified else "unknown",
        "role": role if verified else None,
        "path": path if verified else None,
        "head": head if verified else None,
        "merge": merge if verified else None,
        "blob": blob if verified else None,
        "change": change if verified else None,
        "head_url": head_url if verified else None,
        "merge_url": merge_url if verified else None,
        "source_bytes_verified": source_status == "verified",
        "source_status": source_status,
        "reasons": reasons,
    }


def _checker(record, check, pr_url, head_ok):
    if not check:
        return {"status": "unknown", "name": None, "conclusion": None, "url": None,
                "reasons": ["No checker run was captured."]}
    number, name, run_id = record.get("pr_number"), check.get("name"), check.get("run_id")
    conclusion = check.get("conclusion")
    expected = f"check-proof #{number}"
    permitted = record.get("trusted_checker_names", [expected])
    valid_name = name == expected and isinstance(permitted, list) and name in permitted
    run_url = (pr_url.rsplit("/pull/", 1)[0] + f"/actions/runs/{run_id}"
               if pr_url and _positive_id(run_id) else None)
    reasons = _reasons([
        (pr_url, "The captured PR number or repository URL is missing or disagrees."),
        (head_ok and record["pr_head"] == record.get("checker_head") == check.get("head"),
         "The checker run is not bound to the filed PR head."),
        (_positive_id(check.get("task_pr")) and check["task_pr"] == number and valid_name,
         "The captured run is not the configured checker for this PR."),
        (run_url is not None and check.get("url") == record.get("checker_url") == run_url,
         "The checker run ID or repository URL is missing or disagrees."),
        (check.get("status") == "completed", "The captured checker did not reach completed status."),
        (conclusion in ("success", "failure") and record.get("checker_result") == conclusion,
         "The run lacks a corroborated, explicit success or failure conclusion."),
    ])
    return {
        "status": "unknown" if reasons else conclusion,
        "name": None if reasons else name,
        "conclusion": conclusion if isinstance(conclusion, str) else None,
        "url": run_url if check.get("url") == record.get("checker_url") == run_url else None,
        "reasons": reasons,
    }


def inspect_record(record: dict, source: bytes | None) -> dict:
    """Evaluate one archived PR without consulting case labels, filenames on disk or semantics."""
    pr = _dict_or_empty(record.get("captured_pr"))
    check = _dict_or_empty(record.get("captured_check"))
    pr_url = _pr_reference(record, pr)
    head_ok = _matches(SHA, record.get("pr_head")) and pr.get("head") == record.get("pr_head")
    filer = _filer(record, pr, pr_url)
    landing = _landing(record, pr, pr_url, head_ok, source)
    checker = _checker(record, check, pr_url, head_ok)
    return {
        "filer": filer, "landing": landing, "checker": checker,
        "unresolved_questions": list(dict.fromkeys(filer["reasons"] + landing["reasons"] + checker["reasons"])),
    }
