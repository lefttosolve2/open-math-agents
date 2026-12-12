"""Capture public GitHub GET evidence for a declared set of PR files; Python 3.10+."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import re
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, urlopen

from repository_facts import _relative_path, _role

REPOSITORY = "lefttosolve2/open-math-agents"
BASE = f"https://api.github.com/repos/{REPOSITORY}/"

def fetch(endpoint):
    req = Request(BASE + endpoint, headers={"Accept": "application/vnd.github+json",
                                           "User-Agent": "LTS-readonly-attribution"})
    with urlopen(req, timeout=30) as reply:
        return json.load(reply)

def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def content(ref, path, allow_absent=False):
    if not isinstance(ref, str) or not re.fullmatch(r"[a-f0-9]{40}", ref):
        raise ValueError("A full Git commit is required.")
    try:
        item = fetch(f"contents/{quote(path,safe='/')}?ref={ref}")
    except HTTPError as exc:
        if allow_absent and exc.code == 404:
            return None, None
        raise
    if item.get("path") != path or item.get("type") != "file":
        raise ValueError("The provider returned an unexpected file or path.")
    encoded = item if item.get("encoding") == "base64" else fetch("git/blobs/" + item["sha"])
    if encoded.get("encoding") != "base64":
        raise ValueError("Source response lacks inspectable bytes.")
    raw = base64.b64decode(encoded["content"])
    if blob_id(raw) != item["sha"]:
        raise ValueError("Downloaded bytes disagree with the provider's Git blob.")
    return {"path": item["path"], "sha": item["sha"]}, raw

def capture_one(item, directory):
    number, path = item["pr_number"], item["path"]
    if type(number) is not int or number < 1 or not _relative_path(path) or not _role(path):
        raise ValueError("Select an exact Lean statement or proof path and a positive PR number.")
    pr = fetch(f"pulls/{number}")
    if not pr["merged_at"]:
        raise ValueError(f"PR {number} is open or closed without merge; live collection currently supports merged examples.")
    head, merge = pr["head"]["sha"], pr["merge_commit_sha"]
    git = fetch("git/commits/" + merge)
    if git["sha"] != merge:
        raise ValueError("Git commit response mismatch.")
    parents = [p["sha"] for p in git["parents"]]
    submitted, _ = content(head, path)
    landed, raw = content(merge, path)
    first, _ = content(parents[0], path, allow_absent=True)
    (directory / (landed["sha"] + ".lean")).write_bytes(raw)
    check = None
    if item.get("checker_run_id") is not None:
        run_id = item["checker_run_id"]
        if type(run_id) is not int or run_id < 1:
            raise ValueError("Invalid checker run ID.")
        run = fetch(f"actions/runs/{run_id}")
        task = re.fullmatch(r"check-proof #(\d+)", run['name'] or "")
        check = {"run_id":run["id"], "name":run["name"],"head":run["head_sha"],"status":run["status"],
                 "conclusion":run["conclusion"],"url":run["html_url"],"task_pr":int(task[1]) if task else None}
    return {
        "repository":REPOSITORY,
        "pr":{"number":pr["number"],"url":pr["html_url"],"head":head,"merge":merge,
              "filer_login":pr["user"]["login"],"filer_account_id":pr["user"]["id"],
              "merged_at":pr["merged_at"],"body":pr["body"] or ""},
        "git":{"parents":parents,"head":submitted,"merge":landed,"first_parent":first},
        "check":check,
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selection", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    selection = json.loads(args.selection.read_text(encoding="utf-8"))
    if selection.get("repository", REPOSITORY) != REPOSITORY:
        raise SystemExit("Unsupported capture repository.")
    dest = args.destination
    dest.mkdir(parents=True, exist_ok=True)
    sources = dest/"sources"
    sources.mkdir(exist_ok=True)
    observations = {key:capture_one(item, sources) for key,item in selection["records"].items()}
    (dest/"selection.json").write_text(json.dumps(selection,indent=2)+"\n")
    (dest/"provider.json").write_text(json.dumps(observations,indent=2)+"\n")
if __name__ == "__main__":
    main()
