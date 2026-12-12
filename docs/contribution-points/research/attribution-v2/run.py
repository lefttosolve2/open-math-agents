"""Summarize repository facts and documented acknowledgments; no accounting writes."""
import argparse
import json
from pathlib import Path
import re
from urllib.parse import quote
from urllib.request import Request, urlopen

from acknowledgments import find_acknowledgments
from capture import blob_id, REPOSITORY
from repository_facts import inspect_record, _relative_path

SCHEMA = "lts-attribution-evidence-v2.0"

def as_dict(value):
    return value if isinstance(value,dict) else {}

def to_record(repository, selected, observation):
    """The provider (or captured snapshot) is the trust boundary. Duplicate fields cross-check bindings only."""
    p = as_dict(observation.get("pr"))
    g = as_dict(observation.get("git"))
    c = as_dict(observation.get("check"))
    head, merge = as_dict(g.get("head")), as_dict(g.get("merge"))
    parent = g.get("first_parent")
    path = selected.get("path")
    number = selected.get("pr_number")
    change = "unknown"
    if "first_parent" in g and merge.get("path")==path:
        if parent is None:
            change = "added"
        elif isinstance(parent,dict) and parent.get("path")==path and parent.get("sha"):
            change = "unchanged" if parent["sha"]==merge.get("sha") else "modified"
    url = f"https://github.com/{repository}/blob/{p.get('merge')}/{quote(path, safe='/')}" if _relative_path(path) else ""
    record = {
        "repository":repository, "pr_number":number,"pr_url":f"https://github.com/{repository}/pull/{number}",
        "path":path,"pr_head":p.get("head"),"merge_commit":p.get("merge"),"pr_head_path":head.get("path"),
        "merge_path":merge.get("path"),"merge_parents":g.get("parents"),"change_at_merge":change,
        "head_blob":head.get("sha"), "merge_blob":merge.get("sha"),"file_url":url,
        "public_merged_at":p.get("merged_at"),"submitter":p.get("filer_login"),"account_id":p.get("filer_account_id"),
        "pr_body":p.get("body") or "", "captured_pr":p, "captured_check":c,
        "checker_head":c.get("head"),"checker_url":c.get("url"),"checker_result":c.get("conclusion"),
    }
    # Prune check evidence attached to a different run than the one the operator selected.
    if selected.get("checker_run_id")!=c.get("run_id"):
        record["captured_check"] = {}
    if g.get("changed_paths") is not None:
        record["known_paths_at_change"] = g["changed_paths"]
    return record

def load_sources(record, directory, fetch_missing):
    sha = record["merge_blob"]
    if not isinstance(sha,str) or not re.fullmatch(r"[0-9a-f]{40}",sha):
        return None
    path = directory/"sources"/(sha+".lean")
    if path.exists():
        return path.read_bytes()
    if not fetch_missing:
        return None
    commit=record["merge_commit"]
    source_path=record["merge_path"]
    if not isinstance(commit,str) or not re.fullmatch(r"[0-9a-f]{40}",commit) or not _relative_path(source_path):
        return None
    url=f"https://raw.githubusercontent.com/{REPOSITORY}/{commit}/{quote(source_path,safe='/')}"
    req=Request(url,headers={"User-Agent":"LTS-readonly-attribution"})
    with urlopen(req,timeout=30) as reply:
        data=reply.read()
    if blob_id(data)!=sha:
        raise ValueError(f"Source bytes differ from archived merge blob {sha}.")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return data

def evaluate(selection, observations, source_reader):
    repo=selection.get("repository",REPOSITORY)
    if repo!=REPOSITORY:
        raise ValueError("Unsupported repository for this evidence reader.")
    records, facts, texts = {}, {}, {}
    for key, selected in selection["records"].items():
        observation=as_dict(observations.get(key))
        if observation.get("repository") != repo:
            observation={}
        record=to_record(repo,selected,observation)
        source=source_reader(record)
        facts[key]=inspect_record(record,source)
        records[key]=record
        if facts[key]["landing"]["status"]=="verified" and facts[key]["landing"]["source_bytes_verified"]:
            try:
                texts[key]=source.decode("utf-8")
            except UnicodeDecodeError:
                pass
    acknowledgments=find_acknowledgments(records,texts,facts)
    return {
        "schema":SCHEMA,"repository":repo,"artifacts":facts,"acknowledgments":acknowledgments,
        "scope":{
            "mathematical_containment":"not_assessed","original_mathematical_authorship":"undetermined",
            "earliest_eligible_receipt":"undetermined","valuation":None,"beneficiary_shares":None,
            "ledger_movements":0,
        },
    }

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case_directory",type=Path)
    parser.add_argument("--fetch-sources",action="store_true",help="Fetch missing immutable Lean sources from public GitHub.")
    args=parser.parse_args()
    read=lambda p: json.loads((args.case_directory/p).read_text(encoding="utf-8"))
    result=evaluate(read("selection.json"),read("provider.json"),
                    lambda r:load_sources(r,args.case_directory,args.fetch_sources))
    print(json.dumps(result,indent=2,sort_keys=True,ensure_ascii=False))

if __name__=="__main__":
    try:
        main()
    except (OSError,ValueError) as exc:
        raise SystemExit(str(exc))
