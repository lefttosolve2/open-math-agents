"""Match the public submission status and desk exclusions to each open revision."""
import json
import os
import re
import sys
import time
from pathlib import Path


def write_flags(name, numbers):
    Path(name).write_text(json.dumps(dict.fromkeys(numbers, True)))


def matching_checks(path, heads):
    matched = set()
    for line in path.open():
        fields = line.rstrip("\n").split("\t")
        if len(fields) < 7:
            continue
        title = re.fullmatch(r"(?:check-proof|batch) #([0-9]+)", fields[6])
        if title and title[1] in heads and (not heads[title[1]] or fields[1] == heads[title[1]]):
            matched.add(title[1])
    return matched


def heads_without_merge_ref(path, heads):
    # The batch verdict poller already reads these refs from GitHub. Reuse
    # a fresh listing and require positive evidence for the exact head.
    matching_heads = set()
    with_merge_ref = set()
    try:
        with path.open() as listing:
            if time.time() - os.fstat(listing.fileno()).st_mtime > 600:
                return set()
            for line in listing:
                ref = re.fullmatch(r"([0-9a-f]{40})\trefs/pull/([0-9]+)/(head|merge)\n?", line)
                if not ref or ref[2] not in heads:
                    continue
                if ref[3] == "merge":
                    with_merge_ref.add(ref[2])
                elif ref[1] == heads[ref[2]]:
                    matching_heads.add(ref[2])
    except OSError:
        return set()
    return matching_heads - with_merge_ref


def write_reasons(root, heads, current):
    reasons = {}
    # Rows recovered at cold start precede this runner's decisions. A new decision wins.
    for name in ("reasons.recovered.jsonl", "reasons.jsonl"):
        try:
            with (root / name).open("rb") as journal:
                for line in journal:
                    try:
                        row = json.loads(line)
                    except (ValueError, UnicodeError):
                        continue  # A worker may still be appending the last line.
                    if not isinstance(row, dict) or type(row.get("pr")) is not int:
                        continue
                    number = str(row["pr"])
                    reason, head = row.get("reason"), row.get("head")
                    if number not in heads or not isinstance(reason, str) or not reason:
                        continue
                    if head and head == heads[number] and number in current:
                        reasons[number] = {"reason": reason, "reasonHead": head}
                    elif name == "reasons.jsonl" and head is None and heads[number] is None:
                        # Both came from the legacy format. Display the text without persisting a binding.
                        reasons[number] = {"reason": reason}
        except OSError:
            continue  # Feedback is optional. The live queue and desk still publish.
    Path("st_reasons.json").write_text(json.dumps(reasons))


def publish_flags(root, listing):
    heads = {}
    for line in listing.open():
        row = json.loads(line)
        # Stored rows from before the index included the head retain their previous status
        # until the next update or periodic complete census refreshes them.
        head = row.get("head")
        if head is not None and not re.fullmatch(r"[0-9a-f]{40}", head):
            raise ValueError("invalid submitted head")
        heads[str(row["number"])] = head
    rejected_file = root / "rejected.txt"
    rejected = set(rejected_file.read_text().splitlines()) & heads.keys() if rejected_file.exists() else set()
    previous, current = set(), set()
    with os.scandir(root / "done") as receipts:
        for receipt in receipts:
            match = re.fullmatch(r"pr\.([0-9]+)\.([0-9a-f]{40})", receipt.name)
            if match and match[1] in rejected and heads[match[1]]:
                if heads[match[1]] == match[2]:
                    current.add(match[1])
                else:
                    previous.add(match[1])
    # A historical refusal accompanied by a receipt only for an older revision
    # cannot free the current target or tell the contributor to fix it again.
    write_flags("st_rejected.json", rejected - (previous - current))
    write_reasons(root, heads, current)
    write_flags("st_checking.json", matching_checks(root / "prev_inprog.tsv", heads))
    write_flags("st_verdict.json", matching_checks(root / "queue.tsv", heads))
    write_flags("st_awaiting_merge.json", heads_without_merge_ref(root / "batchv/refs.txt", heads))


if __name__ == "__main__":
    publish_flags(Path(sys.argv[1]), Path(sys.argv[2]))
