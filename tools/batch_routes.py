"""Reuse file routing derived from immutable merge commits in trusted shard artifacts."""

from pathlib import Path
import json
from datetime import datetime, timezone
import re
import sys
import time
import zlib


OID = re.compile(rb"[0-9a-f]{40}")
FILE = re.compile(rb"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")


def queued_passes(rows, repository):
    """The trusted merger owns these live results. A match can defer checking only."""
    for row in rows:
        fields = row.rstrip("\n").split("\t")
        if len(fields) not in (7, 8):
            continue
        run, head, attempt, url, _, conclusion, title = fields[:7]
        if conclusion != "success" or not re.fullmatch(r"[a-f0-9]{40}", head):
            continue
        runs = f"https://github.com/{repository}/actions/runs/"
        single = re.fullmatch(r"check-proof #([1-9][0-9]*)", title)
        if single and re.fullmatch(r"[1-9][0-9]*", run) and re.fullmatch(r"[1-9][0-9]*", attempt) and url == runs + run:
            yield single[1], head
        batch = re.fullmatch(r"batch #([1-9][0-9]*)", title)
        if batch and fields[7:] == ["batch"] and attempt == "3":
            pr = batch[1]
            if (re.fullmatch(rf"b{pr}-{head[:12]}(?:-r[0-9]+)?", run)
                    and re.fullmatch(re.escape(runs) + rf"[1-9][0-9]*#pr-{pr}-{head[:12]}", url)):
                yield pr, head


def routes(source, publishing, shard, shards):
    paths = {}
    for line in source:
        # The worker can be appending to meta.tsv while its artifact is made.
        if not line.endswith(b"\n"):
            continue
        fields = line[:-1].split(b"\t")
        if publishing:
            if len(fields) != 6 or fields[3] != b"1" or fields[5] != b"1":
                continue
            merge, head, path = fields[0], fields[1], fields[4]
        else:
            if len(fields) != 3:
                continue
            merge, head, path = fields
        if not (OID.fullmatch(merge) and OID.fullmatch(head) and FILE.fullmatch(path)):
            continue
        pair = merge, head
        if paths.setdefault(pair, path) != path:
            paths[pair] = None
    for (merge, head), path in paths.items():
        if path is None:
            continue
        owner = zlib.crc32(path) % shards
        if publishing and owner == shard:
            yield b"\t".join((merge, head, path)) + b"\n"
        elif not publishing and owner != shard:
            yield b"\t".join((merge, head)) + b"\n"


def assignments(source, shards):
    with source.open("rb") as rows:
        if not 0 <= time.time() - int(rows.readline()) < 600:
            raise ValueError("stale proof queue")
        for line in rows:
            fields = line.rstrip(b"\n").split(b"\t")
            if len(fields) != 7 or not line.endswith(b"\n"):
                raise ValueError("incomplete proof queue")
            pr, merge, head, when, count, path, touches = fields
            if not (pr.isdigit() and OID.fullmatch(merge) and OID.fullmatch(head)
                    and when.isdigit() and count.isdigit() and touches in (b"0", b"1", b"?")):
                raise ValueError("invalid proof queue row")
            key = path if count == b"1" else b"#" + pr
            yield fields, zlib.crc32(key) % shards


def active(source, shards):
    owners = set()
    for fields, owner in assignments(source, shards):
        if fields[-1] == b"1":
            owners.add(owner)
    return sorted(owners)


def plan(source, shards, limit):
    if limit and (not re.fullmatch(r"[1-9][0-9]?", limit) or int(limit) > shards):
        sys.exit(f"OMA_BATCH_PARALLELISM must be between 1 and {shards}")
    try:
        owners = active(source, shards)
    except (OSError, ValueError):
        # Without a fresh index, distribute local discovery over successive
        # half-hour waves. A single outage need not cause 64 cache restores.
        width = min(8, shards)
        first = int(time.time() // 1800) * width % shards
        owners = [(first + i) % shards for i in range(width)]
    print("shards=" + json.dumps(owners, separators=(",", ":")))
    print("parallelism=" + (limit or str(shards)))


def feedback(source, listing):
    # The contributor feed already reads PR creation times and labels. Reserve
    # the small write budget for submissions waiting at least 15 minutes.
    queue = {(int(f[0]), f[2].decode()) for f, _ in assignments(source, 1) if f[-1] == b"1"}
    finished = set(json.loads(Path("st_verdict.json").read_text())) | set(json.loads(Path("st_rejected.json").read_text()))
    cutoff = datetime.fromtimestamp(time.time() - 900, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    add, remove, pending = [], [], 0
    with listing.open(encoding="utf-8") as rows:
        for line in rows:
            pr = json.loads(line)
            number = pr["number"]
            waiting = (number, pr.get("head")) in queue and str(number) not in finished
            pending += waiting
            if waiting and pr.get("queueLabel") is False and (pr.get("updated_at") or pr["created_at"]) < cutoff:
                add.append(number)
            elif not waiting and pr.get("queueLabel") is True:
                remove.append(number)
    return {"queued": pending, "remove": remove[:4], "add": sorted(add)[:max(0, 4 - len(remove))]}


def assign(source, directory, shard, shards):
    # Input: PR number followed by describe()'s six tab-separated fields.
    # Keep the full list for receipt retention. Only this worker's metadata
    # enters pick(), which preserves filing order for competing proofs.
    with (
        (directory / "open.next").open("wb") as opened,
        (directory / "meta.next").open("wb") as meta,
        (directory / "assigned.next").open("wb") as assigned,
    ):
        for fields, owner in assignments(source, shards):
            pr, merge, head, _, _, _, touches = fields
            row = b" ".join((pr, head, merge)) + b"\n"
            opened.write(row)
            if touches == b"1" and owner == shard:
                assigned.write(row)
                meta.write(b"\t".join(fields[1:]) + b"\n")
    (directory / "open.next").replace(directory / "open.txt")
    (directory / "meta.next").replace(directory / "meta.tsv")
    (directory / "assigned.next").replace(directory / "assigned.txt")


if __name__ == "__main__":
    if sys.argv[1] == "plan":
        plan(Path(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
        sys.exit(0)
    if sys.argv[1] == "queued-passes":
        with Path(sys.argv[2]).open(encoding="utf-8") as rows:
            for pr, head in sorted(set(queued_passes(rows, sys.argv[3]))):
                print(pr, head, sep="\t")
        sys.exit(0)
    if sys.argv[1] == "feedback":
        print(json.dumps(feedback(Path(sys.argv[2]), Path(sys.argv[3]))))
        sys.exit(0)
    if sys.argv[1] == "active":
        print(json.dumps(active(Path(sys.argv[2]), int(sys.argv[3])), separators=(",", ":")))
        sys.exit(0)
    mode, source, target, shard, shards = sys.argv[1:]
    if not 0 <= int(shard) < int(shards):
        sys.exit(2)
    if mode == "assign":
        assign(Path(source), Path(target), int(shard), int(shards))
        sys.exit(0)
    if mode not in ("publish", "load"):
        sys.exit(2)
    target = Path(target)
    temporary = target.with_suffix(".tmp")
    with open(source, "rb") as records, temporary.open("wb") as out:
        out.writelines(routes(records, mode == "publish", int(shard), int(shards)))
    temporary.replace(target)
