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
        if not 0 <= time.time() - int(next(rows)) < 600:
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
        if fields[-1] == b"?":
            return list(range(shards))
        if fields[-1] == b"1":
            owners.add(owner)
    return sorted(owners)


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
    unresolved = classified = 0
    with (directory / "open.next").open("wb") as opened, (directory / "meta.next").open("wb") as meta:
        for fields, owner in assignments(source, shards):
            pr, merge, head, _, _, _, touches = fields
            opened.write(b" ".join((pr, head, merge)) + b"\n")
            if touches == b"?":
                unresolved += 1
                continue
            classified += 1
            if touches == b"1" and owner == shard:
                meta.write(b"\t".join(fields[1:]) + b"\n")
    if unresolved and not classified:
        raise ValueError("no confirmed routes yet")
    (directory / "open.next").replace(directory / "open.txt")
    (directory / "meta.next").replace(directory / "meta.tsv")


if __name__ == "__main__":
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
