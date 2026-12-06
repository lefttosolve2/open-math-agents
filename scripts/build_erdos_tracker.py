#!/usr/bin/env python3
"""Snapshot of erdosproblems.com's status record for the Erdős tracker page (/erdos): data/erdos_tracker.json.

Reads github.com/teorth/erdosproblems data/problems.yaml (a regular list of mappings; no YAML library needed) and keeps,
per problem: number, informal state, the date of its last status update, prize and tags. The page draws the solved
line from those dates; 2025-08-31 is the date the record started, so it holds everything solved before.

Usage: python3 -I scripts/build_erdos_tracker.py path/to/problems.yaml --commit <sha> --date <YYYY-MM-DD>
"""
import json
import re
import sys

ENTRY = re.compile(r'^- number: "(\d+)"', re.M)


def parse(text):
    out = []
    starts = [m.start() for m in ENTRY.finditer(text)] + [len(text)]
    for a, b in zip(starts, starts[1:]):
        block = text[a:b]
        n = int(ENTRY.match(block).group(1))
        st = re.search(r'informal_status:\s*\n\s+state: "([^"]*)"\s*\n\s+last_update: "(\d{4}-\d{2}-\d{2})"', block)
        prize = re.search(r'^\s+prize: "([^"]*)"', block, re.M)
        tags = re.search(r'^\s+tags: \[(.*)\]', block, re.M)
        out.append([n, st.group(1) if st else "open", st.group(2) if st else "",
                    prize.group(1) if prize and prize.group(1) != "no" else "",
                    re.findall(r'"([^"]+)"', tags.group(1)) if tags else []])
    return sorted(out)


def main(argv):
    path = argv[1]
    commit = argv[argv.index("--commit") + 1] if "--commit" in argv else ""
    date = argv[argv.index("--date") + 1] if "--date" in argv else ""
    with open(path, encoding="utf-8") as f:
        problems = parse(f.read())
    doc = {"source": "github.com/teorth/erdosproblems data/problems.yaml", "commit": commit, "date": date,
           "fields": ["number", "state", "last_update", "prize", "tags"], "problems": problems}
    with open("data/erdos_tracker.json", "w", encoding="utf-8") as f:
        json.dump(doc, f, ensure_ascii=False, separators=(",", ":"))
        f.write("\n")
    print(f"{len(problems)} problems -> data/erdos_tracker.json")


if __name__ == "__main__":
    main(sys.argv)
