#!/usr/bin/env python3
"""Add the open problems posed by professors to data/extra2.json, one catalogue source per batch.

Batches: data/sources/professors.json (open problems a professor stated in a public paper, arXiv) and
data/sources/talks.json (open problems a speaker stated in a recorded seminar talk, with the talk link, the time in the
talk and the paper behind it). Each entry is quoted from its source, with the professor and the university;
data/universities.json maps each id to its university with "direct": true. The entries go in as open problems without a
Lean statement yet. Running it again replaces each batch's rows.

Usage: python3 -I scripts/ingest_professors.py
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
EXTRA2 = os.path.join(HERE, "..", "data", "extra2.json")
BATCHES = [
    ("professors.json", "Problems posed by professors (not formalized)",
     "Statement quoted from the linked paper, which names the professor; open as stated in the paper, not re-checked against later work"),
    ("talks.json", "Problems from seminar talks (not formalized)",
     "Statement quoted from the linked talk and its paper; open as stated there, checked against arXiv and citing papers on the date of entry"),
]

doc = json.load(open(EXTRA2, encoding="utf-8"))
for file, source, license_ in BATCHES:
    if source not in doc["sources"]:
        doc["sources"].append(source)
    si = doc["sources"].index(source)
    ids = {r[0] for r in doc["rows"] if r[2] != si}
    new = []
    for p in json.load(open(os.path.join(HERE, "..", "data", "sources", file), encoding="utf-8")):
        if p["id"] in ids:
            raise SystemExit(f"{p['id']} is already in the catalogue")
        new.append([p["id"], p["title"], si, p["fields"], p["statement"], p["ref"], [p["professor"]], 40, 70, [p["year"]], p["area"], 0])
    before = doc["meta"]["counts"].get(source, 0)
    doc["rows"] = [r for r in doc["rows"] if r[2] != si] + new
    doc["licenses"][source] = license_
    doc["meta"]["counts"][source] = len(new)
    doc["meta"]["total"] = doc["meta"].get("total", 0) - before + len(new)
    print(f"{len(new)} problems from {file} -> data/extra2.json")
json.dump(doc, open(EXTRA2, "w", encoding="utf-8"), ensure_ascii=False, separators=(",", ":"))
print(f"{len(doc['rows'])} rows")
