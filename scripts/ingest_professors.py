#!/usr/bin/env python3
"""Add the open problems posed by professors (data/sources/professors.json) to data/extra2.json.

Each entry is an open problem a professor stated in a public paper (arXiv), quoted from it, with the professor and the
university; data/universities.json maps each id to its university with "direct": true. The entries go in as open
problems without a Lean statement yet, under one source. Running it again replaces that source's rows.

Usage: python3 -I scripts/ingest_professors.py
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "data", "sources", "professors.json")
EXTRA2 = os.path.join(HERE, "..", "data", "extra2.json")
SOURCE = "Problems posed by professors (not formalized)"
LICENSE = "Statement quoted from the linked paper, which names the professor; open as stated in the paper, not re-checked against later work"

doc = json.load(open(EXTRA2, encoding="utf-8"))
if SOURCE not in doc["sources"]:
    doc["sources"].append(SOURCE)
si = doc["sources"].index(SOURCE)
ids = {r[0] for r in doc["rows"] if r[2] != si}
new = []
for p in json.load(open(SRC, encoding="utf-8")):
    if p["id"] in ids:
        raise SystemExit(f"{p['id']} is already in the catalogue")
    new.append([p["id"], p["title"], si, p["fields"], p["statement"], p["ref"], [p["professor"]], 40, 70, [p["year"]], p["area"], 0])
before = doc["meta"]["counts"].get(SOURCE, 0)
doc["rows"] = [r for r in doc["rows"] if r[2] != si] + new
doc["licenses"][SOURCE] = LICENSE
doc["meta"]["counts"][SOURCE] = len(new)
doc["meta"]["total"] = doc["meta"].get("total", 0) - before + len(new)
json.dump(doc, open(EXTRA2, "w", encoding="utf-8"), ensure_ascii=False, separators=(",", ":"))
print(f"{len(new)} problems from professors -> data/extra2.json ({len(doc['rows'])} rows)")
