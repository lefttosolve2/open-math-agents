"""Points as the site computes them (lib/points.ts), for records whose export carries none.

The export's own "points" value always wins: the site's database is the authority. Without it, a proof of a problem in
data/catalog.json or data/statements.json that has a difficulty gets points(); anything else gets None (the site
computes it when it credits)."""
import json
import math
import os
import re
from datetime import datetime, timezone

SCORING_V2_FROM = datetime(2026, 11, 29, 17, 0, tzinfo=timezone.utc)
VARIANT = re.compile(r"\.variants?\.")


def _round(x):
    return int(math.floor(x + 0.5))   # JavaScript Math.round for x >= 0


def points_v1(difficulty, kind):
    if kind == "unformalized":
        return 0
    base = max(1, _round(math.pow(difficulty, 1.5) / 10))
    return _round(base * 1.5) if kind == "open" else base


def utility_of(p, curated):
    own = curated.get(p["id"])
    if isinstance(own, (int, float)):
        return max(0, min(100, _round(own)))
    if VARIANT.search(p["id"]):
        parent = curated.get(VARIANT.split(p["id"])[0])
        if isinstance(parent, (int, float)):
            return max(0, min(100, _round(max(10, parent - 20))))
    u = p.get("fame") if p.get("fame") is not None else 40
    if p.get("prize"):
        u += 10
    if p.get("forumPosts"):
        u += min(10, 2 * math.log2(1 + p["forumPosts"]))
    if VARIANT.search(p["id"]):
        u = max(10, u - 15)
    return max(0, min(100, _round(u)))


def points_v2(p, curated):
    if p.get("kind") == "unformalized":
        return 0
    d = max(0, min(100, p.get("difficulty") or 0))
    u = utility_of(p, curated)
    base = ((0.65 * math.pow(d, 1.5) + 0.35 * math.pow(u, 1.5)) / 10) * (0.75 + (0.5 * u) / 100)
    pts = max(1, _round(base))
    return _round(pts * 1.5) if p.get("kind") == "open" else pts


def points(p, curated, at_iso):
    try:
        at = datetime.fromisoformat((at_iso or "").replace("Z", "+00:00"))
    except ValueError:
        at = datetime.now(timezone.utc)
    if at < SCORING_V2_FROM:
        return points_v1(p.get("difficulty") or 0, p.get("kind"))
    return points_v2(p, curated)


class Table:
    def __init__(self, site):
        self.problems, self.curated = {}, {}
        cat = os.path.join(site, "data", "catalog.json")
        if os.path.exists(cat):
            for p in json.load(open(cat, encoding="utf-8")).get("problems", []):
                self.problems[p["id"]] = p
        st = os.path.join(site, "data", "statements.json")
        if os.path.exists(st):
            obj = json.load(open(st, encoding="utf-8"))
            if isinstance(obj, dict):
                for k, v in obj.items():
                    if isinstance(v, dict) and "difficulty" in v:
                        self.problems.setdefault(k, dict(v, id=k))
        ut = os.path.join(site, "data", "utility.json")
        if os.path.exists(ut):
            self.curated = json.load(open(ut, encoding="utf-8"))

    def for_record(self, rec):
        if rec.get("points") is not None:
            return rec["points"], "export"
        path = rec.get("path", "")
        if not path.startswith("proofs/"):
            return None, "site"
        p = self.problems.get(path[len("proofs/"):-len(".lean")])
        if not p or p.get("difficulty") is None:
            return None, "site"
        return points(p, self.curated, rec.get("receivedAt")), "lib/points.ts"
