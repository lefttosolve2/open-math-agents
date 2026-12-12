#!/usr/bin/env python3
"""Check a community problem proposal (content/proposals/<id>.json).

Used by tools/proposal_vote.py (trusted, from main) and by anyone locally:
    python3 -I tools/proposal_check.py content/proposals/my-problem.json

A proposal is data only: it is never executed, rendered as HTML or compiled. The site shows its text through the
same KaTeX/markdown path as every other problem statement.
"""
import gzip
import json
import os
import re
import sys
import unicodedata

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")

FIELDS = {
    "Number Theory", "Combinatorics", "General Algebra", "Geometry", "Algebraic Geometry", "Probability",
    "Convex & Discrete Geometry", "Group Theory", "Approximation", "General Topology", "PDEs", "Manifolds",
    "Logic & Foundations", "Real Functions", "Dynamical Systems", "Quantum Theory", "Commutative Algebra",
    "Complex Analysis", "Functional Analysis", "Associative Rings", "Field Theory", "Linear Algebra",
    "Operator Theory", "Computer Science", "Special Functions", "Measure & Integration", "Harmonic Analysis",
    "Information & Communication", "Category Theory", "Sequences & Series", "Game Theory & Economics", "K-Theory",
    "Computational Complexity", "Differential Geometry", "Potential Theory", "Topological Groups", "Order & Lattices",
    "Calculus of Variations", "Graph Theory", "Analysis", "Algebraic Topology", "Representation Theory",
}
KEYS_REQUIRED = {"id", "title", "statement", "why_open", "references", "fields", "proposer"}
KEYS_OPTIONAL = {"authors", "year"}
ID_RE = re.compile(r"^[a-z0-9][a-z0-9-]{4,70}$")
URL_RE = re.compile(r"^https://[A-Za-z0-9.-]+\.[A-Za-z]{2,}(/[^\s<>\"'()\[\]`]*)?$")
LOGIN_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$")
# No raw HTML, no script-ish content: statements are markdown + TeX only.
BAD_RE = re.compile(r"<\s*/?\s*[a-zA-Z!]|javascript:|data:|\\(?:href|url|includegraphics|input|include|write|def|catcode)\b", re.I)
# In the title, statement and why_open, maths such as "$r<m$" is allowed (12 Dec: BAD_RE refused it as an HTML tag):
# the tag pattern is looked for only outside the maths that the site hands to KaTeX, found exactly as lib/render.ts
# does (renderTitle for the title; renderStatement, which also takes `code` out first, for the other two). The site
# escapes every "<" outside KaTeX, and KaTeX runs with trust: false, so this filter is a second line of defence; the
# links, javascript:/data: and TeX file commands are still refused everywhere, maths included.
# Control characters (C0 except tab, newline and carriage return; DEL; C1). lib/render.ts uses U+0000 to mark the
# maths and code it took out of a statement, so a U+0000 in the text could put a typeset piece somewhere else.
CONTROL_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]")
TAG_RE = re.compile(r"<\s*/?\s*[a-zA-Z!]", re.I)
REST_RE = re.compile(r"javascript:|data:|\\(?:href|url|includegraphics|input|include|write|def|catcode)\b", re.I)
STATEMENT_PARTS_RE = re.compile(r"\$\$([\s\S]+?)\$\$|\\\[([\s\S]+?)\\\]|\$([^$\n]+?)\$|`([^`\n]+)`")  # renderStatement
TITLE_MATH_RE = re.compile(r"\$\$([^$]+?)\$\$|\$([^$\n]+?)\$")  # renderTitle


def bad_text(v, title=False):
    """BAD_RE, except that a "<" inside maths the site typesets is not taken for an HTML tag."""
    if REST_RE.search(v):
        return True
    if title:
        outside = TITLE_MATH_RE.sub(" ", v)
    else:  # `code` is shown as text: it stays in, but its $ cannot open maths
        outside = STATEMENT_PARTS_RE.sub(lambda m: m.group(0) if m.group(4) is not None else " ", v)
    return bool(TAG_RE.search(outside))


def norm_title(t):
    t = unicodedata.normalize("NFKD", t).encode("ascii", "ignore").decode().lower()
    t = re.sub(r"\$[^$]*\$", " ", t)
    t = re.sub(r"\b(the|a|an|conjecture|problem|question|on|of|is|it|true|that)\b", " ", t)
    return re.sub(r"[^a-z0-9]+", "", t)


def _load(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


class Catalogue:
    """What is already listed (core, extra sources, MathOverflow, accepted proposals), read once. Reading the data
    files takes about 1.3 s; tools/proposal_vote.py used to read them again for every open proposal, so a pass under
    its 300 s limit reached only the ~100 oldest of ~650 (Dec 2026). known(skip_file) gives the same answer as reading
    the files again, as long as they did not change in between."""

    def __init__(self):
        ids, titles = set(), set()

        def add(i, t):
            ids.add(i)
            n = norm_title(t or "")
            if len(n) >= 8:
                titles.add(n)

        D = lambda f: _load(os.path.join(ROOT, "data", f))
        for p in D("catalog.json")["problems"]:
            add(p["id"], p.get("title"))
        for p in D("extra.json")["problems"]:
            add(p["id"], p.get("title"))
        for r in D("extra2.json")["rows"]:
            add(r[0], r[1])
        with gzip.open(os.path.join(ROOT, "data", "extra3.json.gz"), "rt", encoding="utf-8") as f:
            for r in json.load(f)["rows"]:
                add(f"mo-{r[0]}", r[1])
        self.base_ids, self.base_titles = frozenset(ids), frozenset(titles)
        self.proposals = []  # (file name, id, normalized title or None, merged this pass) per content/proposals/*.json
        pdir = os.path.join(ROOT, "content", "proposals")
        if os.path.isdir(pdir):
            for f in os.listdir(pdir):
                if f.endswith(".json"):
                    try:
                        p = _load(os.path.join(pdir, f))
                        self.proposals.append(self._entry(f, p.get("id", f[:-5]), p.get("title")))
                    except Exception:
                        pass
        self._rebuild()

    @staticmethod
    def _entry(f, i, t, merged=False):
        hash(i)  # an unusable id skips the file, as before (it failed in set.add)
        try:
            n = norm_title(t or "")
        except Exception:  # a title that is not text: the id still counts, as before (added before the title)
            n = ""
        return (f, i, n if len(n) >= 8 else None, merged)

    def _union(self, entries):
        return (self.base_ids | {e[1] for e in entries},
                self.base_titles | {e[2] for e in entries if e[2] is not None})

    def _rebuild(self):
        self._all = tuple(frozenset(s) for s in self._union(self.proposals))

    def add(self, filename, pid, title):
        """A proposal accepted since the files were read (merged during this pass), as content/proposals/<filename>.
        It is never left out by known(skip_file): another pull request adding the same file is a duplicate."""
        self.proposals.append(self._entry(filename, pid, title, merged=True))
        self._rebuild()

    def known(self, skip_file=None):
        """(ids, titles), leaving out content/proposals/<skip_file> as read from the checkout (the proposal being
        checked), but not a proposal merged during this pass (add()). Read-only sets."""
        keep = [e for e in self.proposals if e[0] != skip_file or e[3]]
        if len(keep) == len(self.proposals):
            return self._all
        return self._union(keep)


def known_catalogue(skip_file=None):
    """Ids and normalized titles already listed (core, extra sources, MathOverflow, accepted proposals)."""
    ids, titles = Catalogue().known(skip_file)
    return set(ids), set(titles)


def check(obj, filename, author=None, known=None):
    """Return a list of problems with the proposal (empty when it is acceptable for voting)."""
    errs = []
    if not isinstance(obj, dict):
        return ["the file must hold one JSON object"]
    keys = set(obj)
    if KEYS_REQUIRED - keys:
        errs.append("missing keys: " + ", ".join(sorted(KEYS_REQUIRED - keys)))
    if keys - KEYS_REQUIRED - KEYS_OPTIONAL:
        errs.append("unknown keys: " + ", ".join(sorted(keys - KEYS_REQUIRED - KEYS_OPTIONAL)))
    if errs:
        return errs
    pid = obj["id"]
    if not isinstance(pid, str) or not ID_RE.match(pid):
        errs.append("id: 5 to 71 characters, lowercase letters, digits and hyphens")
    elif filename != f"{pid}.json":
        errs.append(f"the file must be named content/proposals/{pid}.json")

    def text(k, lo, hi):
        v = obj[k]
        if not isinstance(v, str) or not (lo <= len(v.strip()) <= hi):
            errs.append(f"{k}: text of {lo} to {hi} characters")
            return ""
        if bad_text(v, title=k == "title"):
            errs.append(f"{k}: no HTML, links or TeX file commands; use markdown and math only")
        if CONTROL_RE.search(v):
            errs.append(f"{k}: no control characters (only tab and line breaks)")
        return v

    title = text("title", 8, 160)
    text("statement", 80, 8000)
    text("why_open", 40, 3000)
    refs = obj["references"]
    if not isinstance(refs, list) or not (1 <= len(refs) <= 10) or not all(isinstance(u, str) and URL_RE.match(u) and len(u) <= 400 for u in refs):
        errs.append("references: 1 to 10 https links (the paper, survey or forum post where the problem is stated as open)")
    fields = obj["fields"]
    if not isinstance(fields, list) or not (1 <= len(fields) <= 3) or not all(f in FIELDS for f in fields):
        errs.append("fields: 1 to 3 of " + ", ".join(sorted(FIELDS)))
    prop = obj["proposer"]
    if not isinstance(prop, str) or not LOGIN_RE.match(prop):
        errs.append("proposer: your GitHub login")
    elif author is not None and prop.lower() != author.lower():
        errs.append(f"proposer must be the pull request's author (@{author})")
    if "authors" in obj and (not isinstance(obj["authors"], list) or len(obj["authors"]) > 10 or not all(isinstance(a, str) and 1 <= len(a) <= 80 and not BAD_RE.search(a) and not CONTROL_RE.search(a) for a in obj["authors"])):
        errs.append("authors: up to 10 names of the people who posed the problem")
    if "year" in obj and (not isinstance(obj["year"], int) or not (1600 <= obj["year"] <= 2100)):
        errs.append("year: the year the problem was posed")
    if known and not errs:
        ids, titles = known
        if pid in ids:
            errs.append(f"id {pid} is already used")
        if norm_title(title) in titles:
            errs.append("a problem with the same title is already listed; search the site first")
    return errs


def main(paths):
    bad = 0
    for p in paths:
        name = os.path.basename(p)
        known = known_catalogue(skip_file=name)
        try:
            obj = json.load(open(p, encoding="utf-8"))
        except Exception as e:
            print(f"{p}: not valid JSON ({e})")
            bad += 1
            continue
        errs = check(obj, name, None, known)
        print(f"{p}: " + ("OK" if not errs else "\n  - " + "\n  - ".join(errs)))
        bad += bool(errs)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
