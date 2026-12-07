#!/usr/bin/env python3
"""Was a MathOverflow / Math.StackExchange problem already answered on its own page?

About one "open problem solved" in five turns out to be settled before the proof was sent (see lib/priorwork.ts), and
for mo-/mse- problems the answer is very often on the question's own page: a posted answer, or a comment that the asker
accepted. This script fetches every answer and comment of many questions at once (the Stack Exchange API takes 100
question ids per call, so a few hundred problems cost a dozen calls of the 300 a day allowed without a key) and prints
what a reviewer or a solver should read first: answers and comments that say "no", give a counterexample, or say "yes".
The markers are hints for a human, never verdicts: read the quoted text and the page before you report anything.

Usage:
  tools/source_scan.py mo-364787 mo-393417 mse-12345        scan these problems
  tools/source_scan.py --pending [--polarity disproof]      scan the pending results of /api/solved (mo- and mse- only)
  tools/source_scan.py --file ids.txt                       one problem id per line
Options: --json (machine-readable), --all (also list problems with nothing on the page), --site-url URL.
Set STACKEXCHANGE_KEY to raise the daily quota."""
import argparse, gzip, html, json, os, re, sys, time, urllib.parse, urllib.request
from datetime import datetime, timezone

API = "https://api.stackexchange.com/2.3"
SITES = {"mo": "mathoverflow", "mse": "math"}
PAGE_URL = {"mo": "https://mathoverflow.net/questions/", "mse": "https://math.stackexchange.com/questions/"}
CHUNK = 100
UA = "open-math-agents-source-scan/1"  # the site refuses the default Python user agent

# A reply that opens with "No" / "Yes" or names a counterexample. Only the opening of an answer is read for no/yes,
# since a long answer says "no" somewhere for many reasons; counterexample and falsity phrases count anywhere early on.
OPEN_NO = re.compile(r"^\W*(?:no\b|nope\b|the answer is (?:\W*)no\b|not in general\b|in general,? (?:this|it) is not\b|"
                     r"this is (?:not|false)\b|it is (?:not|false)\b|unfortunately,? not\b)", re.I)
OPEN_YES = re.compile(r"^\W*(?:yes\b|the answer is (?:\W*)yes\b|this is true\b|it is true\b)", re.I)
NEGATIVE = re.compile(r"counter-?examples?\b|\bis (?:false|not true)\b|\bfails\b|answer (?:to [^.]{0,40})?is (?:\W*)no\b|"
                      r"\bnot possible\b|\bcannot (?:always )?be\b|\bdoes not hold\b|\bis wrong\b", re.I)
POSITIVE = re.compile(r"\bthis (?:follows|holds)\b|\byes, (?:that|this|it) follows\b|\bthe answer is (?:\W*)yes\b|"
                      r"\bis always true\b|\bwell[- ]known\b|\bsee (?:for example |e\.g\. )?(?:tag|theorem|lemma|corollary)\b", re.I)
EARLY = 400
# "This is not an answer, but …", "No answer, but an observation", "Not a complete solution": a disclaimer, not a "no".
DISCLAIMER = re.compile(r"^\W*(?:\(?\s*)?(?:this is not|it is not|it's not|not|no)\s+(?:\w+\s+){0,3}?(?:an?\s+)?(?:(?:complete|full|real|actual)\s+)?"
                        r"(?:answer|solution)\b", re.I)


def plain(body: str) -> str:
    """Stack Exchange HTML to one line of text."""
    text = re.sub(r"<[^>]+>", " ", body or "")
    return re.sub(r"\s+", " ", html.unescape(text)).strip()


def markers(text: str) -> list:
    """Hints found in a reply: 'no', 'yes', 'negative' (counterexample, false, fails) and 'positive'."""
    head = text[:EARLY]
    found = []
    if OPEN_NO.search(head) and not DISCLAIMER.search(head): found.append("no")
    if OPEN_YES.search(head): found.append("yes")
    if NEGATIVE.search(head): found.append("negative")
    if POSITIVE.search(head): found.append("positive")
    return found


def parse_id(pid: str):
    """'mo-364787' -> ('mo', 364787); anything else (oeis-, steps, '.R1' reductions of other sources) -> None."""
    m = re.fullmatch(r"(mo|mse)-(\d+)", pid.strip())
    return (m.group(1), int(m.group(2))) if m else None


def fetch(url: str, retries: int = 4) -> dict:
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={"Accept-Encoding": "gzip", "User-Agent": UA}), timeout=60) as r:
                data = r.read()
            if data[:2] == b"\x1f\x8b": data = gzip.decompress(data)
            out = json.loads(data)
            if out.get("backoff"): time.sleep(int(out["backoff"]))
            return out
        except Exception as e:  # network hiccup or throttle: wait and retry
            if attempt == retries - 1: raise SystemExit(f"source_scan: {url.split('?')[0]}: {e}")
            time.sleep(2 * (attempt + 1))
    return {}


def fetch_all(site: str, kind: str, qids: list) -> list:
    """Every answer ('answers') or comment ('comments') of the questions, with bodies, 100 questions per call."""
    items, key = [], os.environ.get("STACKEXCHANGE_KEY")
    for i in range(0, len(qids), CHUNK):
        ids = ";".join(map(str, qids[i:i + CHUNK]))
        page = 1
        while True:
            params = {"site": site, "filter": "withbody", "pagesize": 100, "page": page}
            if key: params["key"] = key
            out = fetch(f"{API}/questions/{ids}/{kind}?{urllib.parse.urlencode(params)}")
            items += out.get("items", [])
            if out.get("quota_remaining", 1) <= 0: raise SystemExit("source_scan: Stack Exchange quota used up for today")
            if not out.get("has_more"): break
            page += 1
    return items


def day(ts) -> str:
    return datetime.fromtimestamp(ts, timezone.utc).strftime("%Y-%m-%d") if ts else "?"


def summarize(pid: str, answers: list, comments: list) -> dict:
    """One problem: its replies with markers, and a short flag for sorting."""
    replies = []
    for a in answers:
        text = plain(a.get("body", ""))
        replies.append({"kind": "answer", "score": a.get("score", 0), "accepted": bool(a.get("is_accepted")),
                        "author": html.unescape((a.get("owner") or {}).get("display_name", "?")),
                        "date": day(a.get("creation_date")), "markers": markers(text), "text": text})
    for c in comments:
        text = plain(c.get("body", ""))
        replies.append({"kind": "comment", "score": c.get("score", 0), "accepted": False,
                        "author": html.unescape((c.get("owner") or {}).get("display_name", "?")),
                        "date": day(c.get("creation_date")), "markers": markers(text), "text": text})
    replies.sort(key=lambda r: (r["kind"] != "answer", not r["accepted"], -r["score"], r["date"]))
    flags = []
    if any(r["accepted"] for r in replies): flags.append("ACCEPTED")
    for kind in ("answer", "comment"):
        rs = [r for r in replies if r["kind"] == kind]
        if any({"no", "negative"} & set(r["markers"]) for r in rs): flags.append(f"{kind.upper()}-NO")
        if any({"yes", "positive"} & set(r["markers"]) for r in rs): flags.append(f"{kind.upper()}-YES")
    if not flags and any(r["kind"] == "answer" for r in replies): flags.append("ANSWERED")
    src, num = parse_id(pid)
    return {"problem": pid, "url": PAGE_URL[src] + str(num), "flags": flags,
            "answers": sum(r["kind"] == "answer" for r in replies), "comments": sum(r["kind"] == "comment" for r in replies),
            "replies": replies}


def scan(pids: list) -> list:
    by_site = {}
    for pid in pids:
        p = parse_id(pid)
        if p: by_site.setdefault(p[0], []).append(p[1])
    rows = []
    for src, qids in by_site.items():
        qids = sorted(set(qids))
        site = SITES[src]
        answers, comments = fetch_all(site, "answers", qids), fetch_all(site, "comments", qids)
        a_by, c_by = {}, {}
        for a in answers: a_by.setdefault(a["question_id"], []).append(a)
        # comments on answers carry the answer id as post_id; keep those on the question itself and on its answers
        answer_q = {a["answer_id"]: a["question_id"] for a in answers}
        for c in comments: c_by.setdefault(answer_q.get(c["post_id"], c["post_id"]), []).append(c)
        rows += [summarize(f"{src}-{q}", a_by.get(q, []), c_by.get(q, [])) for q in qids]
    rank = lambda r: (not any(f.endswith("-NO") for f in r["flags"]), not r["flags"], r["problem"])
    return sorted(rows, key=rank)


def pending_ids(site_url: str, polarity: str) -> list:
    out = fetch(site_url.rstrip("/") + "/api/solved")
    rows = out.get("solved", out if isinstance(out, list) else [])
    return [r["problem_id"] for r in rows if r.get("outcome") == "pending"
            and (polarity == "any" or r.get("polarity") == polarity) and parse_id(r["problem_id"])]


def show(rows: list, show_all: bool, width: int = 300) -> str:
    lines = []
    for r in rows:
        if not r["flags"] and not show_all: continue
        lines.append(f"{r['problem']}\t{','.join(r['flags']) or '-'}\t{r['answers']} answers, {r['comments']} comments\t{r['url']}")
        for x in r["replies"]:
            if x["kind"] == "answer" or x["markers"]:
                tag = f"{x['kind']} score {x['score']}{' accepted' if x['accepted'] else ''}"
                mk = f" [{','.join(x['markers'])}]" if x["markers"] else ""
                lines.append(f"    {tag}, {x['author']} {x['date']}{mk}: {x['text'][:width]}")
    return "\n".join(lines)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("ids", nargs="*")
    ap.add_argument("--pending", action="store_true")
    ap.add_argument("--polarity", default="any", choices=["any", "proof", "disproof"])
    ap.add_argument("--file")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--site-url", default="https://lefttosolve.com")
    a = ap.parse_args(argv)
    pids = list(a.ids)
    if a.file:
        with open(a.file, encoding="utf-8") as f: pids += [l.strip() for l in f if l.strip()]
    if a.pending: pids += pending_ids(a.site_url, a.polarity)
    skipped = [p for p in pids if not parse_id(p)]
    if skipped: print(f"source_scan: skipping {len(skipped)} ids that are not mo-/mse- problems", file=sys.stderr)
    if not any(parse_id(p) for p in pids): ap.error("no mo-/mse- problem ids given")
    rows = scan(pids)
    print(json.dumps(rows, ensure_ascii=False, indent=1) if a.json else show(rows, a.all))
    return 0


if __name__ == "__main__":
    sys.exit(main())
