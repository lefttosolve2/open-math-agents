#!/usr/bin/env python3
"""Community vote on problem proposals. Trusted stage: run from main by .github/workflows/proposals.yml.

It never checks out or runs pull request code: it reads the proposed file through the GitHub API (as a blob) and
validates it with tools/proposal_check.py from main.

A pull request titled "Problem proposal: ..." that adds exactly one file content/proposals/<id>.json is merged when
  - the file passes tools/proposal_check.py (schema, no HTML, not already listed, proposer = author);
  - at least APPROVALS reviewers approved the current head commit, each one qualified to vote (qualifies(), the same
    rule for tools/review_vote.py) and not the author;
  - no reviewer qualified to object (qualifies(login, strict=False)) has a latest review that requests changes (an
    objection blocks until it is withdrawn or answered);
  - the pull request has been open at least MIN_OPEN_HOURS (time for objections);
  - it is not a draft and has no "proposal-hold" label (the maintainer's veto).
Each run updates one status comment on the pull request with the tally.

Who may approve or confirm (qualifies(login), strict). A user account, not a bot, that is one of
  - listed in .github/trusted-reviewers (one login per line, kept by the maintainers: reviewers such as mathematicians
    who check results without submitting proofs);
  - a maintainer (write access), with an account at least MIN_ACCOUNT_DAYS old;
  - an established contributor: account at least MIN_ACCOUNT_DAYS old, with pull requests merged here on at least
    MIN_MERGED_DAYS different days (UTC), the first of them at least MIN_FIRST_MERGE_DAYS ago.
Who may object (qualifies(login, strict=False)): the same, except that one merged pull request here is enough for a
contributor (the rule before 1 Dec). A stricter rule must never make it easier to record or merge something over an
objection, and a fake objector can only delay an item, which a maintainer can still decide.
Why more than "one merged pull request" for a confirmation (1 Dec): with about 83k pull requests merged by automation,
one merged proof costs minutes, so one person could fill many old accounts with one merge each and outvote everyone (a
Sybil attack). Merges spread over several days, the first some days back, make each extra voter cost planning across
days instead of minutes. Anyone else a maintainer trusts goes in .github/trusted-reviewers.
The defaults (MIN_MERGED_DAYS 2, MIN_FIRST_MERGE_DAYS 3) fit a repository whose first merge was on 26 Nov 2026: higher
values would leave no contributor able to confirm or approve, and freeze the community vote. Raise them (for example
to 3 and 30) once the repository has merged for a few months and the regular reviewers meet the higher values: check
the "Not counted" lines of the open tallies first, or list those reviewers in .github/trusted-reviewers.

Env: GH_TOKEN, REPO (owner/name). Optional: DRY_RUN=1 (report only), APPROVALS, MIN_ACCOUNT_DAYS (60),
MIN_MERGED_DAYS (2), MIN_FIRST_MERGE_DAYS (3), MIN_OPEN_HOURS, PROPOSAL_VOTE_STATE, MAX_SECONDS, MAX_WRITES (40),
WRITE_GAP (2.0). In the merger (tools/merger_loop.sh exports MERGER_V2=1 and OMA_TOKEN_FILE=$ROOT/.app_token, and runs
this under `timeout 300`) the defaults are MAX_SECONDS 270 and PROPOSAL_VOTE_STATE $ROOT/proposal_vote_state.json;
elsewhere (proposals.yml) 0 (no limit) and none.

Coverage (12 Dec): the merger runs a pass every 30 minutes under `timeout 300`, and ~650 proposals were open; every pass
started again from the oldest, so the ~550 newest were never counted. A pass now reads the catalogue once, and takes
the pull requests in this order: never counted (no label from this script yet, none in the state file); changed since
their last count (updated by someone else after it, or their MIN_OPEN_HOURS window opened since), least recently
counted first; counted before the state file knew them; then the least recently counted (PROPOSAL_VOTE_STATE, a JSON
file of pull request -> last count, kept between passes; written after each pull request, so a pass cut by its time
limit keeps its progress; an entry is dropped only when the pull request is seen closed or a complete listing no longer
has it, never because a search page failed). MAX_SECONDS (0 = none) stops the pass in time to dispatch the deploy.
MAX_WRITES caps the label, comment, merge and dispatch calls of one pass (0 = none), spaced by WRITE_GAP seconds
(40 per 30-minute pass: at most 80 an hour; GitHub allows about 500 content-creating requests an hour per token, shared
with tools/review_vote.py). A pass starts a pull request only with writes enough to finish it (PR_WRITES) plus the
deploy dispatch; a write answered 403 or 429 (rate limit) stops the pass at once, and that pull request is not marked
counted. The rest come first next pass. The order decides only when a pull request is counted, never how: the rules
above are the same for every pull request.
"""
import base64
import datetime as dt
import json
import os
import subprocess
import sys
import time
import urllib.parse

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proposal_check  # noqa: E402
import writeup_check  # noqa: E402

REPO = os.environ["REPO"]
DRY = os.environ.get("DRY_RUN") == "1"
APPROVALS = int(os.environ.get("APPROVALS", "3"))
MIN_ACCOUNT_DAYS = int(os.environ.get("MIN_ACCOUNT_DAYS", "60"))
# low while the repository is young (first merge 26 Nov 2026); raise them later, see the module docstring
MIN_MERGED_DAYS = int(os.environ.get("MIN_MERGED_DAYS", "2"))
MIN_FIRST_MERGE_DAYS = int(os.environ.get("MIN_FIRST_MERGE_DAYS", "3"))
TRUSTED_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".github", "trusted-reviewers")
MIN_OPEN_HOURS = int(os.environ.get("MIN_OPEN_HOURS", "48"))
_IN_MERGER = os.environ.get("MERGER_V2") == "1"
_TOKEN_FILE = os.environ.get("OMA_TOKEN_FILE", "")
STATE_PATH = os.environ.get("PROPOSAL_VOTE_STATE") or (
    os.path.join(os.path.dirname(_TOKEN_FILE), "proposal_vote_state.json") if _TOKEN_FILE else "")
MAX_SECONDS = float(os.environ.get("MAX_SECONDS") or ("270" if _IN_MERGER else "0"))
MAX_WRITES = int(os.environ.get("MAX_WRITES", "40"))
WRITE_GAP = float(os.environ.get("WRITE_GAP", "2.0"))
PR_WRITES = 3       # the most one pull request needs: its label, its tally comment and the merge
OWN_EDIT_SLACK = 120  # s: an update this close after our own count is taken for our own label or comment edit
MARK = "<!-- problem-proposal-tally -->"
LABEL = "problem-proposal"
HOLD = "proposal-hold"
NOW = dt.datetime.now(dt.timezone.utc)


def api(path, method="GET", fields=None, paginate=False):
    cmd = ["gh", "api", "-X", method, path, "-H", "Accept: application/vnd.github+json"]
    if paginate:
        cmd += ["--paginate", "--slurp"]
    inp = None
    if fields is not None:
        cmd += ["--input", "-"]
        inp = json.dumps(fields)
    r = subprocess.run(cmd, input=inp, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"{method} {path}: {r.stderr.strip()[:300]}")
    out = r.stdout.strip()
    if not out:
        return None
    data = json.loads(out)
    if paginate:  # --slurp: one array of pages, each a list
        return [x for page in data for x in page]
    return data


def ts(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


_qual = {}  # (login, strict) -> (ok, reason)
_hist = {}  # login -> merge_history(login)
_trusted = None
_catalogue = None  # proposal_check.Catalogue, read once per run
_confirmed = None  # writeup_check.confirmed_results(), read once per run


class WriteBudget(Exception):
    """MAX_WRITES reached, or GitHub refused a write (403/429): stop the pass; the pull requests left, the one in
    progress included, come first next pass."""


def rate_limited(e):
    """A write refused with 403 or 429 (gh reports "(HTTP 403)"): a secondary rate limit, or no right to write."""
    m = str(e)
    return any(k in m for k in ("HTTP 403", "HTTP 429", "rate limit"))


_writes = {"n": 0, "last": 0.0}


def write(path, method, body, reserved=False):
    """A content-creating call (POST/PATCH/PUT), spaced by WRITE_GAP and capped at MAX_WRITES per pass (as in
    tools/review_vote.py). A reserved write (a merge decided, the deploy dispatch after a merge) is never refused."""
    if MAX_WRITES and not reserved and _writes["n"] >= MAX_WRITES:
        raise WriteBudget()
    wait = _writes["last"] + WRITE_GAP - time.monotonic()
    if wait > 0:
        time.sleep(wait)
    _writes["n"] += 1
    try:
        return api(path, method, body)
    except RuntimeError as e:
        if rate_limited(e):
            raise WriteBudget(str(e)[:200]) from e
        raise
    finally:
        _writes["last"] = time.monotonic()


def catalogue():
    """What is already listed, read once per run (it took ~1.3 s a pull request: proposal_check.Catalogue)."""
    global _catalogue
    if _catalogue is None:
        _catalogue = proposal_check.Catalogue()
    return _catalogue


def confirmed():
    """The confirmed results a write-up may describe (content/open_review.json, 5.8 MB), read once per run."""
    global _confirmed
    if _confirmed is None:
        _confirmed = writeup_check.confirmed_results()
    return _confirmed


def trusted():
    """Lower-case logins listed in .github/trusted-reviewers (read from main's checkout; '#' starts a comment). An
    unreadable or missing file means nobody is listed."""
    global _trusted
    if _trusted is None:
        try:
            with open(TRUSTED_PATH, encoding="utf-8") as f:
                lines = f.read().splitlines()
        except OSError:
            lines = []
        _trusted = {x for x in (line.split("#", 1)[0].strip().lstrip("@").lower() for line in lines) if x}
    return _trusted


def merge_history(login):
    """(days, first): the distinct UTC days on which a pull request of `login` was merged here, and the first merge
    time (None when there is none). One search page of the 100 oldest is enough for nearly everyone; the 100 newest are
    read too only when there are more and the oldest fall on too few days (a batch of merges in one day). Cached per run."""
    if login in _hist:
        return _hist[login]
    q = urllib.parse.quote(f"repo:{REPO} is:pr is:merged author:{login}")
    days, first = set(), None
    for order in ("asc", "desc"):
        r = api(f"search/issues?q={q}&per_page=100&sort=created&order={order}") or {}
        items = r.get("items") or []
        for it in items:
            m = (it.get("pull_request") or {}).get("merged_at") or it.get("closed_at")
            if m:
                t = ts(m)
                days.add(t.date())
                first = t if first is None or t < first else first
        if r.get("total_count", 0) <= len(items) or len(days) >= MIN_MERGED_DAYS:
            break
    _hist[login] = (days, first)
    return days, first


def has_merged(login):
    """Whether `login` has at least one pull request merged here (one small search, or the merge history if read)."""
    if login in _hist:
        return _hist[login][1] is not None
    q = urllib.parse.quote(f"repo:{REPO} is:pr is:merged author:{login}")
    return api(f"search/issues?q={q}&per_page=1")["total_count"] > 0


def qualifies(login, strict=True):
    """(ok, reason) for a voter; cached per run. strict: the rule for an approval or a confirmation; strict=False: the
    lighter rule for an objection (one merged pull request is enough). The rules are in the module docstring."""
    key = (login, strict)
    if key in _qual:
        return _qual[key]
    res = (False, "unknown")
    try:
        u = api(f"users/{login}")
        if u.get("type") != "User":
            res = (False, "not a user account")
        elif login.lower() in trusted():
            res = (True, "trusted reviewer")
        elif (NOW - ts(u["created_at"])).days < MIN_ACCOUNT_DAYS:
            res = (False, f"account younger than {MIN_ACCOUNT_DAYS} days")
        else:
            perm = None
            try:
                perm = api(f"repos/{REPO}/collaborators/{login}/permission").get("permission")
            except RuntimeError:
                pass
            if perm in ("admin", "maintain", "write"):
                res = (True, "maintainer")
            elif not strict:
                res = ((True, "contributor") if has_merged(login)
                       else (False, "no merged contribution in this repository yet"))
            else:
                days, first = merge_history(login)
                if first is None:
                    res = (False, "no merged contribution in this repository yet")
                elif len(days) < MIN_MERGED_DAYS:
                    res = (False, f"pull requests merged here on {len(days)} of the {MIN_MERGED_DAYS} different days needed")
                elif (NOW - first).days < MIN_FIRST_MERGE_DAYS:
                    res = (False, f"first merged pull request here less than {MIN_FIRST_MERGE_DAYS} days ago")
                else:
                    res = (True, "contributor")
    except RuntimeError as e:
        res = (False, f"lookup failed ({e})")
    _qual[key] = res
    return res


def rule_text():
    """The voting rule in one sentence, for the tally comments (keep it in step with the module docstring)."""
    return (f"a GitHub account at least {MIN_ACCOUNT_DAYS} days old with pull requests merged here on at least "
            f"{MIN_MERGED_DAYS} different days, the first at least {MIN_FIRST_MERGE_DAYS} days ago, or a maintainer, "
            "or a reviewer listed in .github/trusted-reviewers (an objection counts already with one merged pull "
            "request here)")


def tally_comment(pr, body):
    if DRY:
        print(f"--- #{pr} comment ---\n{body}\n")
        return
    comments = api(f"repos/{REPO}/issues/{pr}/comments?per_page=100", paginate=True) or []
    mine = [c for c in comments if MARK in (c.get("body") or "") and c["user"]["login"] == "github-actions[bot]"]
    if mine:
        if mine[-1]["body"] != body:
            write(f"repos/{REPO}/issues/comments/{mine[-1]['id']}", "PATCH", {"body": body})
    else:
        write(f"repos/{REPO}/issues/{pr}/comments", "POST", {"body": body})


def process(num, kind="proposal"):
    """kind: 'proposal' (content/proposals/<id>.json) or 'writeup' (content/papers/<slug>.md), both with the same vote."""
    pr = api(f"repos/{REPO}/pulls/{num}")
    if pr["state"] != "open":
        return "closed"
    author = pr["user"]["login"]
    head = pr["head"]["sha"]
    labels = {l["name"] for l in pr.get("labels", [])}
    label = LABEL if kind == "proposal" else "writeup"
    if label not in labels and not DRY:
        try:
            write(f"repos/{REPO}/issues/{num}/labels", "POST", {"labels": [label]})
        except RuntimeError:
            pass
    lines, blockers = [], []
    obj = None
    files = api(f"repos/{REPO}/pulls/{num}/files?per_page=10") or []
    fname = None
    folder, ext = ("content/proposals/", ".json") if kind == "proposal" else ("content/papers/", ".md")
    if kind == "writeup" and len(files) == 1 and files[0]["status"] == "added" and files[0]["filename"].startswith(folder) \
            and files[0]["filename"].count("/") == 2 and files[0]["filename"].endswith(ext):
        fname = files[0]["filename"].split("/")[-1]
        blob = api(f"repos/{REPO}/git/blobs/{files[0]['sha']}")
        if blob.get("size", 0) > 100000:
            blockers.append("the file is larger than 100 KB")
        else:
            try:
                text = base64.b64decode(blob["content"]).decode("utf-8")
                blockers += [f"format: {e}" for e in writeup_check.check(text, fname, author, confirmed())]
            except Exception as e:
                blockers.append(f"the file could not be read ({str(e)[:120]})")
    elif kind == "writeup":
        blockers.append("the pull request must add exactly one new file `content/papers/<slug>.md` and change nothing else")
    elif len(files) != 1 or files[0]["status"] != "added" or not files[0]["filename"].startswith("content/proposals/") \
            or files[0]["filename"].count("/") != 2 or not files[0]["filename"].endswith(".json"):
        blockers.append("the pull request must add exactly one new file `content/proposals/<id>.json` and change nothing else")
    elif files[0].get("changes", 0) > 400:
        blockers.append("the file is too long")
    else:
        fname = files[0]["filename"].split("/")[-1]
        blob = api(f"repos/{REPO}/git/blobs/{files[0]['sha']}")
        if blob.get("size", 0) > 20000:
            blockers.append("the file is larger than 20 KB")
        else:
            try:
                obj = json.loads(base64.b64decode(blob["content"]).decode("utf-8"))
                errs = proposal_check.check(obj, fname, author, catalogue().known(skip_file=fname))
                blockers += [f"format: {e}" for e in errs]
            except Exception as e:
                blockers.append(f"the file is not valid JSON ({str(e)[:120]})")

    reviews = api(f"repos/{REPO}/pulls/{num}/reviews?per_page=100", paginate=True) or []
    latest = {}
    for r in reviews:
        if r["state"] in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED") and r.get("user"):
            latest[r["user"]["login"]] = r
    approvals, objections, ignored = [], [], []
    for login, r in sorted(latest.items()):
        if login.lower() == author.lower():
            continue
        # an objection needs only the lighter rule: a stricter rule must not let a contested item through
        ok, why = qualifies(login, strict=r["state"] != "CHANGES_REQUESTED")
        if not ok:
            ignored.append(f"@{login} ({why})")
            continue
        if r["state"] == "CHANGES_REQUESTED":
            objections.append(f"@{login}")
        elif r["state"] == "APPROVED":
            if r.get("commit_id") == head:
                approvals.append(f"@{login}")
            else:
                ignored.append(f"@{login} (approved an earlier version; approve the current one again)")

    hours = (NOW - ts(pr["created_at"])).total_seconds() / 3600
    if len(approvals) < APPROVALS:
        blockers.append(f"{len(approvals)} of {APPROVALS} approvals")
    if objections:
        blockers.append("changes requested by " + ", ".join(objections) + " (answer them, then they can approve)")
    if hours < MIN_OPEN_HOURS:
        blockers.append(f"open for {hours:.0f} h of the {MIN_OPEN_HOURS} h minimum (time for objections)")
    if pr.get("draft"):
        blockers.append("draft pull request")
    if HOLD in labels:
        blockers.append("on hold by a maintainer")

    lines.append(MARK)
    lines.append("**Community vote on this " + ("problem proposal" if kind == "proposal" else "write-up") + "**\n")
    lines.append(f"- Approvals on the current version: {len(approvals)}/{APPROVALS}" + (f" ({', '.join(approvals)})" if approvals else ""))
    if objections:
        lines.append("- Changes requested: " + ", ".join(objections))
    if ignored:
        lines.append("- Not counted: " + "; ".join(ignored))
    lines.append("")
    lines.append(f"Who can vote: {rule_text()}, other than the author. Approve with GitHub's \"Review changes → Approve\" after checking that "
                 + ("the problem is genuinely open (see the references), stated precisely, and not already listed on lefttosolve.com. "
                    if kind == "proposal" else
                    "the text states the result correctly, explains the Lean proof faithfully (every claim matches a lemma), credits "
                    "the solver and prior work, and is honestly labelled (status: ai-draft until a mathematician has checked it). ")
                 + "Request changes to object.")
    lines.append("")
    if blockers:
        lines.append("Not merged yet:\n" + "\n".join(f"- {b}" for b in blockers))
        tally_comment(num, "\n".join(lines))
        print(f"#{num}: waiting ({'; '.join(blockers)[:200]})")
        return
    lines.append("All conditions met: merging. It appears on the site after the next deploy.")
    tally_comment(num, "\n".join(lines))
    if DRY:
        print(f"#{num}: would merge")
        return
    write(f"repos/{REPO}/pulls/{num}/merge", "PUT", {"merge_method": "squash", "sha": head,
        "commit_title": (f"Add community problem {fname[:-5]} (#{num})" if kind == "proposal" else f"Add write-up {fname[:-3]} (#{num})")},
        reserved=True)
    print(f"#{num}: merged")
    if kind == "proposal" and _catalogue is not None:
        # listed from now on: a later pull request of this pass proposing the same id or title is refused, as it
        # would be once the checkout of main has the merged file
        try:
            _catalogue.add(fname, obj.get("id"), obj.get("title"))
        except Exception as e:
            print(f"#{num}: not added to this pass's catalogue ({e})")
    return True


def open_prs(phrase):
    """Every open pull request with the phrase in its title, all pages (one page of 50 silently left the rest out once
    more than 50 were open: 46 problem proposals on 30 Nov). A page that fails is retried, then the listing stops there
    with a message: the pull requests left are taken by the next pass. Search answers at most 1,000 hits: when the
    oldest-first listing is cut there, the newest are listed too (newest first, until they meet the oldest), so a new
    proposal is never missed; with more than 2,000 open, the middle waits until some are closed."""
    q = urllib.parse.quote(f'repo:{REPO} is:pr is:open in:title "{phrase}"')
    out, seen = Listing(), set()

    def page_of(page, order):
        for attempt in range(3):
            try:
                return api(f"search/issues?q={q}&per_page=100&page={page}&sort=created&order={order}")["items"]
            except Exception as e:  # secondary rate limit: wait, then retry
                print(f"search {phrase!r} page {page}: {e}")
                time.sleep(20 * (attempt + 1))
        print(f"search {phrase!r}: stopped at page {page} ({order}), the rest waits for the next pass")
        return None

    capped = False
    for page in range(1, 11):  # search answers at most 1,000 hits
        items = page_of(page, "asc")
        if items is None:
            out.complete = False
            break
        out += [i for i in items if i["number"] not in seen]
        seen.update(i["number"] for i in items)
        if len(items) < 100:
            break
        capped = page == 10
    if capped:
        newest = []
        for page in range(1, 11):
            items = page_of(page, "desc")
            if items is None:
                break
            newest += [i for i in items if i["number"] not in seen]
            met = any(i["number"] in seen for i in items)
            seen.update(i["number"] for i in items)
            if met or len(items) < 100:
                break
        out.complete = bool(items is not None and (met or len(items) < 100))  # else some in the middle are missing
        out += newest[::-1]  # oldest first, like the rest
    return out


class Listing(list):
    """open_prs(): the pull requests listed, and whether that is all of them (no failed page, nothing left out)."""
    complete = True


def load_state():
    """{pull request number (str): {"t": last count, UTC ISO}}; empty without PROPOSAL_VOTE_STATE or when unreadable."""
    if not STATE_PATH:
        return {}
    try:
        with open(STATE_PATH, encoding="utf-8") as f:
            st = json.load(f)
        return {k: v for k, v in st.items() if isinstance(v, dict) and isinstance(v.get("t"), str)}
    except Exception:
        return {}


def save_state(state):
    if not STATE_PATH or DRY:
        return
    try:
        tmp = STATE_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(state, f)
        os.replace(tmp, STATE_PATH)
    except OSError as e:
        print(f"state not saved: {e}")


def changed(it, st):
    """True when the pull request may tally differently than at its last count (st["t"]): someone updated it after
    that count (a review, a push, a label, a comment; our own label and tally edits come before "t" is written, and
    OWN_EDIT_SLACK covers clock differences, so they never bring it forward again), or its MIN_OPEN_HOURS window
    opened since."""
    try:
        last = ts(st["t"])
        if it.get("updated_at") and ts(it["updated_at"]) > last + dt.timedelta(seconds=OWN_EDIT_SLACK):
            return True
        ready = ts(it["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS) if it.get("created_at") else None
        return ready is not None and last < ready <= NOW
    except (ValueError, TypeError, KeyError):
        return False


def order(todo, state):
    """(it, kind) pairs in counting order: never counted (no label of this script, not in the state), then changed
    since their last count (changed(); least recently counted first), then counted before the state knew them, then
    least recently counted. Ties in listing order (oldest first)."""
    def key(x):
        i, (it, kind) = x
        st = state.get(str(it["number"]))
        if st:
            return (1 if changed(it, st) else 3, st["t"], i)
        labels = {l.get("name") for l in it.get("labels") or []}
        return (2 if (LABEL if kind == "proposal" else "writeup") in labels else 0, "", i)
    return [x for _, x in sorted(enumerate(todo), key=key)]


def main():
    start = time.monotonic()
    merged = 0
    todo, complete = [], True
    kinds = [("problem proposal", "problem proposal", "proposal"), ("write-up", "write-up:", "writeup")]
    for phrase, prefix, kind in kinds:
        listed = open_prs(phrase)
        complete = complete and getattr(listed, "complete", True)
        todo += [(it, kind) for it in listed if it["title"].lower().startswith(prefix)]
    open_now = {str(it["number"]) for it, _ in todo}
    state = load_state()
    if complete:  # a full census: what it does not list is closed (or no longer a proposal)
        state = {k: v for k, v in state.items() if k in open_now}
    else:  # a failed search page: keep every entry, or the pull requests not listed would count as never counted
        print("listing incomplete: the state keeps the pull requests not listed this time")
    todo = order(todo, state)
    print(f"{len(todo)} open, {sum(k not in state for k in open_now)} not counted since the state was kept")
    done = 0
    for it, kind in todo:
        if MAX_SECONDS and time.monotonic() - start > MAX_SECONDS:
            print(f"time budget of {MAX_SECONDS:.0f} s reached after {done} of {len(todo)}: the rest comes first next pass")
            break
        # start a pull request only with the writes to finish it, and one left for the deploy dispatch
        if MAX_WRITES and _writes["n"] + PR_WRITES + 1 > MAX_WRITES:
            print(f"write budget of {MAX_WRITES} reached after {done} of {len(todo)}: the rest comes first next pass")
            break
        r = None
        try:
            r = process(it["number"], kind)
            merged += r is True
        except WriteBudget as e:  # budget spent or GitHub refused a write: not recorded, so it comes first next pass
            print(f"#{it['number']}: writes stopped ({e or f'budget of {MAX_WRITES}'}): the rest comes first next pass")
            break
        except Exception as e:  # one bad pull request must not stop the others
            print(f"#{it['number']}: error {e}")
        if r == "closed":
            state.pop(str(it["number"]), None)
        else:  # an error counts as a turn too, so one failing pull request cannot hold the head of the queue
            state[str(it["number"])] = {"t": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
        save_state(state)
        done += 1
    print(f"{done} counted, {merged} merged, {_writes['n']} writes, {time.monotonic() - start:.0f} s")
    if merged and not DRY:
        # Merges made with GITHUB_TOKEN do not trigger push workflows: start the deploy explicitly.
        try:
            write(f"repos/{REPO}/actions/workflows/deploy-cloudflare.yml/dispatches", "POST", {"ref": "main"}, reserved=True)
        except Exception as e:  # RuntimeError, or WriteBudget for a 403/429
            print(f"deploy dispatch failed: {e}")


if __name__ == "__main__":
    main()
