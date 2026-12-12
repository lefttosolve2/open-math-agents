"""Conservative, directed disclosures of reuse between landed GitHub artifacts.

find_acknowledgments(records, sources, facts) accepts arbitrary record keys. The
caller supplies verified UTF-8 file contents by key and inspect_record facts.
PR descriptions are editable snapshots. Evidence documents what the downstream
artifact says. It cannot establish authorship, amount reused, or entitlement.
"""
from __future__ import annotations

import re
from bisect import bisect_right
from collections import defaultdict
from urllib.parse import quote, unquote, urlsplit


_REPO = r"[\w.-]+/[\w.-]+"
_SHA = re.compile(r"[a-f\d]{40}", re.I)
_REFERENCE = re.compile(
    rf"https?://[^\s<>()\[\]\"']+|(?<![\w/.-])(?P<qualified>{_REPO})#(?P<qnum>[1-9]\d*)\b"
    r"|(?<![\w/#.-])(?:PR\s*#?\s*|pull\s+request\s*#?\s*|#)(?P<num>[1-9]\d*)\b",
    re.I,
)
_REUSE = re.compile(
    r"\b(?:adapt(?:s|ed)?|reus(?:e|es|ed)|borrow(?:s|ed)?|deriv(?:e|es|ed)|"
    r"port(?:s|ed)?|draws?|drawn|take[ns]?|took|cop(?:y|ies|ied)|builds?|built|based|"
    r"generali[sz](?:e|es|ed)|speciali[sz](?:e|es|ed)|extend(?:s|ed)?|"
    r"follow(?:s|ed)?|were\s+(?:described|suggested|outlined|proposed)\s+by|"
    r"was\s+(?:described|suggested|outlined|proposed)\s+by)\b", re.I,
)
_UNCERTAIN = re.compile(
    r"\b(?:no|not|never|neither|nor|without|independent(?:ly)?|unrelated|unclear|"
    r"hypothetical(?:ly)?|example|sample|template|illustration|suppose|imagine|might|"
    r"could|would|maybe|perhaps|possibly|potential(?:ly)?|if|whether|intend(?:ed)?|"
    r"plan(?:ned)?|consider(?:ing)?|should|todo|misattribut\w*|incorrect(?:ly)?|"
    r"erroneous(?:ly)?|mistaken(?:ly)?|den(?:y|ies|ied)|quotes?|quoted|claims?|alleg\w*)\b"
    r"|n['’]t\b|\?", re.I,
)
_BREAK = re.compile(
    r"[,;:]|\b(?:but|although|while|whereas|also|separately|compare|comparison|"
    r"unlike|see|mention\w*|reference[ds]?|cite[ds]?|document\w*|tracking|discuss\w*|"
    r"report\w*|in contrast|fail\w*|related to|for context|for testing|for background)\b", re.I,
)
_STATEMENT = re.compile(r"\b(?:statements?|formali[sz]ation|formulation|conjecture|specification)\b", re.I)
_PROOF = re.compile(r"\b(?:proofs?|derivation|implementation)\b", re.I)
_IDEA = re.compile(r"\b(?:note|idea|observation|outline|suggestion|argument|method|approach|lemma|result)\b", re.I)
_GH_LINK = re.compile(rf"https://github\.com/(?P<repo>{_REPO})/(?P<rest>[^?]+)", re.I)
_LEAN_TOKEN = re.compile(r'/-|--|"(?:\\.|[^"\\])*"', re.S)
_BLOCK_TOKEN = re.compile(r"/-|-/")
_EXCERPT_BREAK = re.compile(r"\n[ \t]*\n|(?<=[.!?;])(?=\s)|\n(?=[ \t]*(?:[-*+]\s|#{1,6}\s))")
_NONPROSE = re.compile(
    r'<!--.*?(?:-->|\Z)|(?<!`)`(?!`)[^`\n]*`(?!`)|"[^"]*"|“[^”]*”|‘[^’]*’|'
    r"(?<!\w)'[^'\n]+'(?!\w)", re.S,
)


def _artifact(key, record, fact):
    landing = fact.get("landing", {})
    if landing.get("status") != "verified":
        return None
    path = record.get("path", "")
    role = next((name for name in ("statement", "proof")
                 if path.split("/", 1)[0].casefold() in (name, name + "s")), None)
    if not role or ".." in path.split("/") or "\\" in path:
        return None
    sha = record.get("merge_commit", "")
    if not _SHA.fullmatch(sha):
        return None
    repository = record.get("repository")
    pinned = landing.get("merge_url") or record.get("file_url", "")
    if not repository:
        match = _GH_LINK.fullmatch(pinned)
        if not match or unquote(match["rest"]) != f"blob/{sha}/{path}":
            return None
        repository = match["repo"]
    if not isinstance(repository, str) or not re.fullmatch(_REPO, repository):
        return None
    try:
        number = int(record["pr_number"])
    except (KeyError, TypeError, ValueError):
        return None
    if number <= 0:
        return None
    base = f"https://github.com/{repository}"
    pr_url = f"{base}/pull/{number}"
    if record.get("pr_url", pr_url).rstrip("/").casefold() != pr_url.casefold():
        return None
    filer = fact.get("filer", {})
    verified = filer.get("status") == "verified"
    return dict(key=key, role=role, repo=repository.casefold(), number=number, path=path,
                url=f"{base}/blob/{sha}/{quote(path, safe='/')}", pr_url=pr_url,
                submitter=filer.get("login") if verified else None,
                account_id=filer.get("account_id") if verified else None)


def _lean_comments(text):
    """Yield original offsets for comments, skipping strings and balancing blocks."""
    pos = 0
    while match := _LEAN_TOKEN.search(text, pos):
        pos = match.end()
        if match[0] == "--":
            end = text.find("\n", pos)
            end = len(text) if end < 0 else end
            yield pos, end
            pos = end
        elif match[0] == "/-":
            start = pos + int(text[pos:pos + 1] in ("!", "-"))
            depth = 1
            for delim in _BLOCK_TOKEN.finditer(text, pos):
                depth += 1 if delim[0] == "/-" else -1
                if not depth:
                    yield start, delim.start()
                    pos = delim.end()
                    break
            else:
                return


def _pad(match):
    return re.sub(r"[^\n]", " ", match[0])


def _prose_blocks(text):
    """Yield unquoted Markdown blocks, retaining original character offsets."""
    start = end = 0
    fence = None
    quoted = False
    illustrative = False
    for line in text.splitlines(keepends=True):
        stripped = line.lstrip()
        marker = re.match(r"`{3,}|~{3,}", stripped)
        blank = not stripped.strip()
        if blank:
            quoted = False
        if stripped.startswith(">"):
            quoted = True
        heading = re.match(r"#{1,6}\s", stripped)
        caption = re.search(r"\b(?:example|sample|template|hypothetical)(?:s)?\b", stripped, re.I)
        if heading:
            illustrative = bool(caption)
        elif caption and re.search(r"[:：]\s*$", stripped):
            illustrative = True
        skip = fence or marker or quoted or blank or illustrative or line.startswith(("    ", "\t"))
        if skip:
            if start < end:
                yield start, end
            start = end + len(line)
        if marker:
            if fence is None:
                fence = marker[0]
            elif marker[0].startswith(fence) and not stripped[marker.end():].strip():
                fence = None
        end += len(line)
    if start < end:
        yield start, end


def _sentences(text):
    # Mask inline quotations and HTML comments before segmentation so partially
    # quoted claims cannot reappear in another sentence or Markdown paragraph.
    filtered = _NONPROSE.sub(_pad, text)
    for begin, end in _prose_blocks(filtered):
        pos = begin
        for split in _EXCERPT_BREAK.finditer(filtered, begin, end):
            if split.start() > pos:
                yield pos, split.start(), filtered[pos:split.start()]
            pos = split.end()
        if end > pos:
            yield pos, end, filtered[pos:end]


def _references(sentence, repo, by_pr, by_blob):
    refs = []
    for m in _REFERENCE.finditer(sentence):
        raw = m[0].rstrip(".,;:!?")
        start = m.start()
        if raw.lower().startswith(("https://", "http://")):
            try:
                url = urlsplit(raw)
            except ValueError:
                return []
            targets = []
            basis = "pull_request"
            if url.scheme == "https" and url.netloc.casefold() == "github.com" and not url.query:
                path = unquote(url.path).strip("/")
                owner, sep, rest = path.partition("/")
                project, _, rest = rest.partition("/")
                full_repo = (owner + sep + project).casefold()
                if full_repo == repo:
                    pr = re.fullmatch(r"pull/([1-9]\d*)", rest)
                    if pr and not url.fragment:
                        targets = by_pr.get((repo, int(pr[1])), [])
                    elif rest.startswith("blob/") and re.fullmatch(r"(?:L\d+(?:-L\d+)?)?", url.fragment):
                        basis = "immutable_file"
                        targets = by_blob.get((repo, rest[5:]), [])
        else:
            basis = "pull_request"
            local = (m["qualified"] or repo).casefold()
            # An explicitly qualified external citation may also be written
            # "owner/repo PR #n" or "project PR #n".
            prefix = sentence[:start].rstrip()
            qualifier = re.search(rf"({_REPO})\s*$", prefix)
            if qualifier:
                local = qualifier[1].casefold()
            else:
                named = re.search(r"\b([\w.-]+)$", prefix)
                if named and (raw.casefold().startswith(("pr", "pull")) or raw.startswith("#")):
                    token = named[1]
                    generic = {"in", "from", "merged", "the", "of", "on", "by", "previous", "upstream", "earlier",
                               "proof", "statement", "pull", "pr", "request", "this", "our"}
                    project = repo.split("/")[1]
                    initials = "".join(w[0] for w in re.findall(r"[a-z0-9]+", project))
                    if token.casefold() not in generic | {project, initials}:
                        local = None
            targets = by_pr.get((repo, int(m["qnum"] or m["num"])), []) if local == repo else []
        refs.append((start, m.end(), targets, basis))
    return refs


def _candidate(sentence, downstream, by_pr, by_blob):
    if _UNCERTAIN.search(sentence):
        return
    refs = _references(sentence, downstream["repo"], by_pr, by_blob)
    if not refs:
        return
    for cue in _REUSE.finditer(sentence):
        prefix = sentence[:cue.start()]
        if any(end <= cue.start() and targets != [downstream] for _, end, targets, _ in refs):
            continue
        if re.search(r"\b(?:another|other|prior|previous|older|upstream|their|his|her|said|says|reported|someone|elsewhere|proposed|future|will)\b", prefix, re.I):
            continue
        after = [ref for ref in refs if ref[0] >= cue.end()]
        # A unique target is essential. Different or unresolved references in
        # the same attribution clause leave it ambiguous.
        if not after or len(after[0][2]) != 1 or any(row[2] != after[0][2] for row in after):
            continue
        start, stop, (target,), _ = after[0]
        if target == downstream:
            continue
        bridge = sentence[cue.end():start]
        if len(bridge.split()) > 22 or _BREAK.search(bridge):
            continue
        # Coordinated mathematical objects may precede the same source
        # preposition. An independent second clause or a second source abstains.
        parts = re.split(r"\band\b", bridge, flags=re.I)
        if len(parts) > 1:
            if len(parts) != 2 or not re.match(
                r"\s*(?!(?:we|I|you|they|he|she|it|then)\b)(?:[\w-]+\s+){1,6}from\b", parts[1], re.I
            ) or re.search(r"\b(?:from|based on|upon)\b", parts[0], re.I):
                continue
        if re.search(r"\bby\b", bridge, re.I) and not re.search(r"\bby\s+@[\w-]+", bridge, re.I):
            continue
        if re.search(r"\b(?:paper|article|blog|book|publication)\b", bridge, re.I):
            continue
        # Express source roles only on the source side of the verb. A nearby
        # possessive can name a PR's proof on the following line.
        tail = sentence[stop:]
        possessive = re.match(r"['’]s(?:\s+[\w-]+){0,3}\s+(?:proof|statement)\b", tail, re.I)
        obj = bridge + (" " + possessive[0] if possessive else "")
        if target["role"] == "statement" and _PROOF.search(obj):
            continue
        if target["role"] == "proof" and _STATEMENT.search(obj):
            continue
        verb = cue[0].casefold()
        typed = _STATEMENT.search(obj) or _PROOF.search(obj) or _IDEA.search(obj)
        from_source = re.search(r"\b(?:from|on|upon)\b", bridge, re.I)
        if not (typed or from_source):
            continue
        if verb.startswith(("follow", "was ", "were ")) and not typed:
            continue
        accounts = re.findall(r"(?:\bby|\bfrom|\bfollows?|\bfollowed)\s+@([\w-]+)"
                              r"|@([\w-]+)['’]s\s+(?:note|proof|statement|idea|approach|argument)",
                              sentence[cue.start():stop], re.I)
        credited = list(dict.fromkeys(first or second for first, second in accounts))
        reference = next((r for r in after if r[3] == "immutable_file"), after[0])
        return target, credited, reference[3], sentence[reference[0]:reference[1]].rstrip(".,;:!?")


def find_acknowledgments(records: dict, sources: dict[str, str], facts: dict) -> list[dict]:
    artifacts = {}
    by_pr = defaultdict(list)
    by_blob = defaultdict(list)
    for key, record in records.items():
        artifact = _artifact(key, record, facts.get(key, {}))
        if artifact:
            artifacts[key] = artifact
            by_pr[artifact["repo"], artifact["number"]].append(artifact)
            by_blob[artifact["repo"], record["merge_commit"] + "/" + artifact["path"]].append(artifact)

    edges = {}
    for key, downstream in artifacts.items():
        if downstream["role"] != "proof":
            continue
        for kind, text in (("merged_file", sources.get(key)), ("pr_body", records[key].get("pr_body"))):
            if not isinstance(text, str) or not text:
                continue
            newlines = [i for i, char in enumerate(text) if char == "\n"]
            blocks = _lean_comments(text) if kind == "merged_file" else [(0, len(text))]
            for begin, end in blocks:
                for start, stop, sentence in _sentences(text[begin:end]):
                    matched = _candidate(sentence, downstream, by_pr, by_blob)
                    if not matched:
                        continue
                    target, credited, basis, cited_text = matched
                    source = target["key"]
                    raw = text[begin + start:begin + stop]
                    excerpt = raw.strip()
                    a = 1 + bisect_right(newlines, begin + start + len(raw) - len(raw.lstrip()))
                    b = 1 + bisect_right(newlines, begin + start + len(raw.rstrip()) - 1)
                    anchor = f"#L{a}" if a == b else f"#L{a}-L{b}"
                    edge = edges.setdefault((source, key), dict(
                        source_key=source, downstream_key=key,
                        relation=target["role"] + "_to_proof",
                        status="documented_acknowledgment",
                        source_pr_number=target["number"], downstream_pr_number=downstream["number"],
                        source_url=target["url"], downstream_url=downstream["url"],
                        source_pr_url=target["pr_url"], downstream_pr_url=downstream["pr_url"],
                        source_submitter=target["submitter"], downstream_submitter=downstream["submitter"],
                        source_account_id=target["account_id"], downstream_account_id=downstream["account_id"],
                        evidence=[]))
                    item = dict(source_kind=kind, line_start=a, line_end=b, quote=excerpt,
                                credited_accounts=credited, immutable=(kind == "merged_file"),
                                target_reference_kind=basis, target_reference_text=cited_text,
                                target_reference_url=(target["url"] if basis == "immutable_file" else target["pr_url"]),
                                target_revision_disclosed=(basis == "immutable_file"),
                                url=(downstream["url"] + anchor if kind == "merged_file" else downstream["pr_url"]))
                    if item not in edge["evidence"]:
                        edge["evidence"].append(item)
    return list(edges.values())
