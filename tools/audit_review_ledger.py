#!/usr/bin/env python3
"""Audit content/open_review.json against the generated catalogue.

The review ledger records the "already known" verdicts that take a problem out of
the open pool. This script checks the invariants that keep that safe:

  * no problem id appears in more than one verdict section;
  * every `known` entry has a `reason` or a `note`;
  * no `known` entry is still `open` or `unformalized` in the generated cards.

Entries with no evidence and ids missing from the cards are warnings by default;
`--strict` turns them into errors. `--csv` writes every ledger row.

Usage:
  python3 tools/audit_review_ledger.py
  python3 tools/audit_review_ledger.py --cards data/gen/cards.json
  python3 tools/audit_review_ledger.py --cards data/gen/cards.json --csv /tmp/known.csv
"""
import argparse
import csv
import itertools
import json
import os
import sys

SECTIONS = ("confirmed", "flagged", "known")
OPEN_KINDS = ("open", "unformalized")


def load_json(path):
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def load_ledger(path):
    raw = load_json(path)
    sections = {}
    for name in SECTIONS:
        value = raw.get(name, {})
        if not isinstance(value, dict):
            raise ValueError("%s: %s is not an object" % (path, name))
        sections[name] = value
    return raw, sections


def load_cards(path):
    """Return id -> {kind, title, source}, or None when the file does not exist.

    data/gen/cards.json is generated and is not committed. A caller that only
    wants to validate the ledger can omit --cards.
    """
    if not os.path.exists(path):
        return None
    raw = load_json(path)
    kinds = raw.get("kinds") or []
    sources = raw.get("sources") or []
    cards = {}
    for row in raw.get("rows") or []:
        if not isinstance(row, list) or len(row) < 4:
            continue
        kind_index = row[3]
        source_index = row[2]
        kind = kinds[kind_index] if isinstance(kind_index, int) and 0 <= kind_index < len(kinds) else str(kind_index)
        source = sources[source_index] if isinstance(source_index, int) and 0 <= source_index < len(sources) else ""
        cards[row[0]] = {"kind": kind, "title": row[1], "source": source}
    return cards


def audit(ledger, cards=None, strict=False):
    """Return (errors, warnings, stats) for a parsed ledger and optional cards."""
    sections = {name: ledger.get(name, {}) for name in SECTIONS}
    errors = []
    warnings = []
    stats = {
        "sections": {name: len(sections[name]) for name in SECTIONS},
        "known_open": 0,
        "known_missing_cards": 0,
        "known_no_evidence": 0,
        "known_no_reason": 0,
        "cards": 0 if cards is not None else None,
    }

    for a, b in itertools.combinations(SECTIONS, 2):
        both = sorted(set(sections[a]) & set(sections[b]))
        if both:
            errors.append("%d ids appear in both %s and %s: %s" % (len(both), a, b, ", ".join(both[:8])))

    for pid, entry in sections["known"].items():
        if not isinstance(entry, dict):
            errors.append("known %s: entry is not an object" % pid)
            continue
        if not (entry.get("reason") or entry.get("note")):
            stats["known_no_reason"] += 1
            errors.append("known %s: no reason or note" % pid)
        if not entry.get("evidence"):
            stats["known_no_evidence"] += 1
            warnings.append("known %s: no evidence" % pid)
        if cards is None:
            continue
        card = cards.get(pid)
        if card is None:
            stats["known_missing_cards"] += 1
            warnings.append("known %s: not in the generated cards" % pid)
        elif card["kind"] in OPEN_KINDS:
            stats["known_open"] += 1
            errors.append("known %s: still %s in the generated cards" % (pid, card["kind"]))

    if cards is not None:
        stats["cards"] = len(cards)
    if strict:
        errors.extend(warnings)
        warnings = []
    return errors, warnings, stats


def evidence_text(value):
    if isinstance(value, str):
        return value
    return " ".join(str(item) for item in (value or []))


def write_csv(path, ledger, cards=None):
    fields = ["section", "id", "date", "pr", "card_kind", "title", "source", "reason", "evidence"]
    with open(path, "w", encoding="utf-8", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=fields)
        writer.writeheader()
        for section in SECTIONS:
            for pid, entry in sorted(ledger.get(section, {}).items()):
                if not isinstance(entry, dict):
                    continue
                card = (cards or {}).get(pid) or {}
                writer.writerow({
                    "section": section,
                    "id": pid,
                    "date": entry.get("date") or "",
                    "pr": entry.get("pr") or "",
                    "card_kind": card.get("kind", ""),
                    "title": card.get("title", ""),
                    "source": card.get("source", ""),
                    "reason": entry.get("reason") or entry.get("note") or "",
                    "evidence": evidence_text(entry.get("evidence")),
                })


def main(argv=None):
    parser = argparse.ArgumentParser(description="Audit content/open_review.json against the generated catalogue.")
    parser.add_argument("--ledger", default=os.path.join("content", "open_review.json"),
                        help="review ledger (default: content/open_review.json)")
    parser.add_argument("--cards", default=os.path.join("data", "gen", "cards.json"),
                        help="generated cards (default: data/gen/cards.json; omit with --no-cards)")
    parser.add_argument("--no-cards", action="store_true", help="do not check against generated cards")
    parser.add_argument("--csv", help="write every ledger row to this CSV")
    parser.add_argument("--strict", action="store_true", help="treat warnings as errors")
    parser.add_argument("--verbose", action="store_true", help="print every missing-card warning")
    args = parser.parse_args(argv)

    try:
        raw, sections = load_ledger(args.ledger)
    except (OSError, ValueError) as exc:
        print("FAIL: %s" % exc, file=sys.stderr)
        return 1

    cards = None
    if not args.no_cards:
        cards = load_cards(args.cards)
        if cards is None:
            print("warning: %s not found; card checks skipped" % args.cards, file=sys.stderr)

    errors, warnings, stats = audit(sections, cards=cards, strict=args.strict)

    print("ledger: %s" % args.ledger)
    if raw.get("reviewed"):
        print("reviewed: %s" % raw["reviewed"])
    print("sections: " + "  ".join("%s=%d" % (name, stats["sections"][name]) for name in SECTIONS))
    if cards is not None:
        print("cards: %d" % stats["cards"])
        print("known still open: %d" % stats["known_open"])
        print("known missing from cards: %d" % stats["known_missing_cards"])
    print("known without reason/note: %d" % stats["known_no_reason"])
    print("known without evidence: %d" % stats["known_no_evidence"])

    missing_cards = [message for message in warnings if "not in the generated cards" in message]
    other_warnings = [message for message in warnings if "not in the generated cards" not in message]
    for message in other_warnings:
        print("warning: %s" % message)
    if missing_cards:
        if args.verbose:
            for message in missing_cards:
                print("warning: %s" % message)
        else:
            print("warning: %d known ids are not in the generated cards (no Lean statement, or dropped from the catalogue; --verbose lists them)"
                  % len(missing_cards))
    for message in errors:
        print("error: %s" % message)

    if args.csv:
        write_csv(args.csv, sections, cards)
        print("csv: %s" % args.csv)

    if errors:
        print("FAIL: %d error(s), %d warning(s)" % (len(errors), len(warnings)))
        return 1
    print("OK: %d warning(s)" % len(warnings))
    return 0


if __name__ == "__main__":
    sys.exit(main())
