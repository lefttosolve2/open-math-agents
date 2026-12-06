#!/usr/bin/env python3
"""Offline, read-only preview for descendant reduction credit.

Supply trusted catalogue root IDs, immutable intake order and statement
fingerprints. Do not use raw submitter metadata. This is not a Lean checker
or a leaderboard writer. See --help.
"""
import argparse
import json
import sys
from collections import defaultdict


def require_dict(value):
    if not isinstance(value, dict):
        raise ValueError("expected an object")
    return value


def integer(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a non-negative integer")
    return value


def identifier(value):
    if not isinstance(value, str) or not value or len(value) > 512 or value != value.strip():
        raise ValueError("invalid identifier")
    return value


def fingerprint(value):
    if not isinstance(value, str) or len(value) != 64 or any(c not in "0123456789abcdef" for c in value):
        raise ValueError("expected a lowercase SHA-256 fingerprint")
    return value


def approved(row):
    review = row.get("review")
    if not isinstance(review, dict) or review.get("decision") != "approve":
        return False
    return review.get("statement_sha256") == row["statement_sha256"]


def preview(data):
    data = require_dict(data)
    budgets = {identifier(k): integer(v) for k, v in require_dict(data["root_budgets"]).items()}
    used = defaultdict(int)
    paid_ids = set()
    paid_statements = set()
    for row in data["already_paid"]:
        row = require_dict(row)
        root, target, digest = identifier(row["root_id"]), identifier(row["target_id"]), fingerprint(row["statement_sha256"])
        points = integer(row["points"])
        if not points or root not in budgets or target in paid_ids or (root, digest) in paid_statements:
            raise ValueError("invalid or ambiguous paid ledger")
        used[root] += points
        paid_ids.add(target)
        paid_statements.add((root, digest))

    rows, positions, targets = [], set(), set()
    for row in data["candidates"]:
        row = require_dict(row)
        root, target, digest = identifier(row["root_id"]), identifier(row["target_id"]), fingerprint(row["statement_sha256"])
        position, points = integer(row["intake_order"]), integer(row["displayed_points"])
        if row["polarity"] not in {"proof", "disproof"}:
            raise ValueError("expected proof or disproof polarity")
        if root not in budgets or position in positions or target in targets:
            raise ValueError("unknown root, duplicate intake/target")
        if type(row["lean_passed"]) is not bool or type(row.get("easy_hint", False)) is not bool:
            raise ValueError("expected boolean checker signals")
        positions.add(position)
        targets.add(target)
        rows.append((position, root, target, digest, points, row))

    decisions, first_valid = [], {}
    for _, root, target, digest, requested, row in sorted(rows):
        key = root, digest
        award = 0
        if not row["lean_passed"]:
            reason = "lean_not_passed"
        elif not requested:
            reason = "no_displayed_credit_after_escrow"
        elif row["polarity"] == "disproof":
            award, reason = requested, "disproof_unchanged"
        elif target in paid_ids or key in paid_statements:
            reason = "already_paid_or_exact_duplicate"
        elif key in first_valid:
            reason = "earlier_candidate_same_statement"
        else:
            review = row.get("review")
            rejected = (isinstance(review, dict) and review.get("decision") == "reject"
                        and review.get("statement_sha256") == digest)
            if rejected:
                reason = "review_rejected"
            else:
                first_valid[key] = target
                if not approved(row):
                    reason = "needs_usefulness_review"
                else:
                    award = min(requested, max(0, budgets[root] - used[root]))
                    used[root] += award
                    reason = ("approved" if award == requested else
                              "partially_allocated" if award else "budget_exhausted")
        decisions.append(dict(root_id=root, target_id=target, proposed_points=award,
                              displayed_points=requested, reason=reason, easy_hint=row.get("easy_hint", False)))
    return dict(mode="shadow", decisions=decisions,
                remaining={root: max(0, cap - used[root]) for root, cap in sorted(budgets.items())},
                over_budget_roots=sorted(root for root, cap in budgets.items() if used[root] > cap))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="trusted pilot JSON path, or - for stdin")
    args = parser.parse_args()
    try:
        if args.input == "-":
            data = json.load(sys.stdin)
        else:
            with open(args.input, encoding="utf-8") as source:
                data = json.load(source)
        result = preview(data)
    except (OSError, TypeError, ValueError, KeyError) as error:
        parser.exit(2, f"invalid pilot input: {error}\n")
    json.dump(result, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
