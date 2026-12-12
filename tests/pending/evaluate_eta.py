"""Score frozen per-revision forecasts against a separately collected outcome census."""
import argparse
from collections import Counter
import json
from math import ceil, isfinite
from pathlib import Path
from statistics import median


def require(ok, message):
    if not ok:
        raise ValueError(message)


def index(rows, fields):
    output = {}
    for i, row in enumerate(rows, 1):
        require(isinstance(row, dict) and set(row) == set(fields.split()), f"wrong fields on line {i}")
        key = row["revision"]
        require(type(key) is str and key and key not in output, f"invalid or duplicate revision on line {i}")
        output[key] = row
    return output


def metrics(rows):
    counts = Counter(r["event"] for r in rows)
    quotes = [r for r in rows if r["minutes"] is not None]
    signed, lower = [], []
    for row in quotes:
        diff = row["minutes"] - row["elapsed"]
        if row["event"] in ("merged", "rejected"):
            signed.append(diff)
            lower.append(abs(diff))
        elif row["event"] == "unresolved":
            # Eventual absolute error cannot be smaller than elapsed minus forecast.
            lower.append(max(0, -diff))
    errors = sorted(map(abs, signed))
    def mean(values):
        return round(sum(values) / len(values), 3) if values else None
    return dict(eligible=len(rows), events=dict(counts), quotes=len(quotes),
                coverage=round(len(quotes) / len(rows), 6), quoted_events=dict(Counter(r["event"] for r in quotes)),
                scored=len(errors), mae=mean(errors), bias=mean(signed),
                median_ae=round(median(errors), 3) if errors else None,
                p90_ae=round(errors[ceil(.9 * len(errors)) - 1], 3) if errors else None,
                p95_ae=round(errors[ceil(.95 * len(errors)) - 1], 3) if errors else None,
                resolved_plus_unresolved=len(lower), mae_lower_bound=mean(lower))


def evaluate(forecasts, outcomes, cutoff, end):
    require(type(cutoff) is int and type(end) is int and 0 <= cutoff < end, "invalid window")
    frozen = index(forecasts, "revision publication filed_s snapshot_s issued_s minutes lane kind load")
    events = index(outcomes, "revision event time_s interrupted")
    require(frozen and frozen.keys() == events.keys(), "missing or unpaired revisions")
    rows, publications = [], {}
    for key, f in frozen.items():
        obs = events[key]
        require(all(type(f[k]) is str and f[k].strip() for k in ("lane", "kind", "load", "publication")),
                "expected nonempty snapshot metadata")
        t, issue, snap, filed = obs["time_s"], f["issued_s"], f["snapshot_s"], f["filed_s"]
        require(all(type(v) is int for v in (t, issue, snap, filed)) and
                0 <= filed <= snap <= issue <= end and cutoff <= issue and filed <= t <= end, "invalid chronology")
        require(publications.setdefault(f["publication"], snap) == snap, "inconsistent publication time")
        require(obs["event"] in ("merged", "rejected", "unresolved", "superseded", "withdrawn")
                and type(obs["interrupted"]) is bool, "invalid outcome")
        q = f["minutes"]
        require(q is None or (type(q) in (float, int) and q >= 0 and isfinite(q)), "invalid forecast")
        require(obs["event"] != "unresolved" or issue <= t, "follow-up ends before issuance")
        rows.append(dict(f, event="stale" if t < issue else obs["event"], elapsed=(t-issue)/60, interrupted=obs["interrupted"],
                         filing_age="24h+" if issue-filed >= 86400 else "<24h",
                         snapshot_age="<15m" if issue-snap < 900 else ("15-59m" if issue-snap < 3600 else "60m+")))
    groups = {}
    for name in ("lane", "kind", "load", "filing_age", "snapshot_age", "interrupted"):
        groups[name] = {str(v): metrics([r for r in rows if r[name] == v]) for v in sorted({r[name] for r in rows})}
    return dict(cutoff_s=cutoff, end_s=end, overall=metrics(rows), by=groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("forecasts", type=Path)
    parser.add_argument("outcomes", type=Path)
    parser.add_argument("--cutoff", type=int, required=True)
    parser.add_argument("--end", type=int, required=True)
    args = parser.parse_args()
    with args.forecasts.open() as first, args.outcomes.open() as second:
        print(json.dumps(evaluate(map(json.loads, first), map(json.loads, second),
                                  args.cutoff, args.end), indent=2))
