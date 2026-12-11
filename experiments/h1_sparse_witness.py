"""Deep partial-witness checks for progression-surviving a classes.

Targets (z, a) not excluded by ILP / earlier partial witnesses /
divisor progressions, a <= amax.  For each missing cyclotomic piece of
2^a+1, find prime roots via ECM (B1 up to 1e8) and capped AP search
(q = 1 mod d_piece, 2^a == -1 mod q), then run the proved-edge cascade.
Records are verify_record()-replayed before writing.
"""
import argparse
import json
from collections import defaultdict
from pathlib import Path

from sympy import cyclotomic_poly, isprime, symbols

from h1_partial_witness import cascade, ecm_factor, seed_primes, verify_record

x = symbols("x")
SURVIVORS = [5, 11, 139, 181, 199]


def excluded_sets():
    excl = defaultdict(set)
    for f in ["experiments/reports/h1_ilp_161_320.json",
              "experiments/reports/h1_ilp_321_512.json"]:
        d = json.load(open(f))
        for z, entry in d.items():
            for a, s in entry.items():
                if s == "INFEASIBLE" or (isinstance(s, dict) and s.get("status") == "INFEASIBLE"):
                    excl[int(z)].add(int(a))
    for f in ["experiments/reports/h1_partial_witness_successor.json",
              "experiments/reports/h1_partial_witness_phi_z3.json",
              "experiments/reports/h1_partial_witness_phi.json",
              "experiments/reports/h1_sparse_witness.json"]:
        try:
            for r in json.load(open(f)):
                excl[r["z"]].add(r["a"])
        except FileNotFoundError:
            pass
    prog = defaultdict(set)
    for r in json.load(open("experiments/reports/h1_divisor_progressions.json")):
        prog[(r["z"], r["phase"])].add(r["odd_divisor"])
    return excl, prog


def prog_excluded(prog, z, a):
    t = (a & -a).bit_length() - 1
    u = a >> t
    return any(u % d == 0 for d in prog.get((z, t), set()) if d > 1)


def ap_roots_capped(a, d_piece, cap):
    roots = []
    k = 1
    while k <= cap:
        q = 1 + d_piece * k
        k += 1
        if isprime(q) and pow(2, a, q) == q - 1:
            roots.append(q)
    return roots


def deep_roots(a, d_piece, cache):
    val = int(cyclotomic_poly(d_piece, x).subs(x, 2))
    roots = []
    for b1, to in [(10**7, 300), (10**8, 600)]:
        f = ecm_factor(val, b1, to)
        if f:
            roots.append(f)
            rest = val // f
            if isprime(rest):
                roots.append(rest)
            break
    roots.extend(ap_roots_capped(a, d_piece, 1_500_000))
    return sorted(set(roots))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--amax", type=int, default=512)
    parser.add_argument("--amin", type=int, default=161)
    parser.add_argument("--skip-deep", action="store_true",
                        help="cascade from cached-seed factors only (no ECM/AP)")
    args = parser.parse_args()

    cache = {int(k): {int(p): e for p, e in v.items()}
             for k, v in json.load(open("experiments/reports/h1_factor_cache.json")).items()}
    records = []
    if args.output.exists():
        records = json.loads(args.output.read_text())
    done = {(r["z"], r["a"]) for r in records}

    excl, prog = excluded_sets()
    for z in SURVIVORS:
        remaining = [a for a in range(args.amin, args.amax + 1)
                     if a not in excl[z] and (z, a) not in done
                     and not prog_excluded(prog, z, a)]
        print(f"z={z}: {len(remaining)} surviving a in "
              f"[{args.amin},{args.amax}]", flush=True)
        for a in remaining:
            if (z, a) in done:
                continue
            seeds, missing = seed_primes(a, cache)
            extra = []
            if not args.skip_deep:
                for d_piece in missing:
                    extra.extend(deep_roots(a, d_piece, cache))
            all_seeds = sorted(set(seeds) | set(extra))
            rec = cascade(z, all_seeds, gp_timeout=20, node_cap=600)
            if rec:
                rec["a"] = a
                verify_record(rec, a)
                records.append(rec)
                done.add((z, a))
                args.output.write_text(json.dumps(records, indent=1) + "\n")
                print(f"EXCLUDED z={z} a={a} via {rec['collision']}", flush=True)
            else:
                print(f"z={z} a={a} unresolved ({len(all_seeds)} seeds, "
                      f"missing={missing})", flush=True)
    print(f"total {len(records)}")


if __name__ == "__main__":
    main()
