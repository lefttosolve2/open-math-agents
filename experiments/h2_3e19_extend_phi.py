"""Pass 2 for 3^19 divisor extensions: factor Phi_{2a0}(2) for missing roots.

Unresolved (t, d) from h2_3e19_extend_divisors.py fall into two classes:
(i) roots exist but no cascade collided within caps, (ii) no prime root
<= bound exists at all -- the smallest prime factor of Phi_{2a0}(2) is
large.  For (ii) any seed root must divide Phi_{2a0}(2), so factor it with
GP (ECM/QS inside PARI) and cascade from each prime factor.  Records use
the same JSON format and are verify()-replayed before writing.
"""
import argparse
import json
import subprocess
from pathlib import Path

from sympy import cyclotomic_poly, primerange, symbols

from h2_fermat_partial_collisions import verify
from h2_3e19_extend_divisors import sieve_primes, candidate_roots, witness2

x = symbols("x")


def gp_factor_timeout(n, timeout):
    code = f"v=factor({n}); print(v); quit\n"
    try:
        r = subprocess.run(["gp", "-q"], input=code, capture_output=True,
                           text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    out = {}
    import re
    for a, b in re.findall(r"(\d+)\s*,\s*(\d+)", r.stdout):
        out[int(a)] = out.get(int(a), 0) + int(b)
    from math import prod
    if not out or prod(p**k for p, k in out.items()) != n:
        return None
    return out


def covered_sets():
    led = json.loads(Path("experiments/reports/h2_3e19_divisor_progressions.json").read_text())
    ext = json.loads(Path("experiments/reports/h2_3e19_divisor_extensions.json").read_text())
    cov = {0: set(), 2: set(), 14: set()}
    for r in led + ext:
        if r["phase"] in cov:
            cov[r["phase"]].add(r.get("odd_divisor", 1))
    cov[2] |= {227, 229, 233, 257, 263, 269, 271, 277, 283, 311, 313, 331,
               337, 347, 349, 367, 373, 379, 383, 397}
    return cov


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--phi-timeout", type=float, default=900)
    parser.add_argument("--bound", type=int, default=20_000_000)
    args = parser.parse_args()

    cov = covered_sets()
    targets = []
    for d in primerange(199, 998):
        if int(d) not in cov[0]:
            targets.append((0, int(d)))
    for d in primerange(3, 998):
        if int(d) not in cov[2]:
            targets.append((2, int(d)))
    print(f"{len(targets)} targets", flush=True)
    primes = sieve_primes(args.bound)

    records = []
    if args.output.exists():
        records = json.loads(args.output.read_text())
    done = {(r["phase"], r["odd_divisor"]) for r in records}
    sidecar = args.output.with_suffix(".inconclusive.json")
    inconclusive = set()
    if sidecar.exists():
        inconclusive = {(int(t), int(d)) for t, d in json.loads(sidecar.read_text())}
    done |= inconclusive

    def mark_inconclusive(td):
        inconclusive.add(td)
        sidecar.write_text(json.dumps(sorted(inconclusive)) + "\n")
    for t, d in targets:
        if (t, d) in done:
            continue
        a0 = d << t
        roots = candidate_roots(t, d, primes, args.bound, 40)
        found = None
        for q in roots[:12]:
            seeds = ([17] if t == 2 else []) + [q]
            found = witness2(t, seeds, d, gp_timeout=120, node_cap=400)
            if found:
                break
        if not found:
            val = int(cyclotomic_poly(2 * a0, x).subs(x, 2))
            fac = gp_factor_timeout(val, args.phi_timeout)
            if fac is None:
                print(f"t={t} d={d} Phi factor timeout ({val.bit_length()} bits)",
                      flush=True)
                mark_inconclusive((t, d))
                continue
            phi_roots = sorted(p for p in fac
                               if p > 3 and p not in roots
                               and pow(2, a0, p) == p - 1)
            print(f"t={t} d={d} Phi factored: {len(phi_roots)} roots", flush=True)
            for q in phi_roots:
                seeds = ([17] if t == 2 else []) + [q]
                found = witness2(t, seeds, d, gp_timeout=120, node_cap=400)
                if found:
                    break
            if not found and phi_roots:
                seeds = ([17] if t == 2 else []) + phi_roots[:6]
                found = witness2(t, seeds, d, gp_timeout=120, node_cap=400)
        if found:
            verify(found)
            records.append(found)
            args.output.write_text(json.dumps(records, indent=1) + "\n")
            print(f"t={t} d={d} EXCLUDED via {found['collision']}", flush=True)
        else:
            print(f"t={t} d={d} unresolved pass2", flush=True)
            mark_inconclusive((t, d))
    print(f"total records {len(records)}")


if __name__ == "__main__":
    main()
