"""Deep ECM on the stubborn Phi pieces behind the 513..1024 residue.

Parses still-unresolved (z, a, piece) triples from the segmented-AP log,
runs GP ECM at B1 = 1e9 then 1e10 on each distinct piece, and cascades
each survivor z with any roots found.  Found prime factors are saved to
h1_residue_factors.json (separate from the shared cache to avoid races
with the running GP prefactor, which rewrites that cache from memory).
"""
import json
import re
import subprocess
from pathlib import Path

from sympy import cyclotomic_poly, isprime, symbols

from h1_partial_witness import cascade, seed_primes, verify_record
from h2_fixed_repeated_scan import factors

x = symbols("x")
OUT = Path("experiments/reports/h1_sparse_witness_513_1024.json")
FACTORS = Path("experiments/reports/h1_residue_factors.json")


def ecm_try(n, b1, timeout, curves=300):
    # NOTE: the local GP/PARI build has no ecm() function; use gmp-ecm.
    import os
    env = dict(os.environ, OMP_NUM_THREADS="1")
    try:
        r = subprocess.run(["/opt/homebrew/bin/ecm", "-c", str(curves), str(b1)],
                           input=str(n), capture_output=True, text=True,
                           timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        return None
    import re as _re
    for tok in _re.findall(r"\d+", r.stdout):
        f = int(tok)
        if 1 < f < n and n % f == 0:
            return f
    return None


def deep_ecm_roots(val):
    roots = []
    rest = val
    for b1, to in [(10**6, 600), (10**7, 1200), (10**8, 2400)]:
        for _ in range(3):
            f = ecm_try(rest, b1, to)
            if not f:
                break
            if factors(f, 60) != {f: 1}:
                break
            roots.append(f)
            rest //= f
            if rest == 1:
                return roots, rest
            if isprime(rest):
                roots.append(rest)
                return roots, 1
        if rest == 1:
            break
    return roots, rest


def main():
    cache = {int(k): {int(p): e for p, e in v.items()}
             for k, v in json.load(open("experiments/reports/h1_factor_cache.json")).items()}
    residue = {}
    for line in open("experiments/reports/h1_ap_segmented.log"):
        m = re.match(r"a=(\d+) piece d=(\d+):", line)
        if m and "AP roots" in line and ": []" in line:
            residue.setdefault(int(m.group(1)), int(m.group(2)))
    # z survivors per a from still-unresolved lines
    zs_by_a = {}
    for line in open("experiments/reports/h1_ap_segmented.log"):
        m = re.match(r"z=(\d+) a=(\d+) still unresolved", line)
        if m:
            zs_by_a.setdefault(int(m.group(2)), set()).add(int(m.group(1)))
    print(f"{len(residue)} residue pieces: {sorted(residue.items())}", flush=True)

    found_factors = {}
    if FACTORS.exists():
        found_factors = json.loads(FACTORS.read_text())
    records = json.loads(OUT.read_text()) if OUT.exists() else []
    done = {(r["z"], r["a"]) for r in records}

    for a in sorted(residue):
        d_piece = residue[a]
        val = int(cyclotomic_poly(d_piece, x).subs(x, 2))
        roots = []
        if str(val) in found_factors:
            roots = [int(p) for p in found_factors[str(val)]]
        else:
            roots, rest = deep_ecm_roots(val)
            if roots:
                found_factors[str(val)] = roots
                FACTORS.write_text(json.dumps(found_factors, indent=1))
            print(f"a={a} d={d_piece}: ECM roots={roots} cofactor_bits="
                  f"{rest.bit_length() if rest > 1 else 0}", flush=True)
        seeds, _ = seed_primes(a, cache)
        all_seeds = sorted(set(seeds) | set(roots))
        for z in sorted(zs_by_a.get(a, [])):
            if (z, a) in done:
                continue
            rec = cascade(z, all_seeds, gp_timeout=20, node_cap=600)
            if rec:
                rec["a"] = a
                verify_record(rec, a)
                records.append(rec)
                done.add((z, a))
                OUT.write_text(json.dumps(records, indent=1) + "\n")
                print(f"EXCLUDED z={z} a={a} via {rec['collision']}", flush=True)
            else:
                print(f"z={z} a={a} still unresolved", flush=True)
    print(f"total {len(records)}")


if __name__ == "__main__":
    main()
