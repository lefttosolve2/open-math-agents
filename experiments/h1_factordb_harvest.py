"""Harvest known factorisations of missing Phi_d(2) pieces from FactorDB.

FactorDB is discovery only: every claimed factorisation is verified
locally (product == piece, each factor GP-prime via
h2_fixed_repeated_scan.factors) before entering the shared cache.
Fully-factored (FF) pieces are merged into h1_factor_cache.json;
partial factorisations are saved separately as seed-root hints.
"""
import json
import subprocess
import sys
from math import prod
from pathlib import Path

from sympy import cyclotomic_poly, divisors, symbols

sys.path.insert(0, "experiments")
from h2_fixed_repeated_scan import factors

x = symbols("x")
CACHE = Path("experiments/reports/h1_factor_cache.json")


def load_cache():
    return {int(k): {int(p): int(e) for p, e in v.items()}
            for k, v in json.loads(CACHE.read_text()).items()}


def save_cache(cache):
    tmp = CACHE.with_suffix(".json.tmp_factordb")
    tmp.write_text(json.dumps({str(k): {str(p): e for p, e in v.items()}
                               for k, v in cache.items()}))
    tmp.replace(CACHE)


def query_factordb(n):
    for _ in range(2):
        try:
            r = subprocess.run(["curl", "-sk", f"https://factordb.com/api?query={n}"],
                               capture_output=True, text=True, timeout=120)
            data = json.loads(r.stdout)
            return data
        except Exception:
            continue
    return None


def main():
    cache = load_cache()
    missing = {}
    for a in range(321, 513):
        for d in divisors(2 * a):
            d = int(d)
            if a % d == 0:
                continue
            v = int(cyclotomic_poly(d, x).subs(x, 2))
            if v not in cache:
                missing[d] = v
    print(f"{len(missing)} missing pieces", flush=True)
    partial = {}
    if Path("experiments/reports/h1_factordb_partial.json").exists():
        partial = json.loads(Path("experiments/reports/h1_factordb_partial.json").read_text())
    done_ff = 0
    for d in sorted(missing):
        v = missing[d]
        data = query_factordb(v)
        if not data:
            print(f"d={d}: query failed", flush=True)
            continue
        status = data.get("status")
        facs = [(int(f), int(e)) for f, e in data.get("factors", [])]
        verified = {}
        ok = True
        for p, e in facs:
            if v % p**e:
                ok = False
                break
            if factors(p, 60) != {p: 1}:
                ok = False
                break
            verified[p] = e
        if ok and prod(p**e for p, e in verified.items()) == v:
            cache[v] = verified
            save_cache(cache)
            done_ff += 1
            print(f"d={d}: FF verified ({len(verified)} factors)", flush=True)
        elif ok and verified:
            partial[str(v)] = {str(p): e for p, e in verified.items()}
            Path("experiments/reports/h1_factordb_partial.json").write_text(
                json.dumps(partial, indent=1))
            print(f"d={d}: partial status={status} ({len(verified)} prime factors)",
                  flush=True)
        else:
            print(f"d={d}: status={status} verification failed ({len(facs)} claimed)",
                  flush=True)
    print(f"FF merged: {done_ff}; cache size now {len(cache)}; partial pieces {len(partial)}")


if __name__ == "__main__":
    main()
