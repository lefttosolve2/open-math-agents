"""Parallel FactorDB harvest of Phi_d(2) pieces for a in [amin, amax].

Like h1_factordb_harvest.py but concurrent curl workers and an FF backup
file (h1_factordb_ff.json) independent of the shared cache.  Every claimed
factorisation is locally verified (product + GP primality) before use.
"""
import argparse
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import prod
from pathlib import Path

from sympy import cyclotomic_poly, divisors, symbols

sys.path.insert(0, "experiments")
from h2_fixed_repeated_scan import factors

x = symbols("x")
CACHE = Path("experiments/reports/h1_factor_cache.json")
FF_FILE = Path("experiments/reports/h1_factordb_ff.json")
PARTIAL_FILE = Path("experiments/reports/h1_factordb_partial.json")


def load_json_map(path):
    if path.exists():
        return {int(k): {int(p): int(e) for p, e in v.items()}
                for k, v in json.loads(path.read_text()).items()}
    return {}


def dump_map(path, m):
    tmp = path.with_suffix(".tmp_harvest")
    tmp.write_text(json.dumps({str(k): {str(p): e for p, e in v.items()}
                               for k, v in m.items()}))
    tmp.replace(path)


def query(n):
    for _ in range(2):
        try:
            r = subprocess.run(["curl", "-sk", f"https://factordb.com/api?query={n}"],
                               capture_output=True, text=True, timeout=180)
            return json.loads(r.stdout)
        except Exception:
            continue
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--amin", type=int, default=513)
    parser.add_argument("--amax", type=int, default=1024)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()

    cache = load_json_map(CACHE)
    ff_backup = load_json_map(FF_FILE)
    for k, v in ff_backup.items():
        cache.setdefault(k, v)
    partial = {}
    if PARTIAL_FILE.exists():
        partial = json.loads(PARTIAL_FILE.read_text())

    missing = {}
    for a in range(args.amin, args.amax + 1):
        for d in divisors(2 * a):
            d = int(d)
            if a % d == 0:
                continue
            v = int(cyclotomic_poly(d, x).subs(x, 2))
            if v not in cache:
                missing[d] = v
    print(f"{len(missing)} missing pieces for a in [{args.amin},{args.amax}]",
          flush=True)

    todo = [(d, v) for d, v in sorted(missing.items())]
    merged = 0
    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(query, v): (d, v) for d, v in todo}
        for fut in as_completed(futs):
            d, v = futs[fut]
            data = fut.result()
            if not data:
                print(f"d={d}: query failed", flush=True)
                continue
            facs = [(int(f), int(e)) for f, e in data.get("factors", [])]
            verified = {}
            ok = bool(facs)
            for p, e in facs:
                try:
                    prime_ok = factors(p, 60) == {p: 1}
                except Exception:
                    prime_ok = False
                if v % p**e or not prime_ok:
                    ok = False
                    break
                verified[p] = e
            if ok and prod(p**e for p, e in verified.items()) == v:
                cache[v] = verified
                ff_backup[v] = verified
                dump_map(CACHE, cache)
                dump_map(FF_FILE, ff_backup)
                merged += 1
                print(f"d={d}: FF verified ({len(verified)} factors)", flush=True)
            elif ok and verified:
                partial[str(v)] = {str(p): e for p, e in verified.items()}
                PARTIAL_FILE.write_text(json.dumps(partial, indent=1))
                print(f"d={d}: partial ({len(verified)} factors)", flush=True)
            else:
                print(f"d={d}: status={data.get('status')} unverified", flush=True)
    print(f"merged {merged}; cache {len(cache)}; partial {len(partial)}")


if __name__ == "__main__":
    main()
