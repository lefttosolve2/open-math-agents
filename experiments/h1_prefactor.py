"""Parallel pre-factorisation of Phi_d(2) pieces needed for 2^a+1, a in [amin,amax].

Jobs: distinct d with d | 2a, d not | a for some a in range, whose Phi_d(2)
value is not already in the shared cache.  8 workers, GP timeout per job;
results merged into the cache JSON.  Timeout jobs are reported, not cached.
Usage: python3 h1_prefactor.py amin amax cache.json timeout
"""
import json
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed

from sympy import cyclotomic_poly, divisors, symbols

from h1_ilp_extend import gp_factor, load_cache, save_cache, FactorTimeout


def job(d_timeout):
    d, timeout = d_timeout
    x = symbols("x")
    val = int(cyclotomic_poly(d, x).subs(x, 2))
    try:
        return d, val, gp_factor(val, timeout), None
    except Exception as exc:
        return d, val, None, str(exc)[:100]


if __name__ == "__main__":
    amin, amax = int(sys.argv[1]), int(sys.argv[2])
    cache_path = sys.argv[3]
    timeout = float(sys.argv[4])
    cache = load_cache(cache_path)
    x = symbols("x")
    ds = set()
    for a in range(amin, amax + 1):
        for d in divisors(2 * a):
            d = int(d)
            if a % d != 0:
                ds.add(d)
    jobs = []
    for d in sorted(ds):
        val = int(cyclotomic_poly(d, x).subs(x, 2))
        if val not in cache:
            jobs.append((d, timeout))
    print(f"a in [{amin},{amax}]: {len(ds)} distinct d, {len(jobs)} uncached Phi_d(2) jobs, timeout {timeout}s", flush=True)
    done = timeouts = 0
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(job, j) for j in jobs]
        for fut in as_completed(futs):
            d, val, fac, err = fut.result()
            if fac is not None:
                cache[val] = fac
                done += 1
                save_cache(cache_path, cache)
            else:
                timeouts += 1
                print(f"  TIMEOUT d={d} ({len(str(val))} digits): {err}", flush=True)
    print(f"factored {done}, timeouts {timeouts}, cache size {len(cache)}")
