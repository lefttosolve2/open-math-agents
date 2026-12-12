"""Retry successor factorisations for the 12 extra INCOMPLETE_FACTOR a-values
(321..512 range) whose 2^a+1 pieces are cached but a successor p+1 timed out
at 20s.  For each a (parallel over a), walk the closure for every survivor z
with a 600s GP timeout per factor, merging successes into the shared cache.
Usage: python3 h1_retry_succ.py cache.json timeout
"""
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed

from h1_ilp_extend import factor_2a1, factor_cached, load_cache, save_cache, FactorTimeout

EXTRA = [356, 388, 408, 424, 431, 433, 448, 451, 452, 472, 477, 500]
ZS = [3, 5, 11, 139, 181, 199, 271]


def walk(a_timeout):
    a, timeout, cache_path = a_timeout
    cache = load_cache(cache_path)
    done = []
    try:
        seed = factor_2a1(a, timeout, cache, cache_path)
        for z in ZS:
            closed = {q for q in seed if q != 2} | {z}
            work = list(closed)
            for r in factor_cached(z * z + 1, timeout, cache, cache_path):
                if r != 2 and r not in closed:
                    closed.add(r); work.append(r)
            seen = set()
            while work:
                p = work.pop()
                if p in seen:
                    continue
                seen.add(p)
                for r in factor_cached(p + 1, timeout, cache, cache_path):
                    if r != 2 and r not in closed:
                        closed.add(r); work.append(r)
            done.append(z)
        return a, True, done, None
    except Exception as exc:
        return a, False, done, str(exc)[:160]


if __name__ == "__main__":
    cache_path = sys.argv[1]
    timeout = float(sys.argv[2])
    # note: workers share the cache file; concurrent saves use os.replace in
    # save_cache, and each worker re-loads at start of its a.  Race risk is
    # limited to losing a concurrent success entry, never corruption.
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(walk, (a, timeout, cache_path)) for a in EXTRA]
        for fut in as_completed(futs):
            a, ok, done, err = fut.result()
            print(f"a={a}: {'CLOSURE OK for z='+str(done) if ok else 'FAIL after z='+str(done)+' err='+str(err)}", flush=True)
    print("cache size now", len(load_cache(cache_path)))
