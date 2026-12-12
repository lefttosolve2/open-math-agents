"""Merged retry of successor factorisations for INCOMPLETE_FACTOR a-values.

Workers walk closures with an in-memory cache (loaded snapshot, no file
writes) and return newly factored entries; the parent merges them into the
shared cache file.  This avoids the concurrent-save race of h1_retry_succ.py.
Usage: python3 h1_retry_succ2.py cache.json timeout a1,a2,...
"""
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed

from h1_ilp_extend import factor_2a1, factor_cached, load_cache, save_cache

ZS = [3, 5, 11, 139, 181, 199, 271]


def walk(args):
    a, timeout, cache_path = args
    cache = load_cache(cache_path)
    before = set(cache.keys())
    done = []
    try:
        seed = factor_2a1(a, timeout, cache, None)
        for z in ZS:
            closed = {q for q in seed if q != 2} | {z}
            work = list(closed)
            for r in factor_cached(z * z + 1, timeout, cache, None):
                if r != 2 and r not in closed:
                    closed.add(r); work.append(r)
            seen = set()
            while work:
                p = work.pop()
                if p in seen:
                    continue
                seen.add(p)
                for r in factor_cached(p + 1, timeout, cache, None):
                    if r != 2 and r not in closed:
                        closed.add(r); work.append(r)
            done.append(z)
        new = {k: cache[k] for k in cache.keys() - before}
        return a, True, done, new, None
    except Exception as exc:
        new = {k: cache[k] for k in cache.keys() - before}
        return a, False, done, new, str(exc)[:160]


if __name__ == "__main__":
    cache_path = sys.argv[1]
    timeout = float(sys.argv[2])
    avals = [int(s) for s in sys.argv[3].split(",")]
    cache = load_cache(cache_path)
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(walk, (a, timeout, cache_path)) for a in avals]
        for fut in as_completed(futs):
            a, ok, done, new, err = fut.result()
            cache.update(new)
            save_cache(cache_path, cache)
            print(f"a={a}: {'OK z='+str(done) if ok else 'FAIL z='+str(done)+' err='+str(err)} "
                  f"(+{len(new)} cache entries, total {len(cache)})", flush=True)
    print("final cache size", len(cache))
