"""Stream 2 driver: H1 targeted ILP with a shared on-disk factorisation cache.

Logic identical to h1_targeted_ilp.solve_one (closure of {z} U factors(2^a+1)
under simple successors and z^2+1; columns (z,2) fixed + (p,1); exact
valuation + dyadic rows; no box, no width cap), except:
  - factorisations are cached on disk (JSON) and shared across z (the
    factorisation of 2^a+1 and of every successor p+1 is z-independent
    once p is in the closure);
  - 2^a+1 is factored algebraically as prod_{d|2a, d not| a} Phi_d(2),
    each cyclotomic value factored separately via GP (reused across a);
  - per-factor GP timeout is a CLI parameter; a timeout marks the
    instance INCOMPLETE_FACTOR, never INFEASIBLE.

Usage: python3 h1_ilp_extend.py amin amax z1,z2,... cache.json timeout [outfile.json]
Control: (z,a)=(3,1) must return n=90.
"""
import json
import os
import re
import subprocess
import sys
import time


class FactorTimeout(Exception):
    pass


def load_cache(path):
    if os.path.exists(path):
        with open(path) as fh:
            raw = json.load(fh)
        return {int(k): {int(p): e for p, e in v.items()} for k, v in raw.items()}
    return {}


def save_cache(path, cache):
    tmp = path + f".tmp{os.getpid()}"
    with open(tmp, "w") as fh:
        json.dump({str(k): {str(p): e for p, e in v.items()} for k, v in cache.items()}, fh)
    os.replace(tmp, path)


def gp_factor(n, timeout):
    r = subprocess.run(["gp", "-q", "-s", "1000000000"],
                       input=f"print(factor({n}))\nquit\n",
                       capture_output=True, text=True, timeout=timeout)
    out = {}
    for row in r.stdout.strip().strip("[]").split(";"):
        nums = re.findall(r"-?\d+", row)
        if len(nums) == 2:
            out[int(nums[0])] = int(nums[1])
    prod = 1
    for p, e in out.items():
        prod *= p ** e
    if prod != n or not out:
        raise FactorTimeout(f"verification failed ({len(str(n))} digits)")
    return out


def factor_cached(n, timeout, cache, cache_path):
    if n == 1:
        return {}
    if n in cache:
        return dict(cache[n])
    try:
        out = gp_factor(n, timeout)
    except Exception as exc:
        raise FactorTimeout(f"gp timeout/failure for {len(str(n))}-digit n: {exc}")
    cache[n] = dict(out)
    if cache_path is not None:
        save_cache(cache_path, cache)
    return out


def factor_2a1(a, timeout, cache, cache_path):
    """Factor 2^a+1 through its cyclotomic factors Phi_d(2), d|2a, d not| a."""
    from sympy import cyclotomic_poly, divisors, symbols
    x = symbols("x")
    out = {}
    for d in divisors(2 * a):
        d = int(d)
        if a % d == 0:
            continue
        val = int(cyclotomic_poly(d, x).subs(x, 2))
        if os.environ.get("H1_CACHE_ONLY_2A1") and val not in cache:
            raise FactorTimeout(f"Phi_{d}(2) not in cache")
        for p, e in factor_cached(val, timeout, cache, cache_path).items():
            out[p] = out.get(p, 0) + e
    prod = 1
    for p, e in out.items():
        prod *= p ** e
    assert prod == 2 ** a + 1
    return out


def dyadic_cost(pe):
    p, e = pe
    v = p ** e + 1
    return (v & -v).bit_length() - 1


def solve_one(z, a, timeout, cache, cache_path, cp_limit=30.0):
    from ortools.sat.python import cp_model
    # closure
    seed = factor_2a1(a, timeout, cache, cache_path)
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
    closure = sorted(closed)
    columns = [(z, 2)] + [(p, 1) for p in closure if p != z]
    seed_fac = {p: e for p, e in seed.items() if p != 2}
    model = cp_model.CpModel()
    xv = {pe: model.NewBoolVar(f"x_{pe[0]}_{pe[1]}") for pe in columns}
    model.Add(xv[(z, 2)] == 1)
    coeffs = {q: {} for q in closure}
    for (p, e) in columns:
        for q, v in factor_cached(p ** e + 1, timeout, cache, cache_path).items():
            if q == 2:
                continue
            assert q in coeffs, f"closure missed {q} from {p}^{e}+1"
            coeffs[q][(p, e)] = coeffs[q].get((p, e), 0) + v
        coeffs[p][(p, e)] = coeffs[p].get((p, e), 0) - e
    for q in closure:
        model.Add(sum(c * xv[pe] for pe, c in coeffs[q].items()) == -seed_fac.get(q, 0))
    model.Add(sum(dyadic_cost(pe) * xv[pe] for pe in columns) == a + 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = cp_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    name = solver.StatusName(status)
    sol = None
    if name == "OPTIMAL" and solver.Value(xv[(z, 2)]) == 1:
        sol = sorted(pe for pe in columns if solver.Value(xv[pe]))
    return name, sol, len(closure)


def main():
    amin, amax = int(sys.argv[1]), int(sys.argv[2])
    zs = [int(s) for s in sys.argv[3].split(",")]
    cache_path = sys.argv[4]
    timeout = float(sys.argv[5])
    outfile = sys.argv[6] if len(sys.argv) > 6 else None
    cache = load_cache(cache_path)
    # control
    name, sol, _ = solve_one(3, 1, timeout, cache, cache_path)
    assert name == "OPTIMAL" and sol == [(3, 2), (5, 1)], (name, sol)
    n90 = 2  # binary component 2^a with a=1
    for p, e in sol:
        n90 *= p ** e
    assert n90 == 90
    print("control (3,1) -> n=90 OK", flush=True)
    results = {}
    if outfile and os.path.exists(outfile):
        results = json.load(open(outfile))
    for z in zs:
        t0 = time.time()
        entry = results.setdefault(str(z), {})
        for a in range(amin, amax + 1):
            if entry.get(str(a)) == "INFEASIBLE":
                continue
            try:
                name, sol, nc = solve_one(z, a, timeout, cache, cache_path)
            except FactorTimeout as exc:
                name, sol, nc = "INCOMPLETE_FACTOR", None, -1
                print(f"z={z} a={a}: INCOMPLETE_FACTOR ({exc})", flush=True)
            if sol is not None:
                print(f"SOLUTION z={z} a={a}: {sol}", flush=True)
                entry[str(a)] = {"status": name, "sol": sol}
            else:
                entry[str(a)] = name
                if name != "INFEASIBLE":
                    print(f"z={z} a={a}: {name} (closure {nc})", flush=True)
            if outfile:
                with open(outfile, "w") as fh:
                    json.dump(results, fh, indent=1)
        bad = {a: s for a, s in entry.items() if s != "INFEASIBLE"}
        print(f"z={z}: a in [{amin},{amax}] non-INFEASIBLE: {bad} ({time.time()-t0:.0f}s)", flush=True)
    print("DONE")


if __name__ == "__main__":
    main()
