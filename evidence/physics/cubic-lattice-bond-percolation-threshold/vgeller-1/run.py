"""Certified lower bound for the bond percolation threshold of the simple cubic lattice: p_c >= 2209/10000.

Problem: cubic-lattice-bond-percolation-threshold (https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold).

Argument (README.md has the proofs):
  If the origin is joined to distance n by open edges, then a SHORTEST open path gamma from 0 to distance n exists.
  It is a self-avoiding walk (SAW) of length m >= n, and it is a geodesic of the open graph, so:
    (a) every chord of gamma is closed (a lattice edge between path vertices gamma_i, gamma_j with |i - j| >= 2);
    (b) no vertex w off the path has open edges to two path vertices gamma_i, gamma_j with |i - j| >= 3.
  For a fixed SAW these events concern disjoint sets of edges, which gives
    P(gamma is such a path) <= p^m (1-p)^chords(gamma) * prod_{w off gamma} (1-p^2)^G(w),
  where G(w) counts the consecutive path-neighbours of w at index distance >= 3.
  A relaxation that only looks at the last TAU+1 path vertices bounds this from above by a product of step
  weights that depends only on the last TAU steps (a "window"). Hence
    P(0 <-> distance n) <= sum_{m>=n} C (p * lambda)^m,
  where lambda bounds the spectral radius of the finite nonnegative transfer matrix T(p) on windows.
  A Collatz-Wielandt certificate (a positive vector V with p (T V)_i < V_i for every window class i), checked here
  in exact integer arithmetic, gives p * rho(T(p)) < 1.  Then theta(p) = 0, so p_c >= p.
The upper end 3473/10000 > 2 sin(pi/18) is the known bound (Yu and Wierman 2021), quoted from the problem statement,
not computed here.
Prints {"interval": ["2209/10000", "3473/10000"]} on its last line.
"""
import itertools
import json
import sys
import time
from fractions import Fraction as Fr
from math import lcm

TAU = 10                       # window: the last TAU steps (TAU+1 vertices)
P0 = Fr(2209, 10000)           # the certified lower bound
UPPER = "3473/10000"           # quoted upper bound (> 2 sin(pi/18) = 0.34729...)

DIRS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def symmetries():
    """The 48 lattice symmetries fixing the origin, as permutations of the 6 step directions."""
    idx = {d: i for i, d in enumerate(DIRS)}
    out = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((1, -1), repeat=3):
            m = []
            for d in DIRS:
                v = [0, 0, 0]
                for ax in range(3):
                    v[perm[ax]] = signs[ax] * d[ax]
                m.append(idx[tuple(v)])
            out.append(tuple(m))
    assert len(set(out)) == 48
    return out


SYM = symmetries()


def canon(state):
    return min(tuple(g[d] for d in state) for g in SYM)


def positions(state):
    x = y = z = 0
    pts = [(0, 0, 0)]
    for d in state:
        dx, dy, dz = DIRS[d]
        x += dx
        y += dy
        z += dz
        pts.append((x, y, z))
    return pts


def adj(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1]) + abs(a[2] - b[2]) == 1


def step_exponents(W, v):
    """The step rule.  W = the window (oldest first; W[-1] is the current end), v = the new vertex (not in W).
    Returns (c, s, r); the step weight is p * (1-p)^c * (1-p^2)^(s - r).
      c: chords inside the window: W[k] ~ v for k <= len(W) - 2;
      s: shortcut factors assigned now: neighbours w of v outside W whose latest window neighbour W[k]
         is at index distance >= 3 from v;
      r: refunds: consecutive pairs (in index order) of window neighbours of v at index distance >= 3.
         (Exactly the pairs for which a factor was assigned earlier with w = v, if both are still visible.)"""
    T = len(W) - 1
    wset = set(W)
    c = sum(1 for k in range(T) if adj(W[k], v))
    s = 0
    for (dx, dy, dz) in DIRS:
        w = (v[0] + dx, v[1] + dy, v[2] + dz)
        if w in wset:
            continue
        ks = [k for k in range(T + 1) if adj(W[k], w)]
        if ks and (T + 1) - max(ks) >= 3:
            s += 1
    K = [k for k in range(T + 1) if adj(W[k], v)]
    r = sum(1 for a, b in zip(K, K[1:]) if b - a >= 3)
    return c, s, r


def transitions(state):
    W = positions(state)
    end = W[-1]
    wset = set(W)
    out = []
    for d in range(6):
        dx, dy, dz = DIRS[d]
        v = (end[0] + dx, end[1] + dy, end[2] + dz)
        if v in wset:                      # self-avoiding inside the window
            continue
        c, s, r = step_exponents(W, v)
        out.append((state[1:] + (d,), c, s - r))
    return out


def build(tau):
    """Window classes (orbits of tau-step SAWs under the 48 symmetries) reachable from a straight rod, with the
    transitions of one representative: [(target class, c, e)]."""
    start = canon(tuple([0] * tau))
    index = {start: 0}
    reps = [start]
    trans = []
    i = 0
    while i < len(reps):
        row = []
        for (t, c, e) in transitions(reps[i]):
            cs = canon(t)
            j = index.get(cs)
            if j is None:
                j = index[cs] = len(reps)
                reps.append(cs)
            row.append((j, c, e))
        trans.append(row)
        i += 1
    return reps, trans


def count_saws(n):
    """Number of n-step SAWs from the origin (first step fixed to +x, times 6)."""
    seen = {(0, 0, 0), (1, 0, 0)}
    cnt = 0

    def rec(x, depth):
        nonlocal cnt
        if depth == n:
            cnt += 1
            return
        for (dx, dy, dz) in DIRS:
            y = (x[0] + dx, x[1] + dy, x[2] + dz)
            if y not in seen:
                seen.add(y)
                rec(y, depth + 1)
                seen.discard(y)
    rec((1, 0, 0), 1)
    return 6 * cnt


def brute_selftest(m, taus, p):
    """Checks the step rule against the exact bound on every SAW of length m: for every SAW,
    relaxed exponents give a weight >= p^m (1-p)^(all chords) prod_w (1-p^2)^G(w)  (proof in README)."""
    def add(a, d):
        return (a[0] + d[0], a[1] + d[1], a[2] + d[2])
    path = [(0, 0, 0)]
    seen = {(0, 0, 0)}
    checked = 0

    def check():
        idx = {x: i for i, x in enumerate(path)}
        tc = sum(1 for i, x in enumerate(path) for d in DIRS if add(x, d) in idx and idx[add(x, d)] >= i + 2)
        tg = 0
        for w in set(add(x, d) for x in path for d in DIRS) - set(path):
            ks = sorted(idx[add(w, d)] for d in DIRS if add(w, d) in idx)
            tg += sum(1 for a, b in zip(ks, ks[1:]) if b - a >= 3)
        for tau in taus:
            rc = rs = 0
            for j in range(1, len(path)):
                c, s, r = step_exponents(path[max(0, j - 1 - tau): j], path[j])
                rc += c
                rs += s - r
            lhs = (1 - p) ** rc * (1 - p * p) ** rs
            rhs = (1 - p) ** tc * (1 - p * p) ** tg
            assert lhs >= rhs, ("relaxation fails", path, tau)

    def rec():
        nonlocal checked
        if len(path) == m + 1:
            check()
            checked += 1
            return
        for d in DIRS:
            y = add(path[-1], d)
            if y not in seen:
                path.append(y)
                seen.add(y)
                rec()
                path.pop()
                seen.discard(y)
    rec()
    return checked


def power_vector(trans, p, iters=400):
    """Float power iteration (only proposes the certificate vector; nothing is decided in floating point)."""
    q1, q2 = 1 - float(p), 1 - float(p) ** 2
    rows = [[(j, q1 ** c * q2 ** e) for (j, c, e) in row] for row in trans]
    v = [1.0] * len(rows)
    for it in range(iters):
        w = [sum(v[j] * x for (j, x) in row) for row in rows]
        m = max(w)
        nv = [x / m for x in w]
        hi = max(a / b for a, b in zip(w, v))
        lo = min(a / b for a, b in zip(w, v))
        v = nv
        if hi - lo < 1e-12 * hi:
            break
    return v, lo, hi, it + 1


def main():
    t0 = time.time()
    log = lambda *a: print(*a, file=sys.stderr, flush=True)
    n7 = brute_selftest(6, (2, 3, 4, 5), P0)
    log("self-test: relaxed weight >= exact bound on all %d SAWs of length 6 (windows 2..5), %.1f s" % (n7, time.time() - t0))
    reps, trans = build(TAU)
    log("window classes: %d (tau = %d), %.1f s" % (len(reps), TAU, time.time() - t0))
    # completeness: the classes reached from the rod are all tau-step SAWs
    total = 0
    for rep in reps:
        stab = sum(1 for g in SYM if tuple(g[d] for d in rep) == rep)
        total += 48 // stab
    c_tau = count_saws(TAU)
    log("orbit sizes sum to %d; number of %d-step SAWs: %d, %.1f s" % (total, TAU, c_tau, time.time() - t0))
    assert total == c_tau, "the reached classes are not all windows"
    # certificate vector
    v, lo, hi, its = power_vector(trans, P0)
    log("power iteration: rho(T(p0)) in [%.9f, %.9f] (float, %d iterations); p0*hi = %.7f, %.1f s"
        % (lo, hi, its, float(P0) * hi, time.time() - t0))
    V = [max(1, int(round(x * 2 ** 52))) for x in v]
    # exact check: P0 * sum_j T_ij V_j < V_i for every class i, with T_ij = (1-p)^c (1-p^2)^e
    es = sorted(set(e for row in trans for (_, _, e) in row))
    cs = sorted(set(c for row in trans for (_, c, _) in row))
    weight = {(c, e): (1 - P0) ** c * (1 - P0 * P0) ** e for c in cs for e in es}
    den = 1
    for w in weight.values():
        den = lcm(den, w.denominator)
    W = {k: w.numerator * (den // w.denominator) for k, w in weight.items()}   # integer weights, scaled by den
    a, b = P0.numerator, P0.denominator
    worst = 0.0
    for i, row in enumerate(trans):
        s = 0
        for (j, c, e) in row:
            s += W[(c, e)] * V[j]
        lhs, rhs = a * s, b * den * V[i]
        assert lhs < rhs, ("Collatz-Wielandt inequality fails at class", i)
        worst = max(worst, lhs / rhs)
    log("exact check passed for all %d classes: p0 * (T V)_i < V_i (largest ratio %.7f), %.1f s"
        % (len(trans), worst, time.time() - t0))
    print(json.dumps({"interval": [str(P0), UPPER]}))


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
