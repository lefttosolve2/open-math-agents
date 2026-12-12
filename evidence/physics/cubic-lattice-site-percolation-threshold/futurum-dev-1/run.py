"""Certified lower bound for the site percolation threshold of Z^3.

Problem: https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold

The program proves  p_c^site(Z^3) >= P/Q = 129/500 = 0.258  by showing that at
p = P/Q the expected size of the open cluster of the origin is finite.
README.md contains the proof; the comments below name its lemmas (L1-L5).

Structure
  1. generate()   builds a finite linear system of inequalities
                      chi(s) <= 1 + sum_t M[s][t](p) * chi(t)
                  between "states" s = (R, F), using only the rules L1-L4.
  2. candidate()  uses floating point (NumPy) only to GUESS a positive vector x.
  3. verify()     checks in exact integer arithmetic that x_s >= 1 + sum_t M[s][t] x_t
                  for every state s at p = P/Q.  By L5 this proves chi(root) <= x_root.
Nothing computed in floating point is trusted: if the guess is bad, verify() fails
and the program exits with an error instead of printing an interval.

Python 3.12, standard library + NumPy.  No input, no network.
"""
import itertools
import json
import sys

import numpy as np

# ----------------------------------------------------------------------------
# Parameters.  P/Q is the value of p at which finiteness is proved (the claimed
# lower bound).  M_MAX and RHO only steer which (always valid) rules are applied;
# they affect the strength of the result, never its correctness.
# ----------------------------------------------------------------------------
P, Q = 129, 500          # p = 129/500 = 0.258
M_MAX = 3                # largest number of roots kept together in one state
RHO = 2                  # forbidden sites farther than RHO (L1 distance) from all roots are forgotten
DIM = 3

DIRS = []
for _i in range(DIM):
    for _s in (1, -1):
        _v = [0] * DIM
        _v[_i] = _s
        DIRS.append(tuple(_v))

# The 48 symmetries of Z^3 fixing the origin: coordinate permutations and sign changes.
SYMS = [(perm, signs)
        for perm in itertools.permutations(range(DIM))
        for signs in itertools.product((1, -1), repeat=DIM)]


def dist(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1]) + abs(a[2] - b[2])


def normalise(R, F):
    """Translate (R, F) so that the lexicographically smallest root is the origin."""
    m = min(R)
    return (tuple(sorted((v[0] - m[0], v[1] - m[1], v[2] - m[2]) for v in R)),
            tuple(sorted((v[0] - m[0], v[1] - m[1], v[2] - m[2]) for v in F)))


_canon_cache = {}


def canonical(R, F):
    """Canonical representative of (R, F) under translations and the 48 symmetries (L1)."""
    k0 = normalise(R, F)
    c = _canon_cache.get(k0)
    if c is not None:
        return c
    best = None
    for perm, signs in SYMS:
        k = normalise([tuple(signs[i] * v[perm[i]] for i in range(DIM)) for v in k0[0]],
                      [tuple(signs[i] * v[perm[i]] for i in range(DIM)) for v in k0[1]])
        if best is None or k < best:
            best = k
    _canon_cache[k0] = best
    return best


def partition(R):
    """Partition the root set R into groups of at most M_MAX roots.

    Any partition is valid for the cut rule L4; this particular one (connected
    components of the relation 'distance <= 2', chopped into chunks) is a heuristic.
    """
    R = sorted(R)
    comps = []
    seen = set()
    for r in R:
        if r in seen:
            continue
        comp = [r]
        seen.add(r)
        stack = [r]
        while stack:
            a = stack.pop()
            for b in R:
                if b not in seen and dist(a, b) <= 2:
                    seen.add(b)
                    comp.append(b)
                    stack.append(b)
        comps.append(sorted(comp))
    out = []
    for c in comps:
        while len(c) > M_MAX:
            base = c[0]
            c2 = sorted(c, key=lambda x: (dist(x, base), x))
            out.append(c2[:M_MAX])
            c = sorted(c2[M_MAX:])
        out.append(c)
    # safety: it really is a partition of R
    flat = sorted(x for g in out for x in g)
    assert flat == R and all(len(g) >= 1 for g in out)
    return out


def expand(state):
    """One inequality  chi(R,F) <= 1 + sum over terms  p^j (1-p)^(k-j) * chi(child).

    Returns (k, {(child, j): multiplicity}).
    """
    R, F = state
    occupied = set(R) | set(F)
    assert len(occupied) == len(R) + len(F)          # R and F are disjoint sets
    r = R[0]                                         # the root to be processed
    fresh = [c for c in ((r[0] + e[0], r[1] + e[1], r[2] + e[2]) for e in DIRS)
             if c not in occupied]
    k = len(fresh)
    rest = [x for x in R if x != r]
    terms = {}
    # L2 (split): condition on the states of the k fresh neighbours of r.
    for mask in range(1 << k):
        S = [fresh[i] for i in range(k) if (mask >> i) & 1]        # found open
        C = [fresh[i] for i in range(k) if not (mask >> i) & 1]    # found closed
        # L3 (remove): r now has no fresh neighbour; it contributes exactly 1
        # and joins the forbidden set.
        R2 = rest + S
        if not R2:
            continue
        F2 = list(F) + C + [r]
        # L4 (cut): each group sees all other roots as forbidden.
        for g in partition(R2):
            gset = set(g)
            Fg = F2 + [x for x in R2 if x not in gset]
            # L1 (monotonicity): forget forbidden sites far from the group.
            Fg = [f for f in Fg if any(dist(f, q) <= RHO for q in g)]
            child = canonical(g, Fg)
            key = (child, len(S))
            terms[key] = terms.get(key, 0) + 1
    return k, terms


def generate():
    root = canonical([(0, 0, 0)], [])
    index = {root: 0}
    order = [root]
    rows = []
    i = 0
    while i < len(order):
        k, terms = expand(order[i])
        row = []
        for (child, j), mult in terms.items():
            t = index.get(child)
            if t is None:
                t = len(order)
                index[child] = t
                order.append(child)
            row.append((t, j, k, mult))
        rows.append(row)
        i += 1
    return order, rows


def integer_matrix(rows):
    """Exact entries: M[s][t] = W[s][t] / DEN with integers W, DEN = Q^6."""
    DEN = Q ** 6
    W = []
    for row in rows:
        acc = {}
        for t, j, k, mult in row:
            assert 0 <= j <= k <= 6
            # p^j (1-p)^(k-j) = P^j (Q-P)^(k-j) / Q^k
            acc[t] = acc.get(t, 0) + mult * P ** j * (Q - P) ** (k - j) * Q ** (6 - k)
        W.append(acc)
    return W, DEN


def candidate(W, DEN):
    """Floating-point guess of a solution of x = 1 + M x.  NOT trusted."""
    n = len(W)
    ri = np.array([s for s, acc in enumerate(W) for _ in acc], dtype=np.int64)
    ci = np.array([t for acc in W for t in acc], dtype=np.int64)
    va = np.array([w / DEN for acc in W for w in acc.values()], dtype=np.float64)
    x = np.ones(n)
    prev = None
    for it in range(1, 400001):
        y = 1.0 + np.bincount(ri, weights=va * x[ci], minlength=n)
        d = y - x
        nd = float(np.abs(d).sum())
        x = y
        if nd <= 1e-12 * float(x.sum()):
            break
        # geometric extrapolation of the dominant mode (only speeds up the guess)
        if it % 100 == 0 and prev is not None and 0.0 < nd < prev:
            ratio = nd / prev
            if ratio < 0.999999:
                x = x + d * (ratio / (1.0 - ratio))
        prev = nd
    return x, it


def verify(W, DEN, X, D):
    """Exact check of  X_s/D >= 1 + sum_t (W[s][t]/DEN) X_t/D  for all s."""
    for s, acc in enumerate(W):
        if X[s] <= 0:
            return False
        rhs = DEN * D
        for t, w in acc.items():
            rhs += w * X[t]
        if DEN * X[s] < rhs:
            return False
    return True


def main():
    order, rows = generate()
    W, DEN = integer_matrix(rows)
    n = len(order)
    nnz = sum(len(a) for a in W)
    x, its = candidate(W, DEN)
    D = 10 ** 9
    X = [int(v * (1.0 + 1e-6) * D) + 1 for v in x]      # rounded up, with slack
    if not verify(W, DEN, X, D):
        print("verification FAILED: no interval certified", file=sys.stderr)
        sys.exit(1)
    print("states: %d, nonzero coefficients: %d, float iterations: %d" % (n, nnz, its))
    print("exact check passed at p = %d/%d: E[|C(0)| | 0 open] <= %d/%d (about %.3f)"
          % (P, Q, X[0], D, X[0] / D))
    # Upper end 1/2: Campanino-Russo (1985), as allowed by the problem brief.
    print(json.dumps({"interval": ["%d/%d" % (P, Q), "1/2"]}))


main()
