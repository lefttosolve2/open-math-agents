"""Certified upper bound on the growth constant of polyiamonds (lambda_T).

Prints {"interval": ["2.85", "<U>"]} on its last line, where 2.85 is the refereed lower bound
(Bui 2023) and U is the upper bound certified here.  The argument is in README.md.

Polyiamonds with n >= 2 cells are the site animals of the honeycomb lattice with n sites, up to
translation (Bui 2023).  The honeycomb lattice is drawn as the brick wall: vertex (i, j) in Z^2,
horizontal neighbours (i - 1, j), (i + 1, j), and one vertical neighbour (i, j + 1) if i + j is
even, (i, j - 1) if i + j is odd.

A "type" is a marked vertex c together with a set F of forbidden vertices (c not in F).
G_tau(n) = number of connected vertex sets P with |P| = n, c in P, P disjoint from F (n >= 1),
and G_tau(0) = 1.  For n >= 1, with A = the neighbours of c that are not in F:

    G_tau(n) <= sum over n_1 + ... + n_k = n - 1 of prod_m G_{tau_m}(n_m),
    tau_m = (s_m, F + {c} + (A - {s_m})),  A = {s_1, ..., s_k}.

Forbidding fewer vertices only increases G, and lattice automorphisms do not change it, so each
tau_m may be replaced by its translate/mirror image, keeping only the forbidden vertices within
graph distance R of the marked vertex.  This closes the system on finitely many types.

Certificate: a rational x and rationals y_tau >= 1 with  y_tau >= 1 + x * prod_m y_{tau_m}  for
every type.  Then sum_n G_tau(n) x^n <= y_tau, so G_tau(n) <= y_tau x^(-n), and the growth
constant is at most 1/x.  The y_tau are found in floating point and then checked here in exact
integer arithmetic; nothing in the final check uses floating point.
"""
import itertools
import json
import sys
from fractions import Fraction

import numpy as np

R = 7                      # radius of the forbidden window kept in a type
UPPER = Fraction(35755, 10000)   # the certified upper bound U = 3.5755
LOWER = "2.85"             # refereed lower bound (Bui 2023), not certified here
X = 1 / UPPER              # x = 1/U, exact rational
D = 10 ** 15               # denominator for the rational y values


def nbrs(v):
    i, j = v
    return [(i - 1, j), (i + 1, j), (i, j + 1) if (i + j) % 2 == 0 else (i, j - 1)]


def make_ball(c):
    seen = {c: 0}
    frontier = [c]
    for d in range(1, R + 1):
        nxt = []
        for v in frontier:
            for w in nbrs(v):
                if w not in seen:
                    seen[w] = d
                    nxt.append(w)
        frontier = nxt
    return seen


BASE = {0: (0, 0), 1: (1, 0)}
BALL = {0: make_ball((0, 0)), 1: make_ball((1, 0))}


def canon(c, F):
    """Canonical form of the type (c, F): translate c to BASE[parity] by a translation
    (dx, dy) with dx + dy even (a lattice automorphism), drop forbidden vertices farther than R
    from the marked vertex, and take the smaller of the set and its mirror image
    (i, j) -> (2 * bx - i, j), which is also an automorphism fixing the marked vertex."""
    par = (c[0] + c[1]) % 2
    bx, by = BASE[par]
    dx, dy = bx - c[0], by - c[1]
    ball = BALL[par]
    G = tuple(sorted((u + dx, v + dy) for (u, v) in F if (u + dx, v + dy) in ball))
    M = tuple(sorted((2 * bx - u, v) for (u, v) in G))
    return (par, min(G, M))


def children(t):
    par, Fk = t
    c = BASE[par]
    F = set(Fk)
    A = [w for w in nbrs(c) if w not in F]
    return [canon(s, F | {c} | (set(A) - {s})) for s in A]


def root_types():
    """Every polyiamond with n >= 2 cells, as a honeycomb animal P, has a unique lowest
    (least j), then rightmost (largest i) vertex c.  Translated so that c = BASE[parity],
    P avoids every vertex of a lower row and every vertex of row 0 to the right of c."""
    roots = []
    for par in (0, 1):
        bx, by = BASE[par]
        F = [(u, v) for (u, v) in BALL[par] if v < by or (v == by and u > bx)]
        roots.append(canon((bx, by), F))
    return roots


def build():
    index, kids, todo = {}, [], []
    for r in root_types():
        if r not in index:
            index[r] = len(kids)
            kids.append(None)
            todo.append(r)
    while todo:
        t = todo.pop()
        row = []
        for ch in children(t):
            if ch not in index:
                index[ch] = len(kids)
                kids.append(None)
                todo.append(ch)
            row.append(index[ch])
        kids[index[t]] = row
    return index, kids


def float_fixed_point(kids, x, maxit=2_000_000):
    n = len(kids)
    C = np.full((n, 3), n, dtype=np.int64)       # index n is a constant 1
    for t, row in enumerate(kids):
        for k, ch in enumerate(row):
            C[t, k] = ch
    y = np.ones(n + 1)
    for _ in range(maxit):
        ny = 1.0 + x * y[C[:, 0]] * y[C[:, 1]] * y[C[:, 2]]
        if not np.isfinite(ny).all() or ny.max() > 1e12:
            raise SystemExit("iteration diverged: x is above the critical value")
        done = np.abs(ny - y[:n]).max() <= 1e-15 * ny.max()
        y[:n] = ny
        if done:
            return y[:n]
    raise SystemExit("iteration did not converge")


def main():
    index, kids = build()
    n = len(kids)
    print("radius", R, "types", n, file=sys.stderr)
    # floating point: the fixed point at a slightly larger x, so that the exact check at X has slack
    y = float_fixed_point(kids, float(X) * (1 + 2e-6))
    Y = [int(v * D) + 1 for v in y]               # rational y_t = Y[t] / D, rounded up
    P, Q = X.numerator, X.denominator
    # exact check of  Y_t / D >= 1 + (P / Q) * prod_c (Y_c / D)  for every type t, i.e.
    # Q * Y_t * D^m >= Q * D^(m+1) + P * D * prod_c Y_c,  m = number of children
    for t, row in enumerate(kids):
        m = len(row)
        prod = 1
        for ch in row:
            prod *= Y[ch]
        lhs = Q * Y[t] * D ** m
        rhs = Q * D ** (m + 1) + P * D * prod
        if lhs < rhs:
            raise SystemExit("certificate check failed at type %d" % t)
        if Y[t] < D:
            raise SystemExit("y below 1 at type %d" % t)
    roots = [index[r] for r in root_types()]
    print("checked %d inequalities exactly; x = %s; roots y = %s" %
          (n, X, [Y[r] / D for r in roots]), file=sys.stderr)
    up = UPPER
    up_s = str(up.numerator) + "/" + str(up.denominator) if up.denominator != 1 else str(up.numerator)
    print(json.dumps({"interval": [LOWER, up_s]}))


if __name__ == "__main__":
    main()
