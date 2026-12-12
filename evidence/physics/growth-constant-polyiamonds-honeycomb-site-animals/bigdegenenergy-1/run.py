"""Certified radius-six depth-first-search upper bound for polyiamonds."""
import json
import sys
from fractions import Fraction
from math import prod
from time import perf_counter_ns

import numpy as np

O = (0, 0, 0)
RADIUS = 6
D = 10**6               # Grid for generating-function values
A = 10_000              # Test x = A / b
CAP = 8 * D
ITER_LIMIT = 500


def neighbors(p):
    i, j, k = p
    d = 2 * k - 1
    return ((i, j, 1-k), (i+d, j, 1-k), (i, j+d, 1-k))


N = neighbors(O)


def child_frame(u, p):
    """Graph automorphism moving N[u] to O and O to N[0]."""
    i, j, _ = N[u]
    a, b, k = p
    a, b, k = i-a, j-b, 1-k
    for _ in range((-u) % 3):
        a, b = -a-b-k, a
    return (a, b, k)


def recurrences():
    ball = {O}
    for _ in range(RADIUS):
        ball |= {q for p in ball for q in neighbors(p)}
    points = sorted(ball - {O})
    bit = {p: 1 << i for i, p in enumerate(points)}
    nbit = [bit[p] for p in N]
    subsets = [tuple(j for j in range(3) if s & (1 << j)) for s in range(8)]
    for j in range(3):
        assert child_frame(j, N[j]) == O and child_frame(j, O) == N[0]

    inherited = [[bit.get(child_frame(j, p), 0) for p in points]
                 for j in range(3)]
    guards = []
    for j in range(3):
        row = []
        for subset in subsets:
            added = {O, *N[:j]}
            for k in subset:
                if k != j:
                    added.update((N[k], *neighbors(N[k])))
            row.append(sum(bit.get(child_frame(j, p), 0) for p in added))
        guards.append(row)

    # States are forbidden-site bitmasks. Traverse the reachable state graph,
    # appending new masks, so every polynomial child index is in the system.
    states = [0]
    ids = {0: 0}
    root_terms = [()]
    rows = []
    for index, f in enumerate(states):
        available = sum(1 << j for j in range(3) if not (nbit[j] & f))
        if index != 0:
            assert f & nbit[0]
        shifted = [0, 0, 0]
        while f:
            lowbit = f & -f
            pos = lowbit.bit_length() - 1
            for j in subsets[available]:
                shifted[j] |= inherited[j][pos]
            f ^= lowbit

        linear, quadratic = [], []
        s = available
        while s:
            term = []
            for j in subsets[s]:
                g = shifted[j] | guards[j][s]
                child = ids.get(g)
                if child is None:
                    child = len(states)
                    ids[g] = child
                    states.append(g)
                assert child != 0
                term.append(child)
            if index == 0:
                root_terms.append(tuple(term))
            elif len(term) == 2:
                assert not quadratic
                quadratic = term
            else:
                assert len(term) == 1
                linear.extend(term)
            s = (s-1) & available
        if index != 0:
            assert len(linear) <= 2
            # -1 denotes a dummy zero, not another state.
            rows.append(tuple((linear + [-1, -1])[:2] +
                              (quadratic + [-1, -1])[:2]))
    assert len(rows) + 1 == len(states)
    return root_terms, rows


def iterate(b, cols):
    """Try to find a supersolution for the nonroot rows on the 1/D grid."""
    # From 0 <= z_i <= CAP, these bounds cover all int64 value
    # intermediates, including the ceiling-division numerator.
    bottom = b * D
    assert 0 < bottom and A * (D + CAP)**2 + bottom < (1 << 63)
    i, j, k, l = cols
    z = np.zeros(i.size + 2, dtype=np.int64)
    for step in range(1, ITER_LIMIT + 1):
        scaled = D*D + D*(z[i] + z[j]) + z[k]*z[l]
        nxt = (A*scaled + bottom - 1) // bottom
        if int(nxt.max()) > CAP:
            return None, step
        if np.array_equal(nxt, z[1:-1]):
            return z.tolist(), step
        z[1:-1] = nxt
    return None, ITER_LIMIT


def verify_supersolution(b, z, root_terms, rows):
    """Independently check all inequalities with Python arbitrary-size ints."""
    assert len(z) == len(rows) + 2 and z[-1] == 0
    assert all(type(v) is int and v >= 0 for v in z)
    for s, (i, j, k, l) in enumerate(rows, 1):
        lhs = A * (D*D + D*(z[i] + z[j]) + z[k]*z[l])
        if lhs > b * D * z[s]:
            raise ArithmeticError(f"not a supersolution at state {s}")
    root_scaled = sum(prod(z[j] for j in term) * D**(3-len(term))
                      for term in root_terms)
    denom = b * D**2
    z[0] = (A * root_scaled + denom - 1) // denom
    if A * root_scaled > denom * z[0]:
        raise ArithmeticError("not a supersolution at the root")


def main():
    start = perf_counter_ns()
    root_terms, rows = recurrences()
    print(f"Generated {len(rows)+1} reachable states", file=sys.stderr)
    cols = np.ascontiguousarray(np.array(rows, dtype=np.int64).T)
    lo, hi = 33_000, 35_000

    def attempt(b):
        z, steps = iterate(b, cols)
        print(f"Endpoint {b}/{A}: {'found' if z is not None else 'not found'}"
              f" in {steps} iterations", file=sys.stderr)
        return z

    best = attempt(hi)
    if best is None:
        raise ArithmeticError("initial search did not find a certificate")
    # A failed attempt is not a mathematical lower bound. Only the final
    # successful candidate is used, after the separate exact check.
    while hi - lo > 1:
        mid = (hi + lo) // 2
        z = attempt(mid)
        if z is None:
            lo = mid
        else:
            hi, best = mid, z
    verify_supersolution(hi, best, root_terms, rows)
    upper = Fraction(hi, A)
    # The latest published upper bound exceeds this polynomial value
    # at 657/1000, which is strictly below the positive cubic root.
    t = Fraction(657, 1000)
    assert 2*t**3 + t*t < 1 and upper < 1 + 2*t + 3*t*t
    print(f"Exact check passed for every state; {((perf_counter_ns()-start)//10**6)} ms",
          file=sys.stderr)
    print(json.dumps({"interval": ["57/20", str(upper)]}))


if __name__ == "__main__":
    main()
