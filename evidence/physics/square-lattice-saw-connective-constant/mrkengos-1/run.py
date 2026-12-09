#!/usr/bin/env python3
"""Certified rational enclosure for the square-lattice SAW connective constant mu_2.

Lower bound:
    Exact enumeration of irreducible bridges on Z^2 of length <= K_BRIDGE.
    Every bridge decomposes uniquely as a concatenation of irreducible bridges,
    so the bridge generating function satisfies 1 + B(z) = 1 / (1 - I(z)) where
    I(z) = sum_{k>=1} i_k z^k. Since every bridge is a SAW, the radius of
    convergence z_c = 1/mu_2 satisfies I(z_c) <= 1. Because i_k >= 0, any
    rational z_0 > 0 with P_K(z_0) := sum_{k=1}^{K} i_k z_0^k >= 1 satisfies
    z_c <= z_0, hence mu_2 >= 1 / z_0.

Upper bound:
    Exact Collatz-Wielandt bound on the transfer matrix M_L of walks on Z^2
    avoiding all self-intersections of length <= L_LOOP (L_LOOP even).
    Every n-step SAW avoids loops of length <= L_LOOP, so c_n <= 1^T M_L^{n-L} 1
    and mu_2 <= rho(M_L). By the Collatz-Wielandt theorem for nonnegative
    matrices, for any strictly positive rational vector v > 0,
        rho(M_L) <= max_i (M_L v)_i / v_i,
    evaluated in exact rational arithmetic.
"""

from fractions import Fraction
import json
import math

# Four unit steps on Z^2: 0=E(1,0), 1=N(0,1), 2=W(-1,0), 3=S(0,-1)
DIRS = ((1, 0), (0, 1), (-1, 0), (0, -1))
OPP = (2, 3, 0, 1)


def count_irreducible_bridges(max_len: int) -> list[int]:
    """Return [i_0, i_1, ..., i_{max_len}] where i_k is the exact number of
    irreducible bridges of length k on Z^2.

    A bridge of length n >= 1 is an n-step SAW (w_0, ..., w_n) with w_0 = (0,0)
    and 0 < x(w_j) <= x(w_n) for all 1 <= j <= n.
    It is reducible if there exists 1 <= m < n such that:
      - x(w_j) <= x(w_m) for all 1 <= j <= m, and
      - x(w_j) >  x(w_m) for all m < j <= n.
    Equivalently, a bridge is irreducible iff no intermediate prefix m (1 <= m < n)
    has max_{1<=j<=m} x(w_j) == x(w_m) < min_{m<j<=n} x(w_j).
    """
    counts = [0] * (max_len + 1)
    # First step of any bridge must be East: (0,0) -> (1,0)
    counts[1] = 1

    # DFS state: path of coordinates, visited set, current max_x
    # For speed, track x_list and visited set.
    visited = {(0, 0), (1, 0)}
    xs = [0, 1]

    def is_irreducible(length: int) -> bool:
        # Precompute suffix minima of xs[1..length]
        # We need to check if there is m in 1..length-1 with:
        #   prefix_max[m] == xs[m] and xs[m] < suffix_min[m+1]
        suf_min = [0] * (length + 1)
        cur = xs[length]
        suf_min[length] = cur
        for j in range(length - 1, 0, -1):
            if xs[j] < cur:
                cur = xs[j]
            suf_min[j] = cur

        pmax = 0
        for m in range(1, length):
            xm = xs[m]
            if xm > pmax:
                pmax = xm
            if pmax == xm and xm < suf_min[m + 1]:
                return False
        return True

    def dfs(step: int, x: int, y: int, max_x: int) -> None:
        if step == max_len:
            return
        nxt_step = step + 1
        for dx, dy in DIRS:
            nx = x + dx
            if nx <= 0:
                continue
            ny = y + dy
            pos = (nx, ny)
            if pos in visited:
                continue
            nmax = nx if nx > max_x else max_x
            visited.add(pos)
            xs.append(nx)
            if nx == nmax:
                # Valid bridge of length nxt_step
                if is_irreducible(nxt_step):
                    counts[nxt_step] += 1
            dfs(nxt_step, nx, ny, nmax)
            xs.pop()
            visited.remove(pos)

    dfs(1, 1, 0, 1)
    return counts


def compute_lower_bound(max_len: int) -> Fraction:
    """Compute a certified rational lower bound on mu_2 from irreducible bridges."""
    icounts = count_irreducible_bridges(max_len)

    # Evaluate P(z) = sum_{k=1}^{max_len} i_k * z^k in exact rational arithmetic.
    # Find a rational z_hi such that P(z_hi) >= 1, then mu_2 >= 1 / z_hi.
    # First get a float approximation to the root of P(z) = 1.
    lo_f, hi_f = 0.3, 0.5
    for _ in range(60):
        mid = 0.5 * (lo_f + hi_f)
        val = 0.0
        p = mid
        for k in range(1, max_len + 1):
            val += icounts[k] * p
            p *= mid
        if val >= 1.0:
            hi_f = mid
        else:
            lo_f = mid

    # Round hi_f slightly upward to a clean rational with denominator 10^9
    denom = 10**9
    num = math.ceil(hi_f * denom)
    while True:
        z = Fraction(num, denom)
        val = Fraction(0)
        zp = z
        for k in range(1, max_len + 1):
            val += icounts[k] * zp
            zp *= z
        if val >= 1:
            return Fraction(1, 1) / z
        num += 1


def canonical_walk(steps: tuple[int, ...]) -> tuple[int, ...]:
    """Canonicalize a step sequence under the 8 symmetries of D_4.

    Since the first step can always be mapped to 0 (East), and the first
    non-zero step (if any) can be mapped to 1 (North) by reflection across
    the x-axis, we map the sequence directly into canonical form in O(len).
    """
    if not steps:
        return ()
    # Rotate so steps[0] becomes 0
    r = steps[0]
    rot = tuple((s - r) & 3 for s in steps)
    # Find first step not in {0, 2}; if it is 3 (South), reflect (1 <-> 3)
    for s in rot:
        if s == 1:
            return rot
        if s == 3:
            return tuple((4 - x) & 3 if (x & 1) else x for x in rot)
    return rot


def build_loop_avoiding_automaton(loop_len: int):
    """Build the D_4-reduced transfer graph for walks avoiding loops of length <= loop_len.

    Each state is a canonicalized (loop_len - 1)-step self-avoiding walk.
    An edge u -> v exists if appending a step d to u gives a walk whose
    entire (loop_len)-step trajectory is self-avoiding (no vertex repeated),
    and v is the canonical form of the last (loop_len - 1) steps.
    """
    hist_len = loop_len - 1
    states: list[tuple[int, ...]] = []
    state_id: dict[tuple[int, ...], int] = {}

    # Enumerate all canonical hist_len-step SAWs starting with step 0
    # and first perpendicular step = 1.
    def gen_states(steps: list[int], coords: list[tuple[int, int]], seen_turn: bool):
        if len(steps) == hist_len:
            t = tuple(steps)
            state_id[t] = len(states)
            states.append(t)
            return
        x, y = coords[-1]
        for d in range(4):
            if not seen_turn and d == 3:
                continue
            dx, dy = DIRS[d]
            nx, ny = x + dx, y + dy
            pos = (nx, ny)
            if pos in coords:
                continue
            steps.append(d)
            coords.append(pos)
            gen_states(steps, coords, seen_turn or (d == 1))
            coords.pop()
            steps.pop()

    gen_states([0], [(0, 0), (1, 0)], False)

    adj: list[list[int]] = []
    for st in states:
        # Reconstruct coordinates of the hist_len-step walk
        coords = [(0, 0)]
        x, y = 0, 0
        for d in st:
            dx, dy = DIRS[d]
            x += dx
            y += dy
            coords.append((x, y))
        coord_set = set(coords)
        nbrs = []
        for d in range(4):
            dx, dy = DIRS[d]
            nx, ny = x + dx, y + dy
            if (nx, ny) not in coord_set:
                nxt = canonical_walk(st[1:] + (d,))
                nbrs.append(state_id[nxt])
        adj.append(nbrs)

    return adj


def compute_upper_bound(loop_len: int) -> Fraction:
    """Compute a certified rational upper bound on mu_2 via Collatz-Wielandt."""
    adj = build_loop_avoiding_automaton(loop_len)
    n = len(adj)

    # Power iteration in float to approximate the Perron-Frobenius right eigenvector
    v = [1.0] * n
    for _ in range(120):
        nv = [0.0] * n
        for i, nbrs in enumerate(adj):
            s = 0.0
            for j in nbrs:
                s += v[j]
            nv[i] = s
        mx = max(nv)
        inv = 1.0 / mx
        v = [x * inv for x in nv]

    # Convert to strictly positive exact integers
    scale = 10**9
    vi = [max(1, int(round(x * scale))) for x in v]

    # Exact Collatz-Wielandt bound: rho(M) <= max_i (M vi)_i / vi_i
    best = Fraction(0, 1)
    for i, nbrs in enumerate(adj):
        row_sum = 0
        for j in nbrs:
            row_sum += vi[j]
        ratio = Fraction(row_sum, vi[i])
        if ratio > best:
            best = ratio
    return best


def main() -> None:
    lo = compute_lower_bound(max_len=14)
    hi = compute_upper_bound(loop_len=12)
    assert lo < hi
    out = {"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}
    print(json.dumps(out))


if __name__ == "__main__":
    main()
