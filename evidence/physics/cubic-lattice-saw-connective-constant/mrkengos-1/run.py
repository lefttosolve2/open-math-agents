#!/usr/bin/env python3
"""Certified rational enclosure for the simple cubic lattice SAW connective constant mu_3.

Lower bound:
    Exact enumeration of irreducible bridges on Z^3 of length <= K_BRIDGE.
    A bridge of length n >= 1 is an n-step SAW (w_0, ..., w_n) starting at
    w_0 = (0, 0, 0) with 0 < x(w_j) <= x(w_n) for all 1 <= j <= n.
    Every bridge decomposes uniquely as a concatenation of irreducible bridges,
    so 1 + B(z) = 1 / (1 - I(z)) where I(z) = sum_{k>=1} i_k z^k. Since every
    bridge is a SAW, the radius of convergence z_c = 1/mu_3 satisfies I(z_c) <= 1.
    Because i_k >= 0, any rational z_0 > 0 with P_K(z_0) := sum_{k=1}^K i_k z_0^k >= 1
    satisfies z_c <= z_0, hence mu_3 >= 1 / z_0.

Upper bound:
    Exact Collatz-Wielandt bound on the O_h-symmetry-reduced transfer matrix M_L
    of walks on Z^3 avoiding all self-intersections of length <= L_LOOP (even).
    Every n-step SAW avoids loops of length <= L_LOOP, so mu_3 <= rho(M_L).
    By the Collatz-Wielandt theorem for nonnegative matrices, for any strictly
    positive integer vector v > 0,
        rho(M_L) <= max_i (M_L v)_i / v_i,
    evaluated in exact rational arithmetic.
"""

from fractions import Fraction
import json
import math

# Six unit steps on Z^3: 0=+x, 1=-x, 2=+y, 3=-y, 4=+z, 5=-z
DIRS = (
    (1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
)


def count_irreducible_bridges_3d(max_len: int) -> list[int]:
    """Return [i_0, i_1, ..., i_{max_len}] where i_k is the exact number of
    irreducible bridges of length k on Z^3.
    """
    counts = [0] * (max_len + 1)
    counts[1] = 1  # (0,0,0) -> (1,0,0)

    visited = {(0, 0, 0), (1, 0, 0)}
    xs = [0, 1]

    def is_irreducible(length: int) -> bool:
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

    def dfs(step: int, x: int, y: int, z: int, max_x: int) -> None:
        if step == max_len:
            return
        nxt_step = step + 1
        for dx, dy, dz in DIRS:
            nx = x + dx
            if nx <= 0:
                continue
            ny = y + dy
            nz = z + dz
            pos = (nx, ny, nz)
            if pos in visited:
                continue
            nmax = nx if nx > max_x else max_x
            visited.add(pos)
            xs.append(nx)
            if nx == nmax:
                if is_irreducible(nxt_step):
                    counts[nxt_step] += 1
            dfs(nxt_step, nx, ny, nz, nmax)
            xs.pop()
            visited.remove(pos)

    dfs(1, 1, 0, 0, 1)
    return counts


def compute_lower_bound(max_len: int) -> Fraction:
    """Compute a certified rational lower bound on mu_3 from irreducible bridges."""
    icounts = count_irreducible_bridges_3d(max_len)

    lo_f, hi_f = 0.2, 0.35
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


def canonical_walk_3d(steps: tuple[int, ...]) -> tuple[int, ...]:
    """Canonicalize a 3D step sequence under the 48 symmetries of O_h
    (all signed permutations of the 3 coordinate axes).
    """
    axis_map = [-1, -1, -1]
    sign_flip = [0, 0, 0]
    next_axis = 0
    out = []
    for s in steps:
        ax = s >> 1
        sgn = s & 1
        if axis_map[ax] == -1:
            axis_map[ax] = next_axis
            sign_flip[ax] = sgn  # map first occurrence of this axis to + (0)
            next_axis += 1
        out.append((axis_map[ax] << 1) | (sgn ^ sign_flip[ax]))
    return tuple(out)


def build_loop_avoiding_automaton_3d(loop_len: int) -> list[list[int]]:
    """Build the O_h-reduced transfer graph for walks on Z^3 avoiding loops
    of length <= loop_len.
    """
    hist_len = loop_len - 1
    states: list[tuple[int, ...]] = []
    state_id: dict[tuple[int, ...], int] = {}

    def gen_states(
        steps: list[int],
        coords: list[tuple[int, int, int]],
        used_axes: int,
    ) -> None:
        if len(steps) == hist_len:
            t = tuple(steps)
            state_id[t] = len(states)
            states.append(t)
            return
        x, y, z = coords[-1]
        # Allowed directions in canonical order:
        # any already-used axis (both signs), plus the next unused axis (+ sign only).
        allowed = list(range(2 * used_axes))
        if used_axes < 3:
            allowed.append(2 * used_axes)
        for d in allowed:
            dx, dy, dz = DIRS[d]
            pos = (x + dx, y + dy, z + dz)
            if pos in coords:
                continue
            new_used = used_axes + (1 if (d >> 1) == used_axes else 0)
            steps.append(d)
            coords.append(pos)
            gen_states(steps, coords, new_used)
            coords.pop()
            steps.pop()

    # First step is always 0 (+x), so used_axes = 1
    gen_states([0], [(0, 0, 0), (1, 0, 0)], 1)

    adj: list[list[int]] = []
    for st in states:
        coords = [(0, 0, 0)]
        x, y, z = 0, 0, 0
        for d in st:
            dx, dy, dz = DIRS[d]
            x += dx
            y += dy
            z += dz
            coords.append((x, y, z))
        coord_set = set(coords)
        nbrs = []
        for d in range(6):
            dx, dy, dz = DIRS[d]
            if (x + dx, y + dy, z + dz) not in coord_set:
                nxt = canonical_walk_3d(st[1:] + (d,))
                nbrs.append(state_id[nxt])
        adj.append(nbrs)

    return adj


def compute_upper_bound(loop_len: int) -> Fraction:
    """Compute a certified rational upper bound on mu_3 via Collatz-Wielandt."""
    adj = build_loop_avoiding_automaton_3d(loop_len)
    n = len(adj)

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

    scale = 10**9
    vi = [max(1, int(round(x * scale))) for x in v]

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
    lo = compute_lower_bound(max_len=8)
    hi = compute_upper_bound(loop_len=8)
    assert lo < hi
    out = {
        "interval": [
            f"{lo.numerator}/{lo.denominator}",
            f"{hi.numerator}/{hi.denominator}",
        ]
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
