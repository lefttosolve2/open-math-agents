#!/usr/bin/env python3
"""Certified enclosure of the critical point K_c of the 3D simple cubic Ising model.

Lower bound:
  Fisher (1967) proved tanh(K_c) >= 1 / mu, where mu is the connective constant of
  self-avoiding walks (SAWs) on Z^3. We construct the O_h-symmetry-reduced transfer
  graph of memory-m SAWs (m = 9, avoiding all closed loops of length <= 10; 39,640
  canonical states), compute an approximate Perron eigenvector in float64, round it
  to a strictly positive integer vector v, and certify mu <= M = max_i (A v)_i / v_i
  in exact integer arithmetic via the Collatz-Wielandt theorem. We then enclose
  atanh(1 / M) = (1/2) * ln((1 + 1/M) / (1 - 1/M)) using mpmath.iv interval arithmetic.

Upper bound:
  Frohlich, Simon, and Spencer (1976) proved the infrared bound K_c <= W / 6, where W
  is Watson's triple integral for the simple cubic lattice. By Watson (1939),
    W = 3 * (18 + 12*sqrt(2) - 10*sqrt(3) - 7*sqrt(6)) / AGM(1, sqrt(1 - k_3^2))^2,
  with k_3 = (2 - sqrt(3)) * (sqrt(3) - sqrt(2)). By AM-GM monotonicity, every AGM
  iterate satisfies b_n <= AGM(a_0, b_0) <= a_n, yielding a 50-digit rigorous interval
  enclosure of W / 6 in mpmath.iv.
"""

import json
import sys
import mpmath as mp
import numpy as np

DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def canonicalize(steps):
    """Canonical representative of a step sequence under the 48-element group O_h.

    Step encoding: 0=+x, 1=-x, 2=+y, 3=-y, 4=+z, 5=-z (axis = s >> 1, sign = s & 1).
    Maps the first visited axis to +x, the second to +y, and the third to +z.
    """
    axis_map = [-1, -1, -1]
    sign_flip = [0, 0, 0]
    next_axis = 0
    out = []
    for s in steps:
        ax = s >> 1
        sg = s & 1
        if axis_map[ax] == -1:
            axis_map[ax] = next_axis
            sign_flip[ax] = sg
            next_axis += 1
        out.append((axis_map[ax] << 1) | (sg ^ sign_flip[ax]))
    return tuple(out)


def certify_mu_upper(memory=9):
    """Return exact positive integers (num, den) certifying mu <= num / den."""
    states = [(0,)]
    for _ in range(2, memory + 1):
        nxt = {}
        for st in states:
            x = y = z = 0
            vis = {(0, 0, 0)}
            for s in st:
                dx, dy, dz = DIRS[s]
                x += dx
                y += dy
                z += dz
                vis.add((x, y, z))
            for d in range(6):
                dx, dy, dz = DIRS[d]
                if (x + dx, y + dy, z + dz) not in vis:
                    nxt[canonicalize(st + (d,))] = None
        states = list(nxt.keys())

    n = len(states)
    idx = {st: i for i, st in enumerate(states)}

    rows = []
    for st in states:
        x = y = z = 0
        vis = {(0, 0, 0)}
        for s in st:
            dx, dy, dz = DIRS[s]
            x += dx
            y += dy
            z += dz
            vis.add((x, y, z))
        nbrs = []
        for d in range(6):
            dx, dy, dz = DIRS[d]
            if (x + dx, y + dy, z + dz) not in vis:
                nbrs.append(idx[canonicalize(st[1:] + (d,))])
        rows.append(nbrs)

    print(f"memory={memory}: {n} canonical states", file=sys.stderr)

    # Approximate right Perron eigenvector via power iteration (untrusted heuristic;
    # rigor comes solely from the exact integer Collatz-Wielandt check below).
    v = np.ones(n, dtype=np.float64)
    for _ in range(150):
        nv = np.zeros(n, dtype=np.float64)
        for i, nbrs in enumerate(rows):
            acc = 0.0
            for j in nbrs:
                acc += v[j]
            nv[i] = acc
        v = nv / nv.max()

    scale = 10**9
    vi = [max(1, int(round(float(val) * scale))) for val in v]

    # Exact integer Collatz-Wielandt bound: max_i (A * vi)_i / vi_i
    best_num = 0
    best_den = 1
    for i, nbrs in enumerate(rows):
        row_sum = 0
        for j in nbrs:
            row_sum += vi[j]
        if row_sum * best_den > best_num * vi[i]:
            best_num = row_sum
            best_den = vi[i]

    assert best_num > 0 and best_den > 0
    print(f"certified mu <= {best_num}/{best_den} (~ {best_num / best_den:.10f})", file=sys.stderr)
    return best_num, best_den


def certify_watson_over_6():
    """Return an mpmath.iv enclosure of W / 6 using Watson's exact AGM formula."""
    s2 = mp.iv.sqrt(2)
    s3 = mp.iv.sqrt(3)
    s6 = mp.iv.sqrt(6)
    k3 = (2 - s3) * (s3 - s2)
    a = mp.iv.mpf(1)
    b = mp.iv.sqrt(1 - k3 * k3)
    for _ in range(12):
        a, b = (a + b) / 2, mp.iv.sqrt(a * b)
    # By AM-GM, b_n <= AGM(a_0, b_0) <= a_n strictly for every n >= 0.
    agm_iv = mp.iv.mpf([b.a, a.b])
    # W = 3 * (18 + 12*sqrt(2) - 10*sqrt(3) - 7*sqrt(6)) / AGM^2, so W / 6 = num / (2 * AGM^2).
    num = 18 + 12 * s2 - 10 * s3 - 7 * s6
    return num / (2 * agm_iv * agm_iv)


def format_decimal_scaled(int_val, decimals):
    """Format int_val / 10**decimals as an exact decimal string."""
    s = str(int_val).rjust(decimals + 1, "0")
    return f"{s[:-decimals]}.{s[-decimals:]}"


def main():
    mp.iv.dps = 60
    mp.mp.dps = 60

    mu_num, mu_den = certify_mu_upper(memory=9)

    # Fisher (1967): tanh(K_c) >= 1 / mu >= mu_den / mu_num
    inv_mu_iv = mp.iv.mpf(mu_den) / mp.iv.mpf(mu_num)
    kc_lo_iv = mp.iv.log((1 + inv_mu_iv) / (1 - inv_mu_iv)) / 2

    # Frohlich-Simon-Spencer (1976): K_c <= W / 6
    kc_hi_iv = certify_watson_over_6()

    # Outward-rounded 12-decimal rational endpoints, verified in interval arithmetic
    decimals = 12
    ten_pow = 10**decimals
    lo_int = int(mp.floor((kc_lo_iv * ten_pow).a))
    hi_int = int(mp.ceil((kc_hi_iv * ten_pow).b))

    # Rigorous outward-rounding verification
    assert (mp.iv.mpf(lo_int) / ten_pow).b <= kc_lo_iv.a
    assert kc_hi_iv.b <= (mp.iv.mpf(hi_int) / ten_pow).a

    lo_str = format_decimal_scaled(lo_int, decimals)
    hi_str = format_decimal_scaled(hi_int, decimals)

    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
