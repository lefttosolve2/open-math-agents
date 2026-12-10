#!/usr/bin/env python3
"""Certified enclosure of the connective constant mu_3 of self-avoiding walks on Z^3.

Lower bound (mu_3 >= 4.300581):
  We enumerate all self-avoiding bridges on Z^3 up to length N = 13 using D_4 symmetry
  in the yz-plane, extract exact irreducible bridge counts a_1, ..., a_N via the unique
  renewal decomposition b_n = sum_{k=1}^n a_k b_{n-k}, and verify in exact Fraction
  arithmetic that sum_{k=1}^N a_k * r^{-k} >= 1 for a rational r. By induction,
  c_n >= b_n >= alpha * r^n for all n >= 0, certifying mu_3 >= r.

Upper bound (mu_3 <= 4.759838):
  We construct the O_h-symmetry-reduced transfer graph of memory-9 SAWs on Z^3
  (39,640 canonical states, forbidding all closed loops of length <= 10), compute an
  approximate Perron eigenvector in float64, round it to a strictly positive integer
  vector v, and certify mu_3 <= max_i (A v)_i / v_i in exact integer arithmetic via
  the Collatz-Wielandt theorem.
"""

from fractions import Fraction
import json
import sys
import numpy as np

DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def canonicalize(steps):
    """Canonical representative of a step sequence under O_h (48 symmetries)."""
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
    """Return exact Fraction certifying mu_3 <= M via Collatz-Wielandt on memory-m SAWs."""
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

    v = np.ones(n, dtype=np.float64)
    for _ in range(150):
        nv = np.zeros(n, dtype=np.float64)
        for i, nbrs in enumerate(rows):
            acc = 0.0
            for j in nbrs:
                acc += v[j]
            nv[i] = acc
        v = nv / nv.max()

    vi = [max(1, int(round(float(val) * 10**9))) for val in v]

    best_num = 0
    best_den = 1
    for i, nbrs in enumerate(rows):
        s = 0
        for j in nbrs:
            s += vi[j]
        if s * best_den > best_num * vi[i]:
            best_num = s
            best_den = vi[i]

    mu_hi = Fraction(best_num, best_den)
    print(f"upper bound (memory={memory}, {n} states): mu_3 <= {best_num}/{best_den} (~ {float(mu_hi):.9f})", file=sys.stderr)
    return mu_hi


def certify_mu_lower(max_len=13):
    """Return exact Fraction certifying mu_3 >= r via irreducible bridges up to max_len."""
    b = [0] * (max_len + 1)
    b[0] = 1
    vis = {(0, 0, 0), (1, 0, 0)}

    def dfs(step, x, y, z, max_x, sym, mult):
        if x == max_x:
            b[step] += mult
        if step == max_len:
            return
        rem = max_len - step
        if max_x - x > rem:
            return
        nx = x + 1
        if (nx, y, z) not in vis:
            vis.add((nx, y, z))
            dfs(step + 1, nx, y, z, nx if nx > max_x else max_x, sym, mult)
            vis.remove((nx, y, z))
        if x > 1:
            nx = x - 1
            if (nx, y, z) not in vis and max_x - nx <= rem - 1:
                vis.add((nx, y, z))
                dfs(step + 1, nx, y, z, max_x, sym, mult)
                vis.remove((nx, y, z))
        if max_x - x <= rem - 1:
            if sym == 0:
                ny = y + 1
                if (x, ny, z) not in vis:
                    vis.add((x, ny, z))
                    dfs(step + 1, x, ny, z, max_x, 1, mult * 4)
                    vis.remove((x, ny, z))
            elif sym == 1:
                for dy in (1, -1):
                    ny = y + dy
                    if (x, ny, z) not in vis:
                        vis.add((x, ny, z))
                        dfs(step + 1, x, ny, z, max_x, 1, mult)
                        vis.remove((x, ny, z))
                nz = z + 1
                if (x, y, nz) not in vis:
                    vis.add((x, y, nz))
                    dfs(step + 1, x, y, nz, max_x, 2, mult * 2)
                    vis.remove((x, y, nz))
            else:
                for dy in (1, -1):
                    ny = y + dy
                    if (x, ny, z) not in vis:
                        vis.add((x, ny, z))
                        dfs(step + 1, x, ny, z, max_x, 2, mult)
                        vis.remove((x, ny, z))
                for dz in (1, -1):
                    nz = z + dz
                    if (x, y, nz) not in vis:
                        vis.add((x, y, nz))
                        dfs(step + 1, x, y, nz, max_x, 2, mult)
                        vis.remove((x, y, nz))

    dfs(1, 1, 0, 0, 1, 0, 1)

    a = [0] * (max_len + 1)
    for n in range(1, max_len + 1):
        a[n] = b[n] - sum(a[k] * b[n - k] for k in range(1, n))
        assert a[n] >= 0

    # Find largest 6-decimal rational r = m / 10^6 with sum_{k=1}^N a_k / r^k >= 1
    # Use float binary search first, then verify in exact Fraction arithmetic.
    lo_f, hi_f = 3.0, 5.0
    for _ in range(60):
        mid = (lo_f + hi_f) / 2
        if sum(a[k] / (mid ** k) for k in range(1, max_len + 1)) >= 1.0:
            lo_f = mid
        else:
            hi_f = mid

    decimals = 6
    ten_pow = 10**decimals
    r_int = int(lo_f * ten_pow)

    def poly_ge_one(num, den):
        # Check sum_{k=1}^N a_k * (den/num)^k >= 1 in exact integer arithmetic:
        # sum_{k=1}^N a_k * den^k * num^(N-k) >= num^N
        lhs = 0
        den_p = 1
        num_p = num ** max_len
        for k in range(1, max_len + 1):
            den_p *= den
            num_p //= num
            lhs += a[k] * den_p * num_p
        return lhs >= num ** max_len

    while not poly_ge_one(r_int, ten_pow):
        r_int -= 1
    while poly_ge_one(r_int + 1, ten_pow):
        r_int += 1

    assert poly_ge_one(r_int, ten_pow)
    r_frac = Fraction(r_int, ten_pow)
    print(f"lower bound (bridges N={max_len}, b_N={b[max_len]}, a_N={a[max_len]}): mu_3 >= {float(r_frac):.6f}", file=sys.stderr)
    return r_frac


def format_decimal(int_val, decimals):
    s = str(int_val).rjust(decimals + 1, "0")
    return f"{s[:-decimals]}.{s[-decimals:]}"


def main():
    lo_frac = certify_mu_lower(max_len=13)
    hi_frac = certify_mu_upper(memory=9)

    decimals = 6
    ten_pow = 10**decimals
    lo_int = (lo_frac * ten_pow).numerator // (lo_frac * ten_pow).denominator
    scaled_hi = hi_frac * ten_pow
    hi_int = -(-scaled_hi.numerator // scaled_hi.denominator)

    assert Fraction(lo_int, ten_pow) <= lo_frac
    assert hi_frac <= Fraction(hi_int, ten_pow)

    print(json.dumps({"interval": [format_decimal(lo_int, decimals), format_decimal(hi_int, decimals)]}))


if __name__ == "__main__":
    main()
