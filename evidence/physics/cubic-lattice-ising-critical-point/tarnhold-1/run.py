#!/usr/bin/env python3
"""Certified two-sided rational enclosure of the critical coupling K_c of the
nearest-neighbour ferromagnetic Ising model on the simple cubic lattice Z^3.

Lower bound:
  Fisher's inequality tanh(K_c) >= 1 / mu, where mu is the connective constant
  of Z^3, combined with an exact rational Collatz-Wielandt upper bound on mu
  from the symmetry-reduced 9-step self-avoiding walk automaton (39,640 states,
  forbidding all cycles of length <= 10).

Upper bound:
  Improved reflection-positivity infrared bound lambda(k) G_hat_L(k) <= c_0 - 2 g_L
  with c_0 = tanh(K)^{-1} + tanh(K) = 2 / tanh(2K), combined with Parseval
  identities for q_L and g_L, yielding K_c <= (1/2) atanh(W / (W + 2)), where W
  is Watson's simple cubic lattice integral enclosed rigorously via Joyce's
  exact AGM formula in 160-bit exact integer interval arithmetic.

All bounds are verified in exact integer / rational arithmetic (Python stdlib
only, zero floating-point rounding assumptions).
"""

import json
import math
import sys
import time
from fractions import Fraction

DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def canonical_walk(seq):
    """Canonical representative of a direction sequence under the 48 octahedral
    symmetries of Z^3: first new axis maps to +x (0), second to +y (2), third to +z (4)."""
    axis_map = {}
    sign_map = {}
    next_axis = 0
    out = []
    for d in seq:
        ax = d >> 1
        sgn = 1 if (d & 1) == 0 else -1
        if ax not in axis_map:
            axis_map[ax] = next_axis
            sign_map[ax] = sgn
            next_axis += 1
        na = axis_map[ax]
        ns = sgn * sign_map[ax]
        out.append((na << 1) | (0 if ns == 1 else 1))
    return tuple(out)


def certified_lower_bound(L=9):
    """Certify a rational lower bound on K_c via Fisher's tanh(K_c) >= 1/mu
    and exact integer Collatz-Wielandt on the L-step canonical SAW automaton."""
    t0 = time.time()
    states = {}
    state_list = []

    def dfs(seq, pos, visited, max_ax):
        if len(seq) == L:
            idx = len(state_list)
            states[seq] = idx
            state_list.append(seq)
            return
        x, y, z = pos
        for d in range(6):
            a = d >> 1
            if a > max_ax + 1:
                continue
            if a == max_ax + 1 and (d & 1) == 1:
                continue
            dx, dy, dz = DIRS[d]
            np = (x + dx, y + dy, z + dz)
            if np not in visited:
                visited.add(np)
                dfs(seq + (d,), np, visited, a if a > max_ax else max_ax)
                visited.remove(np)

    dfs((), (0, 0, 0), {(0, 0, 0)}, -1)
    n = len(state_list)

    adj = []
    for seq in state_list:
        x = y = z = 0
        vis = {(0, 0, 0)}
        for d in seq:
            dx, dy, dz = DIRS[d]
            x += dx
            y += dy
            z += dz
            vis.add((x, y, z))
        nbrs = []
        for d in range(6):
            dx, dy, dz = DIRS[d]
            np = (x + dx, y + dy, z + dz)
            if np not in vis:
                nbrs.append(states[canonical_walk(seq[1:] + (d,))])
        adj.append(nbrs)

    # Heuristic float64 power iteration to obtain a good positive eigenvector
    v_f = [1.0] * n
    for _ in range(60):
        nv = [sum(v_f[j] for j in adj[i]) for i in range(n)]
        mx = max(nv)
        v_f = [x / mx for x in nv]

    # Convert to strictly positive integers for exact Collatz-Wielandt certificate
    SCALE = 10**9
    v_int = [max(1, int(round(x * SCALE))) for x in v_f]

    # Exact rational maximum of (A v)_i / v_i
    best_num = 0
    best_den = 1
    for i in range(n):
        s = sum(v_int[j] for j in adj[i])
        vi = v_int[i]
        if s * best_den > best_num * vi:
            best_num = s
            best_den = vi

    mu_ub = Fraction(best_num, best_den)
    u_lb = Fraction(1, 1) / mu_ub  # tanh(K_c) >= 1 / mu >= u_lb

    # Rigorous lower bound on atanh(u_lb) = sum_{m=0}^inf u_lb^{2m+1} / (2m+1)
    # Truncating a strictly positive series gives a certified lower bound.
    u2 = u_lb * u_lb
    term = u_lb
    kc_lb = Fraction(0, 1)
    for m in range(16):
        kc_lb += term / (2 * m + 1)
        term *= u2

    # Round down to a clean 6-decimal rational
    kc_lb_dec = Fraction((kc_lb.numerator * 10**6) // kc_lb.denominator, 10**6)
    print(
        f"Lower bound (L={L}, states={n}): mu <= {float(mu_ub):.8f}, "
        f"K_c >= {float(kc_lb):.8f} -> {kc_lb_dec} ({time.time() - t0:.2f}s)",
        file=sys.stderr,
        flush=True,
    )
    return kc_lb_dec


# ---- Exact 160-bit fixed-point integer interval arithmetic for Watson's integral W ----
P = 160
ONE = 1 << P


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def isub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def imul(a, b):
    a0, a1 = a
    b0, b1 = b
    ps = (a0 * b0, a0 * b1, a1 * b0, a1 * b1)
    return (min(ps) >> P, -((-max(ps)) >> P))


def idiv_pos(a, b):
    a0, a1 = a
    b0, b1 = b
    assert b0 > 0
    lo = (a0 << P) // (b1 if a0 >= 0 else b0)
    hi = -((-(a1 << P)) // (b0 if a1 >= 0 else b1))
    return (lo, hi)


def isqrt_iv(a):
    a0, a1 = a
    assert a0 >= 0
    lo = math.isqrt(a0 << P)
    s1 = a1 << P
    r1 = math.isqrt(s1)
    hi = r1 if r1 * r1 == s1 else r1 + 1
    return (lo, hi)


def certified_upper_bound():
    """Certify K_c <= (1/2) atanh(W / (W + 2)) via Joyce's exact AGM formula for W."""
    t0 = time.time()
    s2 = isqrt_iv((2 * ONE, 2 * ONE))
    s3 = isqrt_iv((3 * ONE, 3 * ONE))
    s6 = isqrt_iv((6 * ONE, 6 * ONE))

    # k3 = (2 - sqrt(3)) * (sqrt(3) - sqrt(2))
    k3 = imul(isub((2 * ONE, 2 * ONE), s3), isub(s3, s2))
    k3_sq = imul(k3, k3)
    b_iv = isqrt_iv(isub((ONE, ONE), k3_sq))
    a_iv = (ONE, ONE)

    # AGM(a, b) lies strictly in [b_n.lo, a_n.hi] for every n >= 0
    for _ in range(10):
        a_next = ((a_iv[0] + b_iv[0]) >> 1, -((-(a_iv[1] + b_iv[1])) >> 1))
        b_next = isqrt_iv(imul(a_iv, b_iv))
        a_iv, b_iv = a_next, b_next

    agm_iv = (b_iv[0], a_iv[1])
    agm_sq = imul(agm_iv, agm_iv)

    # Joyce (1972): W = 3 * (18 + 12*sqrt(2) - 10*sqrt(3) - 7*sqrt(6)) / AGM(1, sqrt(1 - k3^2))^2
    num = (18 * ONE, 18 * ONE)
    num = iadd(num, (12 * s2[0], 12 * s2[1]))
    num = isub(num, (10 * s3[0], 10 * s3[1]))
    num = isub(num, (7 * s6[0], 7 * s6[1]))
    num3 = (3 * num[0], 3 * num[1])
    W_iv = idiv_pos(num3, agm_sq)

    # Rigorous rational upper bound on W
    W_ub = Fraction(W_iv[1], ONE)
    # x = W / (W + 2) is strictly increasing in W > 0, so x <= W_ub / (W_ub + 2)
    x_ub = W_ub / (W_ub + 2)

    # Rigorous upper bound on (1/2) atanh(x_ub) = (1/2) sum_{m=0}^inf x_ub^{2m+1} / (2m+1)
    # Tail sum_{m=M}^inf x^{2m+1}/(2m+1) <= x^{2M+1} / ((2M+1) * (1 - x^2))
    M = 20
    x2 = x_ub * x_ub
    term = x_ub
    s_atanh = Fraction(0, 1)
    for m in range(M):
        s_atanh += term / (2 * m + 1)
        term *= x2
    tail_ub = term / ((2 * M + 1) * (1 - x2))
    kc_ub = (s_atanh + tail_ub) / 2

    # Round up to a clean 6-decimal rational
    kc_ub_dec = Fraction((kc_ub.numerator * 10**6 + kc_ub.denominator - 1) // kc_ub.denominator, 10**6)
    print(
        f"Upper bound (Joyce AGM + Prop 6.1): W in [{W_iv[0]/ONE:.15f}, {W_iv[1]/ONE:.15f}], "
        f"K_c <= {float(kc_ub):.8f} -> {kc_ub_dec} ({time.time() - t0:.2f}s)",
        file=sys.stderr,
        flush=True,
    )
    return kc_ub_dec


def main():
    lo = certified_lower_bound(L=9)
    hi = certified_upper_bound()
    assert lo < hi
    print(json.dumps({"interval": [f"{float(lo):.6f}", f"{float(hi):.6f}"]}))


if __name__ == "__main__":
    main()
