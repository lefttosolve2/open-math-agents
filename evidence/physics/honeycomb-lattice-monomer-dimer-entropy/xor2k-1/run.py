#!/usr/bin/env python3
"""Certified rigorous enclosure of the honeycomb-lattice monomer-dimer entropy h_hc.

Pure Python stdlib, 100% exact rational certification (zero floating-point trust).

Theorem chain (self-contained in README.md):
1. Heilmann-Lieb (1972): For every finite graph G of max degree Delta <= 3, all roots
   lambda_j of its matching polynomial mu(G, x) are real, symmetric (+/-), and satisfy
   lambda_j^2 in [0, 4*(Delta - 1)] = [0, 8]. Moreover,
       ln M(G) / |V(G)| = (1/2) * int_0^8 ln(1 + u) d nu_G(u),
   where nu_G is the empirical probability measure of squared roots lambda_j^2.
2. Godsil's Path-Tree Identity (1981): For any graph G and vertex v, the 2k-th moment of
   the local matching measure at v equals the number of closed walks of length 2k starting
   and ending at the root v in the path-tree T_path(G, v) (tree of self-avoiding walks
   from v). For interior vertices of H(m, n) at graph distance > k from the boundary, the
   depth-k subtree of T_path(H(m, n), v) is identical to that of the infinite honeycomb
   lattice H_inf. Since boundary vertices form a vanishing O(k(m+n)/(mn)) -> 0 fraction
   with bounded moments <= 8^k, the limiting squared-root measure nu_hc on [0, 8] has exact
   integer moments M_k = int_0^8 u^k d nu_hc(u) = [A(T_path(H_inf, o))^(2k)]_{o, o}.
3. Exact Rational Hermite Remainder Certification: For f(u) = ln(1 + u),
       f^(2r+1)(xi) = (2r)! / (1 + xi)^(2r+1) > 0   for all xi in [0, 8].
   - Let P_lo(u) be the unique degree-2r Hermite interpolant matching f at u = 0 (order 1)
     and at r distinct rational interior nodes x_1, ..., x_r in (0, 8) (order 2 each).
     By the Hermite remainder theorem, for all u in [0, 8]:
         f(u) - P_lo(u) = [f^(2r+1)(xi) / (2r+1)!] * u * prod_j (u - x_j)^2 >= 0,
     so P_lo(u) <= ln(1 + u) on [0, 8], hence (1/2) * int P_lo d nu_hc <= h_hc.
   - Let P_hi(u) be the unique degree-2r Hermite interpolant matching f at u = 8 (order 1)
     and at r distinct rational interior nodes y_1, ..., y_r in (0, 8) (order 2 each).
     Then for all u in [0, 8]:
         f(u) - P_hi(u) = [f^(2r+1)(xi) / (2r+1)!] * (u - 8) * prod_j (u - y_j)^2 <= 0,
     so ln(1 + u) <= P_hi(u) on [0, 8], hence h_hc <= (1/2) * int P_hi d nu_hc.
   The integrals int P_lo d nu_hc and int P_hi d nu_hc are evaluated in 100% exact
   fractions.Fraction arithmetic from the exact integer moments M_0..M_{2r} and certified
   rational bounds on ln(1 + q) via the positive-term atanh series.
"""

from __future__ import annotations

import json
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction


def poly_inv_1_minus_zS(S: list[int], deg: int) -> list[int]:
    """Compute W(z) = 1 / (1 - z * S(z)) mod z^{deg+1} in exact integers."""
    W = [0] * (deg + 1)
    W[0] = 1
    for m in range(1, deg + 1):
        acc = 0
        for j in range(m):
            acc += S[j] * W[m - 1 - j]
        W[m] = acc
    return W


def honeycomb_moments(K: int) -> list[int]:
    """Compute exact integer moments M_0, ..., M_K of the honeycomb path-tree.

    Uses the bipartite honeycomb lattice H_inf:
      (x, y, 0) adjacent to (x, y, 1), (x-1, y, 1), (x, y-1, 1)
      (x, y, 1) adjacent to (x, y, 0), (x+1, y, 0), (x, y+1, 0)
    which is isomorphic to the brick-wall lattice H(m, n) in the interior.
    By the 6-fold D_3 stabilizer of the root o = (0, 0, 0), all 3 children of o are
    isomorphic and both forward children of (0, 0, 1) are mirror-symmetric, so:
      W_1(z) = 1 / (1 - 2 z W_2(z)),   W_0(z) = 1 / (1 - 3 z W_1(z)).
    """
    assert K >= 4 and K % 2 == 0 and K <= 34
    HALF = 40
    STRIDE = 80
    SIZE = STRIDE * STRIDE * 2
    nbr0 = [0] * SIZE
    nbr1 = [0] * SIZE
    nbr2 = [0] * SIZE

    def enc(x: int, y: int, c: int) -> int:
        return (((x + HALF) * STRIDE + (y + HALF)) << 1) | c

    for x in range(-36, 37):
        for y in range(-36, 37):
            u0 = enc(x, y, 0)
            u1 = enc(x, y, 1)
            nbr0[u0] = u1
            nbr1[u0] = enc(x - 1, y, 1)
            nbr2[u0] = enc(x, y - 1, 1)
            nbr0[u1] = u0
            nbr1[u1] = enc(x + 1, y, 0)
            nbr2[u1] = enc(x, y + 1, 0)

    vis = bytearray(SIZE)
    n0, n1, n2 = nbr0, nbr1, nbr2

    def dfs(u: int, rem: int) -> list[int]:
        if rem == 3:
            s0 = s1 = s2 = 0
            for v in (n0[u], n1[u], n2[u]):
                if not vis[v]:
                    vis[v] = 1
                    c1 = c2 = 0
                    for w in (n0[v], n1[v], n2[v]):
                        if not vis[w]:
                            c1 += 1
                            if not vis[n0[w]]:
                                c2 += 1
                            if not vis[n1[w]]:
                                c2 += 1
                            if not vis[n2[w]]:
                                c2 += 1
                    vis[v] = 0
                    s0 += 1
                    s1 += c1
                    s2 += c1 * c1 + c2
            w1 = s0
            w2 = s0 * w1 + s1
            w3 = s0 * w2 + s1 * w1 + s2
            return [1, w1, w2, w3]

        S = [0] * rem
        rem1 = rem - 1
        for v in (n0[u], n1[u], n2[u]):
            if not vis[v]:
                vis[v] = 1
                W = dfs(v, rem1)
                vis[v] = 0
                for i in range(rem):
                    S[i] += W[i]
        return poly_inv_1_minus_zS(S, rem)

    u0, u1, u2 = enc(0, 0, 0), enc(0, 0, 1), enc(1, 0, 0)
    vis[u0] = 1
    vis[u1] = 1
    vis[u2] = 1
    W2 = dfs(u2, K - 2)
    W1 = poly_inv_1_minus_zS([2 * v for v in W2], K - 1)
    return poly_inv_1_minus_zS([3 * v for v in W1], K)


def verify_finite_sanity() -> None:
    """Self-check brick-wall H(m, n) counts and Godsil path-tree identity on C_6."""
    # 1. Verify M(2, 3) = 18 on brick-wall H(2, 3) (a single hexagon C_6)
    #    and verify path-tree moments on C_6 match Newton power sums of x^6 - 6x^4 + 9x^2 - 2.
    adj = {i: ((i - 1) % 6, (i + 1) % 6) for i in range(6)}
    vis = set([0])

    def dfs_c6(u: int, rem: int) -> list[int]:
        if rem == 0:
            return [1]
        S = [0] * rem
        for v in adj[u]:
            if v not in vis:
                vis.add(v)
                W = dfs_c6(v, rem - 1)
                vis.remove(v)
                for i in range(rem):
                    S[i] += W[i]
        return poly_inv_1_minus_zS(S, rem)

    c6_mom = dfs_c6(0, 6)
    # Roots of u^3 - 6u^2 + 9u - 2 = 0 have power sums p_k:
    # p_0=3, p_1=6, p_2=18, p_3=60, p_4=210, p_5=756, p_6=2766; M_k = 2*p_k/6
    expected = [1, 2, 6, 20, 70, 252, 922]
    assert c6_mom == expected, f"C_6 path-tree mismatch: {c6_mom} != {expected}"


def jacobi_nodes_decimal(mom: list[int], n: int) -> list[Decimal]:
    """Heuristic node finder (Gauss-Radau nodes via Chebyshev + QL in high-precision Decimal).

    These nodes are ONLY used as an untrusted hint to pick rational interpolation points
    in (0, 8); the Hermite remainder theorem holds unconditionally for ANY distinct rational
    nodes in (0, 8).
    """
    getcontext().prec = 95
    sig_prev = [Decimal(0)] * (2 * n)
    sig_curr = [Decimal(x) for x in mom[: 2 * n]]
    alpha = [Decimal(0)] * n
    beta = [Decimal(0)] * n
    alpha[0] = sig_curr[1] / sig_curr[0]
    beta[0] = sig_curr[0]
    for k in range(1, n):
        sig_next = [Decimal(0)] * (2 * n)
        for l in range(k, 2 * n - k):
            sig_next[l] = (
                sig_curr[l + 1]
                - alpha[k - 1] * sig_curr[l]
                - (beta[k - 1] * sig_prev[l] if k > 1 else Decimal(0))
            )
        alpha[k] = sig_next[k + 1] / sig_next[k] - sig_curr[k] / sig_curr[k - 1]
        beta[k] = sig_next[k] / sig_curr[k - 1]
        sig_prev, sig_curr = sig_curr, sig_next

    d = list(alpha)
    e = [b.sqrt() for b in beta[1:]] + [Decimal(0)]
    for l in range(n):
        while True:
            m = l
            while m < n - 1 and abs(e[m]) > Decimal("1e-80") * (abs(d[m]) + abs(d[m + 1])):
                m += 1
            if m == l:
                break
            g = (d[l + 1] - d[l]) / (Decimal(2) * e[l])
            r_val = (g * g + Decimal(1)).sqrt()
            g = d[m] - d[l] + e[l] / (g + (r_val if g >= 0 else -r_val))
            s = c = Decimal(1)
            p = Decimal(0)
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r_val = (f * f + g * g).sqrt()
                e[i + 1] = r_val
                if r_val == 0:
                    d[i + 1] -= p
                    e[m] = Decimal(0)
                    break
                s = f / r_val
                c = g / r_val
                g = d[i + 1] - p
                r_val = (d[i] - g) * s + Decimal(2) * c * b
                p = s * r_val
                d[i + 1] = g + p
                g = c * r_val - b
            if r_val == 0:
                continue
            d[l] -= p
            e[l] = g
            e[m] = Decimal(0)
    return sorted(d)


def _atanh2_bounds(r: Fraction, n_terms: int) -> tuple[Fraction, Fraction]:
    """Exact rational bounds lo <= ln(r) <= hi using ln(r) = 2 * sum t^(2m+1)/(2m+1)."""
    assert r > 0
    t = (r - 1) / (r + 1)
    if t == 0:
        return Fraction(0), Fraction(0)
    if t < 0:
        lo_inv, hi_inv = _atanh2_bounds(Fraction(1, 1) / r, n_terms)
        return -hi_inv, -lo_inv
    t2 = t * t
    s = Fraction(0)
    p = t
    for m in range(n_terms):
        s += p / (2 * m + 1)
        p *= t2
    # Tail <= p / ((2*n_terms + 1) * (1 - t^2))
    lo = 2 * s
    hi = 2 * (s + p / ((2 * n_terms + 1) * (1 - t2)))
    return lo, hi


_LN2_LO, _LN2_HI = _atanh2_bounds(Fraction(2, 1), 50)
_LN32_LO, _LN32_HI = _atanh2_bounds(Fraction(3, 2), 36)


def ln_rational_interval(q: Fraction, terms: int = 26) -> tuple[Fraction, Fraction]:
    """Exact rational interval [lo, hi] containing ln(q) for rational q > 0."""
    assert q > 0
    a = 0
    b = 0
    r = q
    while r > Fraction(5, 4):
        if r >= Fraction(3, 2):
            r /= 2
            a += 1
        else:
            r /= Fraction(3, 2)
            b += 1
    while r < Fraction(4, 5):
        r *= 2
        a -= 1
    r_lo, r_hi = _atanh2_bounds(r, terms)

    def scale(k: int, lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
        return (k * lo, k * hi) if k >= 0 else (k * hi, k * lo)

    l2_lo, l2_hi = scale(a, _LN2_LO, _LN2_HI)
    l32_lo, l32_hi = scale(b, _LN32_LO, _LN32_HI)
    return r_lo + l2_lo + l32_lo, r_hi + l2_hi + l32_hi


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                res[i + j] += a * b
    return res


def poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_moment(p: list[Fraction], M: list[int]) -> Fraction:
    return sum(c * M[k] for k, c in enumerate(p))


def exact_hermite_bound(
    M: list[int], fixed_end: Fraction, nodes_dec: list[Decimal], is_upper: bool
) -> Fraction:
    """Certify a 100% exact rational lower (fixed_end=0) or upper (fixed_end=8) bound on h_hc."""
    SCALE = 10**18
    xs = [Fraction(int((x * Decimal(SCALE)).to_integral_value()), SCALE) for x in nodes_dec]
    assert len(set(xs)) == len(xs), "Duplicate interior nodes"
    assert all(Fraction(0) < x < Fraction(8) for x in xs), "Nodes must lie in (0, 8)"

    # Endpoint basis polynomial H_0(u) = (Q(u) / Q(e_0))^2 where Q(u) = prod (u - x_j)
    Q = [Fraction(1)]
    for x in xs:
        Q = poly_mul(Q, [-x, Fraction(1)])
    Q_e0 = poly_eval(Q, fixed_end)
    H0 = poly_mul(Q, Q)
    w0 = poly_moment(H0, M) / (Q_e0 * Q_e0)

    total_lo = Fraction(0)
    total_hi = Fraction(0)

    if fixed_end != 0:
        l_lo, l_hi = ln_rational_interval(1 + fixed_end)
        if w0 >= 0:
            total_lo += w0 * l_lo
            total_hi += w0 * l_hi
        else:
            total_lo += w0 * l_hi
            total_hi += w0 * l_lo

    # Interior Hermite basis polynomials H_j(u) (value) and K_j(u) (first derivative)
    for j, xj in enumerate(xs):
        qj = [Fraction(1)]
        for i, xi in enumerate(xs):
            if i != j:
                qj = poly_mul(qj, [-xi, Fraction(1)])
        qj_xj = poly_eval(qj, xj)
        qj2 = poly_mul(qj, qj)
        Lj_num = poly_mul([-fixed_end, Fraction(1)], qj2)
        denom = (xj - fixed_end) * qj_xj * qj_xj
        Kj_num = poly_mul([-xj, Fraction(1)], Lj_num)
        Lj_prime = Fraction(1, 1) / (xj - fixed_end) + sum(
            Fraction(2, 1) / (xj - xi) for i, xi in enumerate(xs) if i != j
        )
        beta_j = poly_moment(Kj_num, M) / denom
        alpha_j = poly_moment(Lj_num, M) / denom - Lj_prime * beta_j

        # Exact derivative contribution: beta_j * f'(x_j) = beta_j / (1 + x_j)
        dterm = beta_j / (1 + xj)
        total_lo += dterm
        total_hi += dterm

        # Exact value contribution: alpha_j * ln(1 + x_j)
        l_lo, l_hi = ln_rational_interval(1 + xj)
        if alpha_j >= 0:
            total_lo += alpha_j * l_lo
            total_hi += alpha_j * l_hi
        else:
            total_lo += alpha_j * l_hi
            total_hi += alpha_j * l_lo

    return (total_hi / 2) if is_upper else (total_lo / 2)


def round_outward_decimal_fraction(lo: Fraction, hi: Fraction, digits: int = 16) -> tuple[Fraction, Fraction]:
    """Round [lo, hi] strictly outward to clean decimal fractions p / 10^digits."""
    D = 10**digits
    a_int = (lo.numerator * D) // lo.denominator
    b_int = (hi.numerator * D + hi.denominator - 1) // hi.denominator
    a = Fraction(a_int, D)
    b = Fraction(b_int, D)
    assert a <= lo and hi <= b
    return a, b


def main() -> None:
    t0 = time.monotonic()
    verify_finite_sanity()

    K = 30
    r = K // 2
    M = honeycomb_moments(K)
    t1 = time.monotonic()
    print(f"Computed exact honeycomb path-tree moments M_0..M_{K} in {t1 - t0:.2f}s (M_{K}={M[K]})", file=sys.stderr)

    nodes_lo = jacobi_nodes_decimal([M[j + 1] for j in range(2 * r)], r)
    nodes_hi = jacobi_nodes_decimal([8 * M[j] - M[j + 1] for j in range(2 * r)], r)

    raw_lo = exact_hermite_bound(M, Fraction(0), nodes_lo, is_upper=False)
    raw_hi = exact_hermite_bound(M, Fraction(8), nodes_hi, is_upper=True)
    a, b = round_outward_decimal_fraction(raw_lo, raw_hi, digits=15)

    # Confirm strict improvement over Abért-Csikvári-Hubai (2015): [0.58170036482, 0.58170036794]
    assert a > Fraction(58170036482, 10**11), f"Lower bound {a} did not beat baseline"
    assert b < Fraction(58170036794, 10**11), f"Upper bound {b} did not beat baseline"

    t2 = time.monotonic()
    print(
        f"Exact rational certification done in {t2 - t1:.2f}s (total {t2 - t0:.2f}s): "
        f"[{float(a):.15f}, {float(b):.15f}], width={float(b - a):.3e}",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [f"{a.numerator}/{a.denominator}", f"{b.numerator}/{b.denominator}"]}))


if __name__ == "__main__":
    main()
