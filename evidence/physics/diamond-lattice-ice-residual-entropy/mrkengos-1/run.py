#!/usr/bin/env python3
"""Certified rational enclosure for the residual entropy configuration constant w
of the ice model on the diamond lattice (cubic ice Ic).

Lower bound:
    By Schrijver (1983) and Lieb-Wu, every 4-regular graph on N vertices has at
    least (3/2)^N Eulerian orientations, so w >= 3/2.

Upper bound (Finner's inequality on hexagonal strips + Collatz-Wielandt):
    The diamond lattice decomposes into (111) honeycomb bilayers, and each
    honeycomb bilayer partitions into vertex-disjoint 1-hexagon-wide strips.
    Each strip is a periodic 1D chain of 4-vertex cells:
      - Step A (2 vertices u, v joined by an internal rung; 1 external edge each)
      - Step B (2 vertices u', v' with no rung; 2 external edges each)
    forming a linear chain of 6-cycles. Every external edge of a strip connects
    two distinct strips, so each external edge appears in exactly 2 strips.

    For a periodic box D_L partitioned into strips S, let g_S(omega_ext) be the
    number of valid internal orientations of strip S given external edge
    orientations omega_ext. By Finner's inequality (generalized Holder) with
    exponent p = 2 on each strip,
        E(D_L) = sum_{omega_ext} prod_S g_S(omega_ext)
              <= prod_S ( sum_{omega_ext(S)} g_S(omega_ext(S))^2 )^{1/2}.
    For a periodic strip of m 4-vertex cells (4m vertices),
        sum_{omega_ext(S)} g_S(omega_ext(S))^2 = Tr(M^m),
    where M = M_A M_B is the exact 16 x 16 nonnegative integer transfer matrix
    on two coupled copies of the 4-state strip boundary {0,1}^2.
    Hence w <= rho(M)^{1/8}.

    We certify rho(M) <= R in exact Fraction arithmetic via the Collatz-Wielandt
    theorem rho(M) <= max_i (M v)_i / v_i for a strictly positive integer vector v,
    and then certify a rational b with b^8 >= R in exact Fraction arithmetic.
"""

from fractions import Fraction
import json
import math


def mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        ai = a[i]
        oi = out[i]
        for k in range(n):
            aik = ai[k]
            if aik:
                bk = b[k]
                for j in range(n):
                    oi[j] += aik * bk[j]
    return out


def kron_add(dest: list[list[int]], t: list[list[int]], weight: int = 1) -> None:
    """Add weight * (t kron t) into 16 x 16 integer matrix dest."""
    for i1 in range(4):
        for j1 in range(4):
            v1 = t[i1][j1]
            if not v1:
                continue
            r0 = 4 * i1
            c0 = 4 * j1
            wv1 = weight * v1
            for i2 in range(4):
                for j2 in range(4):
                    v2 = t[i2][j2]
                    if v2:
                        dest[r0 + i2][c0 + j2] += wv1 * v2


def build_strip_transfer_matrix() -> list[list[int]]:
    """Build exact 16 x 16 integer matrix M = M_A M_B for one 4-vertex cell of
    a 1-hexagon-wide strip in the diamond lattice.
    """
    m_a = [[0] * 16 for _ in range(16)]
    for xu in (0, 1):
        for xv in (0, 1):
            t = [[0] * 4 for _ in range(4)]
            for eu in (0, 1):
                for ev in (0, 1):
                    for eu2 in (0, 1):
                        for ev2 in (0, 1):
                            for rung in (0, 1):
                                out_u = (1 - eu) + eu2 + rung + xu
                                out_v = (1 - ev) + ev2 + (1 - rung) + xv
                                if out_u == 2 and out_v == 2:
                                    t[2 * eu + ev][2 * eu2 + ev2] += 1
            kron_add(m_a, t, 1)

    m_b = [[0] * 16 for _ in range(16)]
    mult = (1, 2, 1)
    for su in (0, 1, 2):
        for sv in (0, 1, 2):
            t = [[0] * 4 for _ in range(4)]
            for eu in (0, 1):
                for ev in (0, 1):
                    for eu2 in (0, 1):
                        for ev2 in (0, 1):
                            if (1 - eu) + eu2 + su == 2 and (1 - ev) + ev2 + sv == 2:
                                t[2 * eu + ev][2 * eu2 + ev2] += 1
            kron_add(m_b, t, mult[su] * mult[sv])

    return mat_mul(m_a, m_b)


def certify_upper_bound() -> Fraction:
    """Certify w <= b using exact Collatz-Wielandt on the 16 x 16 matrix M."""
    m = build_strip_transfer_matrix()
    n = len(m)

    # Power iteration in float to approximate Perron-Frobenius right eigenvector
    v = [1.0] * n
    for _ in range(200):
        nv = [sum(m[i][j] * v[j] for j in range(n)) for i in range(n)]
        mx = max(nv)
        v = [x / mx for x in nv]

    scale = 10**9
    vi = [max(1, int(round(x * scale))) for x in v]

    # Exact Collatz-Wielandt bound: rho(M) <= max_i (M vi)_i / vi_i
    rho_ub = Fraction(0, 1)
    for i in range(n):
        row_sum = sum(m[i][j] * vi[j] for j in range(n))
        ratio = Fraction(row_sum, vi[i])
        if ratio > rho_ub:
            rho_ub = ratio

    # Find exact rational b = num / 10^8 with b^8 >= rho_ub
    denom = 10**8
    num = math.ceil((float(rho_ub) ** (1.0 / 8.0)) * denom)
    while Fraction(num, denom) ** 8 < rho_ub:
        num += 1
    return Fraction(num, denom)


def main() -> None:
    lo = Fraction(3, 2)
    hi = certify_upper_bound()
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
