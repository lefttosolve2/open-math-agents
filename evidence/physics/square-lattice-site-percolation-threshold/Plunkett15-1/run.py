#!/usr/bin/env python3
"""
Certified two-sided exact rational enclosure for the square-lattice site percolation
threshold p_c^site(Z^2):
  - Lower bound p_c^site(Z^2) >= 0.5605 (1121/2000): state-selective two-layer
    matching-lattice discovery-tree stochastic domination + Russo's identity
    p_c(Z^2) + p_c(Z_*^2) = 1, verified in 100% exact fractions.Fraction arithmetic
    across all recursive posterior bounds and all 112 direct raw 4^(m+k) hidden-state
    monotone upsets.
  - Upper bound p_c^site(Z^2) <= 0.6125 (49/80): D2_xy-symmetric
    (8, 8) half-tile shifted substitution chain from L(Z^2) (p_c = 1/2, Kesten 1980)
    at q_0 = 50001/100000 to Z^2, verified in 100% exact arbitrary-precision Python
    integers via big-integer Dinic max-flow explicitly lifted to all 33,474 unquotiented
    states of the 12-cycle boundary partition poset C_12.

Zero floating-point literals, zero float() calls, zero assert statements, Python 3
standard library only.
"""

from collections import deque
from fractions import Fraction as Q
from itertools import product
import json
import math
import sys


def check(cond, msg):
    if not cond:
        raise RuntimeError("Verification failed: " + msg)


# =============================================================================
# PART 1: EXACT RATIONAL LOWER BOUND (p_c^site(Z^2) >= 0.5605)
# =============================================================================

LOWER_STR = "0.5605"

LOWER_CERT_PARAMS = (
    "0.06661520",  # d21_10: double-to-singleton rate at shape (2,1), sender state 10
    "0.06502380",  # d21_11: double-to-singleton rate at shape (2,1), sender state 11
    "1.00000000",  # dr21  : tilt ratio delta / d at shape (2,1)
    "0.06219548",  # d20_10: double-to-singleton rate at shape (2,0), sender state 10
    "0.06782630",  # d20_11: double-to-singleton rate at shape (2,0), sender state 11
    "1.00000000",  # dr20  : tilt ratio delta / d at shape (2,0)
    "0.61040462",  # w21   : weak-minority retention at (m=2, k=1, j=1), sender 01
    "1.00000000",  # h21   : weak-minority retention at (m=2, k=1, j=1), sender 11
    "0.89953137",  # w22   : weak-minority retention at (m=2, k=1, j=2), sender 01
    "1.00000000",  # h22   : weak-minority retention at (m=2, k=1, j=2), sender 11
    "0.85397243",  # w11   : weak-minority retention at (m=1, k=1, j=1), sender 01
    "0.93296381",  # h11   : weak-minority retention at (m=1, k=1, j=1), sender 11
    "0.49716401",  # Z     : incoming state-10 posterior floor on majority arrivals
    "0.43505589",  # M     : incoming state-10 posterior floor on minority arrivals
    "0.31856197",  # T_lo  : bottom-up weak-to-strong floor for m <= 1 subtrees
    "0.12146601",  # H_lo  : bottom-up weak-to-strong floor for m <= 2 subtrees
)


def verify_lower_bound():
    q = Q(LOWER_STR)
    (
        d21_10, d21_11, dr21, d20_10, d20_11, dr20,
        w21, h21, w22, h22, w11, h11, Z, M, T_lo, H_lo,
    ) = (Q(s) for s in LOWER_CERT_PARAMS)

    del21_10 = d21_10 * dr21
    del21_11 = d21_11 * dr21
    del20_10 = d20_10 * dr20
    del20_11 = d20_11 * dr20

    p = Q(1) - q
    S = Q(1) - q * q
    B = Q(1) / q
    F = lambda x, y: (p + q * x) / (p + q * x + q * y)

    # 1. Parameter admissibility and root domination (root children are i.i.d. Bern(S), S > q):
    for nm, dv, delv in (
        ("21_10", d21_10, del21_10),
        ("21_11", d21_11, del21_11),
        ("20_10", d20_10, del20_10),
        ("20_11", d20_11, del20_11),
    ):
        check(Q(0) <= delv <= dv < Q(1, 2), "invalid d/delta " + nm)
    check(Q(0) <= w21 <= h21 <= Q(1), "invalid w21,h21")
    check(Q(0) <= w22 <= h22 <= Q(1), "invalid w22,h22")
    check(Q(0) <= w11 <= h11 <= Q(1), "invalid w11,h11")
    check(Q(0) < M <= Z <= Q(1), "invalid M,Z")
    check(S > q, "root edge density S must exceed q")

    def sing_factors(d10, del10, d11, del11):
        D10 = q * q + S * d10
        D11 = q * q + S * d11
        a10 = D10 - del10 * p * q
        b10 = D10 + del10 * p
        a11 = D11 - del11 * p * q
        b11 = D11 + del11 * p
        check(a10 > Q(0) and a11 > Q(0), "nonpositive singleton factor")
        return a10, b10, a11, b11, Q(1) / (Q(1) - 2 * d10), Q(1) / (Q(1) - 2 * d11)

    a10_21, b10_21, a11_21, b11_21, _, K11_21 = sing_factors(d21_10, del21_10, d21_11, del21_11)
    a10_20, b10_20, a11_20, b11_20, _, K11_20 = sing_factors(d20_10, del20_10, d20_11, del20_11)

    lam21_10 = b10_21 / a10_21
    lam21_11 = b11_21 / a11_21
    lam20_10 = b10_20 / a10_20
    lam20_11 = b11_20 / a11_20
    lam_max = max(Q(1), lam21_10, lam21_11, lam20_10, lam20_11)

    J21 = q / a11_21
    J20 = q / a11_20
    W_sing_21_lo = min(a10_21 / a11_21, b10_21 / b11_21)
    W_sing_21_hi = max(a10_21 / a11_21, b10_21 / b11_21)
    W_sing_20_lo = min(a10_20 / a11_20, b10_20 / b11_20)
    W_sing_20_hi = max(a10_20 / a11_20, b10_20 / b11_20)
    W_doub_21 = (Q(1) - 2 * d21_10) / (Q(1) - 2 * d21_11)
    W_doub_20 = (Q(1) - 2 * d20_10) / (Q(1) - 2 * d20_11)

    # 2. Bottom-up inductive closure of descendant likelihood ratios (q*A, q*W, p):
    #    - At m <= 1: A in [T_lo, B], W in [L_m1, B]
    #    - At m == 2: A in [H_lo, A2_hi], W in [L2_lo, W_hi]
    W_hi = max(
        B,
        W_sing_20_hi,
        W_doub_20,
        W_sing_21_hi / (Q(1) - h21 * p),
        W_doub_21 / (Q(1) - h22 * p),
        W_sing_21_hi * B,
        W_doub_21 * B,
    )
    check(Q(0) < H_lo <= T_lo <= Q(1) <= B, "invalid H_lo/T_lo ordering")
    r_max_m1 = (q * B) / (p + q * T_lo)
    f_hw = F(H_lo, W_hi)

    # Since 0 <= w <= h <= 1, on minority success (1 + w*r)/(1 + h*r) is decreasing in r >= 0
    # (minimized at r = r_max_m1, <= 1 at r = 0), and on minority failure (1 - w*p)/(1 - h*p) in [1, B]:
    for wc, hc in ((w11, h11), (w21, h21), (w22, h22)):
        check(Q(1) <= (Q(1) - wc * p) / (Q(1) - hc * p) <= B, "minority failure multiplier out of [1, B]")

    check(T_lo <= f_hw, "T_lo closure (1,0)")
    check(T_lo <= f_hw * (Q(1) + w11 * r_max_m1) / (Q(1) + h11 * r_max_m1), "T_lo closure (1,1)")

    f_hl21 = F(H_lo, lam21_11 * W_hi)
    f_hl20 = F(H_lo, lam20_11 * W_hi)
    check(H_lo <= J20 * f_hl20, "H_lo closure (2,0) j=1")
    check(H_lo <= K11_20 * f_hw * f_hw, "H_lo closure (2,0) j=2")
    check(H_lo <= J21 * f_hl21 * (Q(1) + w21 * r_max_m1) / (Q(1) + h21 * r_max_m1), "H_lo closure (2,1) j=1")
    check(H_lo <= K11_21 * f_hw * f_hw * (Q(1) + w22 * r_max_m1) / (Q(1) + h22 * r_max_m1), "H_lo closure (2,1) j=2")

    L_m1 = min(Q(1), F(T_lo, B))
    check(Q(1) / (Q(1) + h11 * r_max_m1) >= L_m1, "W_m1 lower closure")
    check(Q(1) / (Q(1) - h11 * p) <= B, "W_m1 upper closure")
    r_min_m1 = (q * L_m1) / (p + q * B)

    # Exhaustive supremum U = sup F(A, W) over every possible batch outcome at a published vertex:
    def f_mod_succ(A_hi, W_m_lo, wc, hc):
        return max(
            F(A_hi * (Q(1) + wc * r_min_m1) / (Q(1) + hc * r_min_m1), W_m_lo / (Q(1) + hc * r_min_m1)),
            F(A_hi * (Q(1) + wc * r_max_m1) / (Q(1) + hc * r_max_m1), W_m_lo / (Q(1) + hc * r_max_m1)),
        )

    def f_mod_fail(A_hi, W_m_lo, wc, hc):
        return F(A_hi * (Q(1) - wc * p) / (Q(1) - hc * p), W_m_lo / (Q(1) - hc * p))

    U = max(
        F(Q(1), Q(1)),
        F(Q(1), B), F(Q(1), L_m1),
        F(B, Q(1)),
        F(B, B), F(B, L_m1), f_mod_succ(Q(1), Q(1), w11, h11), f_mod_fail(Q(1), Q(1), w11, h11),
        F(B * B, Q(1)), F(J20, W_sing_20_lo), F(K11_20, W_doub_20),
        F(B * B, B), F(B * B, L_m1),
        f_mod_succ(J21, W_sing_21_lo, w21, h21), f_mod_fail(J21, W_sing_21_lo, w21, h21),
        f_mod_succ(K11_21, W_doub_21, w22, h22), f_mod_fail(K11_21, W_doub_21, w22, h22),
    )

    # 3. Top-down path posterior closure:
    #    - Minority edges always enter vertices with m <= 1 and map v -> v_out in [M, lam_max]
    #    - Majority edges (and root edges v=1) map v -> v_out in [Z, lam_max]
    def min_v_out(A_lo, A_hi, W_m_hi, wc, hc):
        return min(
            (q * A_lo * wc + p * hc) / (q * A_lo + p + q * lam_max * W_m_hi),
            (q * A_hi * wc + p * hc) / (q * A_hi + p + q * lam_max * W_m_hi),
        )

    def vmaj_20_1_at(v):
        return (b10_20 * q * v + b11_20 * p) / (q * q + a10_20 * q * v + a11_20 * p)

    def vmaj_21_1_at(v, m01, m11):
        return (b10_21 * q * v + b11_21 * p * m11) / (q * q * m01 + a10_21 * q * v + a11_21 * p * m11)

    def vmaj_21_2_at(m01, m11):
        w01 = q * U * m01
        w10 = (Q(1) - 2 * d21_10) * q * Z
        w11_v = (Q(1) - 2 * d21_11) * p * m11
        return (w10 + w11_v) / (w01 + w10 + w11_v)

    post_slacks = [
        lam_max - Q(1),
        lam_max - max(vmaj_20_1_at(Z), vmaj_20_1_at(lam_max)),
        lam_max - max(
            vmaj_21_1_at(Z, Q(1) + w21 * r_min_m1, Q(1) + h21 * r_min_m1),
            vmaj_21_1_at(lam_max, Q(1) + w21 * r_min_m1, Q(1) + h21 * r_min_m1),
            vmaj_21_1_at(Z, Q(1) + w21 * r_max_m1, Q(1) + h21 * r_max_m1),
            vmaj_21_1_at(lam_max, Q(1) + w21 * r_max_m1, Q(1) + h21 * r_max_m1),
            vmaj_21_1_at(Z, Q(1) - w21 * p, Q(1) - h21 * p),
            vmaj_21_1_at(lam_max, Q(1) - w21 * p, Q(1) - h21 * p),
        ),
        min_v_out(Q(1), B * B, Q(1), Q(1), Q(1)) - M,
        min_v_out(f_hw, Q(1), Q(1), w11, h11) - M,
        min_v_out(J21 * f_hl21, J21, W_sing_21_hi, w21, h21) - M,
        min_v_out(K11_21 * f_hw * f_hw, K11_21, W_doub_21, w22, h22) - M,
        F(M, Q(1)) - Z,
        (p * (Q(1) + h11 * r_min_m1) + q * M) / (p * (Q(1) + h11 * r_min_m1) + q * M + q * (Q(1) + w11 * r_min_m1)) - Z,
        (p * (Q(1) + h11 * r_max_m1) + q * M) / (p * (Q(1) + h11 * r_max_m1) + q * M + q * (Q(1) + w11 * r_max_m1)) - Z,
        (p * (Q(1) - h11 * p) + q * M) / (p * (Q(1) - h11 * p) + q * M + q * (Q(1) - w11 * p)) - Z,
        min(vmaj_20_1_at(Z), vmaj_20_1_at(lam_max)) - Z,
        ((Q(1) - 2 * d20_10) * q * Z + (Q(1) - 2 * d20_11) * p) / (q * U + (Q(1) - 2 * d20_10) * q * Z + (Q(1) - 2 * d20_11) * p) - Z,
        min(
            vmaj_21_1_at(Z, Q(1) + w21 * r_min_m1, Q(1) + h21 * r_min_m1),
            vmaj_21_1_at(lam_max, Q(1) + w21 * r_min_m1, Q(1) + h21 * r_min_m1),
        ) - Z,
        min(
            vmaj_21_1_at(Z, Q(1) + w21 * r_max_m1, Q(1) + h21 * r_max_m1),
            vmaj_21_1_at(lam_max, Q(1) + w21 * r_max_m1, Q(1) + h21 * r_max_m1),
        ) - Z,
        min(
            vmaj_21_1_at(Z, Q(1) - w21 * p, Q(1) - h21 * p),
            vmaj_21_1_at(lam_max, Q(1) - w21 * p, Q(1) - h21 * p),
        ) - Z,
        vmaj_21_2_at(Q(1) + w22 * r_min_m1, Q(1) + h22 * r_min_m1) - Z,
        vmaj_21_2_at(Q(1) + w22 * r_max_m1, Q(1) + h22 * r_max_m1) - Z,
        vmaj_21_2_at(Q(1) - w22 * p, Q(1) - h22 * p) - Z,
    ]
    check(min(post_slacks) >= Q(0) and min(post_slacks[1:]) > Q(0), "posterior path closure failed")

    # 4. Direct raw 4^(m+k) hidden-state stochastic domination across all 5 shapes,
    #    both affine endpoints v in {v_lo, lam_max}, and both arrival signs (+1, -1):
    states4 = ((0, 0), (0, 1), (1, 0), (1, 1))
    pi4 = (q * q, p * q, p * q, p * p)

    def edge_fn(a, b):
        return (a[0] and b[0]) or (a[1] and b[1]) or (a[0] and b[1])

    raw_slacks = []
    for m, k in ((0, 1), (1, 0), (1, 1), (2, 0), (2, 1)):
        n = m + k
        for v in (Z if m == 2 else M, lam_max):
            denom_v = Q(1) + q * v
            for sign in (1, -1):
                law = [Q(0)] * (1 << n)
                for t_st, wt in zip((1, 2, 3), (q, q * v, p)):
                    src = states4[t_st][::sign]
                    for inds in product(range(4), repeat=n):
                        prob = wt / denom_v
                        for b0 in inds:
                            prob *= pi4[b0]
                        ch = [states4[b0][::sign] for b0 in inds]

                        def conn(i, orient):
                            a, b = src, ch[i]
                            return edge_fn(a, b) if sign * orient == 1 else edge_fn(b, a)

                        jm = sum((1 << i) for i in range(m) if conn(i, 1))
                        opts = [(jm, Q(1))]
                        if jm == 3 and t_st != 1:
                            if k == 1:
                                dc = d21_10 if t_st == 2 else d21_11
                                delc = del21_10 if t_st == 2 else del21_11
                            else:
                                dc = d20_10 if t_st == 2 else d20_11
                                delc = del20_10 if t_st == 2 else del20_11
                            tilt = delc * (int(inds[0] == 2) - int(inds[1] == 2))
                            opts = [(3, Q(1) - 2 * dc), (1, dc + tilt), (2, dc - tilt)]
                        for pub, z_opt in opts:
                            check(z_opt >= Q(0), "negative thinning option weight")
                            rate = Q(0)
                            if k and conn(m, -1):
                                if inds[m] == 1 and t_st != 2:
                                    j_cnt = pub.bit_count()
                                    if (m, j_cnt) == (2, 1):
                                        rate = w21 if t_st == 1 else h21
                                    elif (m, j_cnt) == (2, 2):
                                        rate = w22 if t_st == 1 else h22
                                    elif (m, j_cnt) == (1, 1):
                                        rate = w11 if t_st == 1 else h11
                                    else:
                                        rate = Q(1)
                                else:
                                    rate = Q(1)
                            law[pub] += prob * z_opt * (Q(1) - rate)
                            if k:
                                law[pub | (1 << m)] += prob * z_opt * rate
                check(sum(law) == Q(1), "published batch law does not sum to 1")
                for ev in range(1, (1 << (1 << n)) - 1):
                    ids = [i for i in range(1 << n) if (ev >> i) & 1]
                    if all((ev >> (i | (1 << j))) & 1 for i in ids for j in range(n)):
                        gap = sum(law[i] - (q ** i.bit_count()) * (p ** (n - i.bit_count())) for i in ids)
                        raw_slacks.append(gap)

    check(len(raw_slacks) == 112 and min(raw_slacks) > Q(0), "raw 112 upset domination check failed")
    print(
        f"[lower] Certified p_c^site(Z^2) >= {LOWER_STR} ({q}): "
        f"verified {len(post_slacks)} posterior bounds and {len(raw_slacks)} direct raw 4^(m+k) upsets",
        file=sys.stderr,
    )
    return q


# =============================================================================
# PART 2: EXACT INTEGER UPPER BOUND (p_c^site(Z^2) <= 0.6125)
# =============================================================================

Q0_NUM = 50001
Q0_DEN = 100000

P_NUM = 6125
P_DEN = 10000
UPPER_STR = "0.6125"

SHIFTS = [(0, 0), (2, 0), (2, 2), (0, 2)]
REMOVED_FACES = [[(1, 1)], [(3, 1)], [(0, 0), (0, 2), (2, 0), (2, 2), (3, 3)], [(1, 3)]]

HALF_DEN = 100000000
W_FIELDS = [
    [
        334438, 293686, 299148, 315457, 337736, 418174, 521317, 324413, 389205, 378706,
        396130, 276660, 267342, 3020, 484776, 397964, 399962, 956169, 442746, 396649,
        309219, 308221, 440054, 308469, 168238, 178873, 308717, 6, 102164, 291915,
        359628, 321796, 521844, 539165, 345996, 394965, 400786, 295397, 118834, 255246,
        440383, 463332, 7, 8, 65800, 372383, 435446, 403478, 919506, 424123,
        464918, 454404, 611919, 649808, 346242, 464793, 545592, 505197, 342200, 219960,
        70102, 722, 373153, 307069, 323710, 298973, 382744, 370247, 153921, 73374,
        254155, 288410, 304139, 494700, 194788, 654542, 309218, 210978, 379498, 855019,
        626868, 401023, 247494, 391982, 693453, 783389, 397045, 480572, 334374, 442698,
        632380, 695092, 387273, 494901, 411456, 438249, 368452, 420266, 739195, 607325,
        576258, 447478, 267113, 352394, 228469, 112946, 131953, 289641, 269545, 172152,
        424110, 410862, 624969, 591618, 277046, 298136, 364243, 370758, 397694, 408217,
        568592, 538950, 314625, 366742, 437680, 465554, 406153, 481234, 373355, 457953,
        482893, 902226, 759940, 484991, 479260, 1120052,
    ],
    [
        77605, 250097, 213169, 187805, 440686, 401679, 343245, 584792, 487645, 178249,
        161335, 80454, 24, 186145, 617322, 624485, 276207, 459359, 794472, 627890,
        188212, 666069, 567868, 317584, 43, 295441, 177230, 3, 11, 9,
        273459, 84948, 380567, 405654, 244497, 175797, 429819, 334337, 57120, 3307,
        257972, 419762, 4, 4, 128683, 145868, 468698, 381070, 467342, 444573,
        391567, 585465, 775090, 714575, 277274, 492277, 481315, 455869, 125855, 15,
        24, 35355, 554764, 318991, 133257, 368820, 221380, 183752, 2524, 15851,
        519623, 270394, 134980, 747851, 40455, 314071, 147611, 202687, 213263, 996731,
        606623, 95787, 19339, 596864, 668975, 941601, 423751, 408639, 297402, 534292,
        958039, 1148127, 252627, 342763, 279242, 330366, 251371, 394413, 610774, 582126,
        808554, 626601, 266102, 458515, 44584, 7, 8, 342349, 444162, 648649,
        513633, 660477, 880953, 1010146, 123010, 495755, 231960, 327614, 434107, 557132,
        687038, 681653, 478901, 407274, 667737, 788222, 520049, 676504, 420237, 543493,
        557062, 1188574, 1125763, 1141528, 646586, 1265148,
    ],
    [
        516, 100983, 77532, 16304, 303347, 678276, 359513, 219672, 270769, 236759,
        59896, 587, 88576, 251626, 160127, 666848, 341787, 636956, 122836, 278401,
        276836, 333151, 213089, 294701, 252949, 434633, 6200, 103019, 126862, 223849,
        154492, 291882, 288999, 385203, 75593, 257224, 186718, 320243, 109523, 239560,
        342370, 440845, 37881, 92518, 106853, 198843, 491611, 554321, 430012, 613121,
        33766, 320210, 413990, 446130, 338344, 554130, 484358, 655410, 178046, 587,
        93626, 72326, 17077, 304614, 449497, 395233, 219827, 379571, 320487, 476342,
        125267, 547486, 595197, 679551, 4316, 207489, 19, 118831, 227133, 622535,
        712795, 75032, 431968, 687516, 272789, 582657, 300218, 188590, 224355, 408651,
        622657, 901168, 397388, 622922, 376872, 620717, 409412, 756229, 884227, 1193570,
        111194, 275374, 267627, 270438, 335754, 309414, 422858, 415687, 539936, 688493,
        125168, 333150, 351210, 402291, 321398, 582580, 540550, 730544, 386114, 645852,
        701668, 687805, 516638, 898493, 709503, 1091702, 474495, 756563, 187231, 616030,
        597891, 1223385, 1195064, 1289418, 981687, 1659218,
    ],
]

PERIM = [
    (0, 0), (1, 0), (2, 0), (3, 0),
    (3, 1), (3, 2), (3, 3),
    (2, 3), (1, 3), (0, 3),
    (0, 2), (0, 1),
]
PERIM_IDX = {v: i for i, v in enumerate(PERIM)}
PERIM_SITES = [x * 4 + y for (x, y) in PERIM]
D2_OPS = ("id", "fx", "fy", "r180")


def canon_part(arr):
    cmap = {}
    nxt = 1
    out = []
    for c in arr:
        if c == 0:
            out.append(0)
        else:
            v = cmap.get(c)
            if v is None:
                v = nxt
                nxt += 1
                cmap[c] = v
            out.append(v)
    return tuple(out)


def build_C12():
    def set_partitions(n):
        if n == 0:
            return [()]
        if n == 1:
            return [(1,)]
        res = []
        for p_sub in set_partitions(n - 1):
            mx = max(p_sub)
            for c in range(1, mx + 2):
                res.append(p_sub + (c,))
        return res

    part_cache = [set_partitions(k) for k in range(7)]
    states = set()
    for mask in range(1 << 12):
        if mask == 0:
            states.add((0,) * 12)
            continue
        if mask == (1 << 12) - 1:
            states.add((1,) * 12)
            continue
        start0 = 0
        while (mask >> start0) & 1:
            start0 += 1
        runs = []
        i = (start0 + 1) % 12
        while i != start0:
            if (mask >> i) & 1:
                run = [i]
                j = (i + 1) % 12
                while j != start0 and ((mask >> j) & 1):
                    run.append(j)
                    j = (j + 1) % 12
                runs.append(run)
                i = j
            else:
                i = (i + 1) % 12
        for sp_part in part_cache[len(runs)]:
            arr = [0] * 12
            for run, lbl in zip(runs, sp_part):
                for v in run:
                    arr[v] = lbl
            states.add(canon_part(arr))
    states = sorted(states)
    check(len(states) == 33474, "C_12 size must be 33474")
    st_to_idx = {s: i for i, s in enumerate(states)}
    return states, st_to_idx


def d2_perim_perms():
    def tr(x, y, op):
        if op == "id":
            return (x, y)
        if op == "fx":
            return (3 - x, y)
        if op == "fy":
            return (x, 3 - y)
        if op == "r180":
            return (3 - x, 3 - y)
        raise ValueError(op)

    return [[PERIM_IDX[tr(x, y, op)] for (x, y) in PERIM] for op in D2_OPS]


def dominates_direct(p_lo, p_hi):
    if p_lo == p_hi:
        return False
    for i in range(12):
        if p_lo[i] != 0 and p_hi[i] == 0:
            return False
    for i in range(12):
        ci = p_lo[i]
        if ci == 0:
            continue
        hi_i = p_hi[i]
        for j in range(i + 1, 12):
            if p_lo[j] == ci and p_hi[j] != hi_i:
                return False
    return True


def build_d2_orbits_and_hasse(states, st_to_idx):
    perms = d2_perim_perms()
    n_st = len(states)
    sym_action = [[0] * n_st for _ in range(4)]
    for hi, pm in enumerate(perms):
        row = sym_action[hi]
        for i, st in enumerate(states):
            row[i] = st_to_idx[canon_part([st[pm[k]] for k in range(12)])]

    orb_id = [0] * n_st
    rep_to_orb = {}
    orb_reps = []
    for i in range(n_st):
        rep_idx = min(sym_action[hi][i] for hi in range(4))
        oid = rep_to_orb.get(rep_idx)
        if oid is None:
            oid = len(orb_reps)
            rep_to_orb[rep_idx] = oid
            orb_reps.append(rep_idx)
        orb_id[i] = oid

    witness = {}
    for u_oid, u_idx in enumerate(orb_reps):
        st = states[u_idx]
        for i in range(12):
            if st[i] == 0:
                arr = list(st)
                left = arr[(i - 1) % 12]
                right = arr[(i + 1) % 12]
                if left == 0 and right == 0:
                    arr[i] = 99
                elif left == 0:
                    arr[i] = right
                elif right == 0:
                    arr[i] = left
                else:
                    keep = left if left < right else right
                    drop = right if left < right else left
                    if keep != drop:
                        for j in range(12):
                            if arr[j] == drop:
                                arr[j] = keep
                    arr[i] = keep
                v_idx = st_to_idx[canon_part(arr)]
                v_oid = orb_id[v_idx]
                if u_oid != v_oid and (u_oid, v_oid) not in witness:
                    witness[(u_oid, v_oid)] = (u_idx, v_idx)
        mx = max(st)
        for a in range(1, mx + 1):
            for b in range(a + 1, mx + 1):
                arr = [a if c == b else c for c in st]
                v_idx = st_to_idx[canon_part(arr)]
                v_oid = orb_id[v_idx]
                if u_oid != v_oid and (u_oid, v_oid) not in witness:
                    witness[(u_oid, v_oid)] = (u_idx, v_idx)

    return orb_id, len(orb_reps), sorted(witness.keys()), witness, sym_action


def build_half_tile_geometry():
    def fy8(m):
        out = 0
        for hx in range(2):
            for hy in range(4):
                if (m >> (hx * 4 + hy)) & 1:
                    out |= 1 << (hx * 4 + (3 - hy))
        return out

    h_orb_id = [0] * 256
    rep_map = {}
    h_orb_sizes = []
    for m in range(256):
        rep = m if m < fy8(m) else fy8(m)
        oid = rep_map.get(rep)
        if oid is None:
            oid = len(h_orb_sizes)
            rep_map[rep] = oid
            h_orb_sizes.append(0)
        h_orb_id[m] = oid
        h_orb_sizes[oid] += 1
    check(len(h_orb_sizes) == 136, "2x4 fy-orbits must be 136")

    placements = {}
    for mode_name in ("H_out", "H_in", "V_out", "V_in"):
        idx1 = [0] * 65536
        idx2 = [0] * 65536
        bits1 = []
        bits2 = []
        for hx in range(2):
            for hy in range(4):
                if mode_name == "H_out":
                    b1, b2 = hx * 4 + hy, (3 - hx) * 4 + hy
                elif mode_name == "H_in":
                    b1, b2 = (1 - hx) * 4 + hy, (2 + hx) * 4 + hy
                elif mode_name == "V_out":
                    b1, b2 = hy * 4 + hx, hy * 4 + (3 - hx)
                else:
                    b1, b2 = hy * 4 + (1 - hx), hy * 4 + (2 + hx)
                bits1.append(b1)
                bits2.append(b2)
        for m in range(65536):
            m1 = 0
            m2 = 0
            for k in range(8):
                if (m >> bits1[k]) & 1:
                    m1 |= 1 << k
                if (m >> bits2[k]) & 1:
                    m2 |= 1 << k
            idx1[m] = h_orb_id[m1]
            idx2[m] = h_orb_id[m2]
        placements[mode_name] = (idx1, idx2)
    return h_orb_sizes, placements


def tile_state_map(st_to_idx, faces):
    adj_bits = [0] * 16
    for x in range(4):
        for y in range(4):
            u = x * 4 + y
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nx, ny = x + dx, y + dy
                if 0 <= nx < 4 and 0 <= ny < 4:
                    adj_bits[u] |= 1 << (nx * 4 + ny)
    for fx, fy in faces:
        a = fx * 4 + fy
        b = (fx + 1) * 4 + (fy + 1)
        c = (fx + 1) * 4 + fy
        d = fx * 4 + (fy + 1)
        adj_bits[a] |= 1 << b
        adj_bits[b] |= 1 << a
        adj_bits[c] |= 1 << d
        adj_bits[d] |= 1 << c

    perim_bits = [1 << s for s in PERIM_SITES]
    state_map = [0] * 65536
    for mask in range(1, 65536):
        labels = [0] * 12
        visited = 0
        cid = 0
        for pi in range(12):
            pb = perim_bits[pi]
            if (mask & pb) and not (visited & pb):
                cid += 1
                comp = pb
                frontier = pb
                while frontier:
                    nxt = 0
                    f = frontier
                    while f:
                        lsb = f & -f
                        f ^= lsb
                        nxt |= adj_bits[lsb.bit_length() - 1]
                    nxt &= mask & ~comp
                    comp |= nxt
                    frontier = nxt
                visited |= comp
                for pj in range(pi, 12):
                    if comp & perim_bits[pj]:
                        labels[pj] = cid
        state_map[mask] = st_to_idx[tuple(labels)]
    return state_map


def exact_iid_full(num, den, state_map, n_st):
    check(0 <= num <= den and den > 0, "invalid iid fraction")
    q_pow = [num ** k for k in range(17)]
    r_pow = [(den - num) ** k for k in range(17)]
    w_pc = [q_pow[k] * r_pow[16 - k] for k in range(17)]
    res = [0] * n_st
    for mask in range(65536):
        res[state_map[mask]] += w_pc[mask.bit_count()]
    total_den = den ** 16
    check(sum(res) == total_den, "iid total denominator mismatch")
    return res, total_den


def exact_half_full(w, idx1, idx2, state_map, n_st, S_den):
    res = [0] * n_st
    for mask in range(65536):
        res[state_map[mask]] += w[idx1[mask]] * w[idx2[mask]]
    total_den = S_den * S_den
    check(sum(res) == total_den, "half-tile product denominator mismatch")
    return res, total_den


def check_d2_invariant_and_collapse(num_full, sym_action, orb_id, n_orb):
    n_st = len(num_full)
    for hi in range(1, 4):
        act = sym_action[hi]
        for x in range(n_st):
            check(num_full[act[x]] == num_full[x], "measure not D2_xy-invariant")
    num_orb = [0] * n_orb
    for x in range(n_st):
        num_orb[orb_id[x]] += num_full[x]
    return num_orb


def exact_bigint_dinic(n_nodes, edges, num_lo, num_hi):
    S_node = n_nodes
    T_node = n_nodes + 1
    adj = [[] for _ in range(n_nodes + 2)]

    def add_edge(u, v, cap):
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    tot_src = 0
    tot_snk = 0
    for x in range(n_nodes):
        d = num_lo[x] - num_hi[x]
        if d > 0:
            add_edge(S_node, x, d)
            tot_src += d
        elif d < 0:
            add_edge(x, T_node, -d)
            tot_snk += -d
    check(tot_src == tot_snk, "source/sink total mismatch")
    if tot_src == 0:
        return []

    inf_cap = tot_src
    orig_edges = []
    for u, v in edges:
        idx_e = len(adj[u])
        add_edge(u, v, inf_cap)
        orig_edges.append((u, v, idx_e))

    sys.setrecursionlimit(max(25000, n_nodes + 1000))
    flow = 0
    while True:
        level = [-1] * (n_nodes + 2)
        level[S_node] = 0
        q = deque([S_node])
        while q:
            u = q.popleft()
            lu = level[u] + 1
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] == -1:
                    level[v] = lu
                    q.append(v)
        if level[T_node] == -1:
            break
        it = [0] * (n_nodes + 2)

        def dfs(u, pushed):
            if u == T_node or pushed == 0:
                return pushed
            edges_u = adj[u]
            n_eu = len(edges_u)
            while it[u] < n_eu:
                e = edges_u[it[u]]
                v = e[0]
                if e[1] > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < e[1] else e[1])
                    if tr > 0:
                        e[1] -= tr
                        adj[v][e[2]][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(S_node, inf_cap)
            if pushed == 0:
                break
            flow += pushed

    check(flow == tot_src, f"Dinic max-flow deficit: {tot_src - flow}")
    sparse_flow = []
    for u, v, idx_e in orig_edges:
        used = inf_cap - adj[u][idx_e][1]
        if used > 0:
            sparse_flow.append((u, v, used))
    return sparse_flow


def verify_lifted_unquotiented(states, witness, sym_action, sparse_flow, num_lo_full, num_hi_full):
    n_st = len(states)
    net = [0] * n_st
    lifted_edges = 0
    for u_oid, v_oid, f in sparse_flow:
        check(f > 0, "nonpositive flow on active arc")
        u0, v0 = witness[(u_oid, v_oid)]
        for hi in range(4):
            hu = sym_action[hi][u0]
            hv = sym_action[hi][v0]
            check(dominates_direct(states[hu], states[hv]), "invalid poset relation on lifted arc")
            net[hu] += f
            net[hv] -= f
            lifted_edges += 1
    for x in range(n_st):
        expected = 4 * (num_lo_full[x] - num_hi_full[x])
        check(net[x] == expected, f"flow conservation failed at unquotiented state {x}")
    return lifted_edges


def verify_upper_bound():
    check(Q(Q0_NUM, Q0_DEN) > Q(1, 2), "starting density q_0 on L(Z^2) must strictly exceed 1/2")
    n_steps = len(SHIFTS)
    check(len(REMOVED_FACES) == n_steps and len(W_FIELDS) == n_steps - 1, "step/field count mismatch")

    states, st_to_idx = build_C12()
    n_st = len(states)
    orb_id, n_orb, orb_edges, witness, sym_action = build_d2_orbits_and_hasse(states, st_to_idx)
    check(n_orb == 8555, "D2_xy orbit count on C_12 must be 8555")
    h_orb_sizes, placements = build_half_tile_geometry()

    for w in W_FIELDS:
        check(len(w) == 136 and all(isinstance(v, int) and v >= 0 for v in w), "invalid half-tile weight vector")
        check(sum(sz * v for sz, v in zip(h_orb_sizes, w)) == HALF_DEN, "half-tile weights do not sum to HALF_DEN")

    step_axes = []
    for k in range(n_steps - 1):
        sx0, sy0 = SHIFTS[k]
        sx1, sy1 = SHIFTS[k + 1]
        dx, dy = (sx1 - sx0) % 4, (sy1 - sy0) % 4
        check((dx, dy) in ((2, 0), (0, 2)), "consecutive shifts must differ by (+2,0) or (0,+2) mod 4")
        step_axes.append("H" if (dx, dy) == (2, 0) else "V")

    all_black = {(x, y) for x in range(4) for y in range(4) if (x + y) % 2 == 0}
    check(len(all_black) == 8, "B_4 must have 8 periodic black squares")
    remaining = set(all_black)
    tile_maps_cache = {}

    def get_map(local_faces):
        key = tuple(sorted(local_faces))
        mp = tile_maps_cache.get(key)
        if mp is None:
            mp = tile_state_map(st_to_idx, key)
            tile_maps_cache[key] = mp
        return mp

    total_lifted = 0
    for k in range(n_steps):
        sx, sy = SHIFTS[k]
        rem_k = set(REMOVED_FACES[k])
        check(len(rem_k) == len(REMOVED_FACES[k]), "duplicate face in REMOVED_FACES")
        check(rem_k.issubset(remaining), "removed face not in remaining set")
        for gx, gy in rem_k:
            lx, ly = (gx - sx) % 4, (gy - sy) % 4
            check(0 <= lx <= 2 and 0 <= ly <= 2, "removed face is not strictly interior to 4x4 tile")

        before_local = [
            ((gx - sx) % 4, (gy - sy) % 4)
            for (gx, gy) in remaining
            if 0 <= (gx - sx) % 4 <= 2 and 0 <= (gy - sy) % 4 <= 2
        ]
        remaining -= rem_k
        after_local = [
            ((gx - sx) % 4, (gy - sy) % 4)
            for (gx, gy) in remaining
            if 0 <= (gx - sx) % 4 <= 2 and 0 <= (gy - sy) % 4 <= 2
        ]

        map_lo = get_map(before_local)
        map_hi = get_map(after_local)

        if k == 0:
            raw_lo, den_lo = exact_iid_full(Q0_NUM, Q0_DEN, map_lo, n_st)
        else:
            idx1_in, idx2_in = placements[step_axes[k - 1] + "_in"]
            raw_lo, den_lo = exact_half_full(W_FIELDS[k - 1], idx1_in, idx2_in, map_lo, n_st, HALF_DEN)

        if k == n_steps - 1:
            raw_hi, den_hi = exact_iid_full(P_NUM, P_DEN, map_hi, n_st)
        else:
            idx1_out, idx2_out = placements[step_axes[k] + "_out"]
            raw_hi, den_hi = exact_half_full(W_FIELDS[k], idx1_out, idx2_out, map_hi, n_st, HALF_DEN)

        g_den = math.gcd(den_lo, den_hi)
        mul_lo = den_hi // g_den
        mul_hi = den_lo // g_den
        num_lo_full = [v * mul_lo for v in raw_lo]
        num_hi_full = [v * mul_hi for v in raw_hi]

        num_lo_orb = check_d2_invariant_and_collapse(num_lo_full, sym_action, orb_id, n_orb)
        num_hi_orb = check_d2_invariant_and_collapse(num_hi_full, sym_action, orb_id, n_orb)

        sparse_flow = exact_bigint_dinic(n_orb, orb_edges, num_lo_orb, num_hi_orb)
        lifted = verify_lifted_unquotiented(states, witness, sym_action, sparse_flow, num_lo_full, num_hi_full)
        total_lifted += lifted
        print(
            f"[upper] step {k} ({len(before_local)}->{len(after_local)} internal faces): "
            f"{len(sparse_flow)} orbit arcs -> {lifted} lifted arcs verified on all 33,474 states",
            file=sys.stderr,
        )

    check(len(remaining) == 0, "all 8 black-face classes must be removed at end of chain")
    p_upper = Q(P_NUM, P_DEN)
    check(Q(UPPER_STR) == p_upper, "UPPER_STR mismatch")
    print(
        f"[upper] Certified p_c^site(Z^2) <= {UPPER_STR} ({p_upper}) across {n_steps} steps "
        f"({total_lifted} total lifted arcs on C_12)",
        file=sys.stderr,
    )
    return p_upper


def main():
    lo_q = verify_lower_bound()
    hi_q = verify_upper_bound()
    check(lo_q < hi_q, "lower bound must be strictly less than upper bound")
    print(json.dumps({"interval": [LOWER_STR, UPPER_STR]}))


if __name__ == "__main__":
    main()
