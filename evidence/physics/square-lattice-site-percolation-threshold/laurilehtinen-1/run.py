#!/usr/bin/env python3
"""Exact-rational certificate proving p_c^{site}(Z^2) >= 0.55936.

Self-contained Python 3.12 standard-library verifier (exact fractions.Fraction
arithmetic only; no floating-point numbers are used in any verification step).

Method:
  Two-layer matching-lattice exploration (van den Berg & Ermakov 1996) with
  conditional tree-message invariants and a new two-stage, child-state-selective
  50/50 symmetrized thinning rule on natural double majority successes.

Outputs {"interval": ["0.55936", "0.666894"]} on the final line of stdout,
pairing the newly certified lower bound 0.55936 = 13984/25000 with the
refereed upper bound 0.666894 of Oberly and Wierman (2024).
"""

from fractions import Fraction as F
from itertools import product
import json
import sys


# Certified target lower bound q and permitted refereed upper bound.
Q_STR = "0.55936"
UPPER_STR = "0.666894"

# Four rational thinning parameters (h_m0 = 1: no thinning when m = 0).
Q = F(Q_STR)
P = F(1) - Q
GW_S = F("0.6663")   # 01-retention weight on m=2 natural double success when k=1, y_min=1
GW_A = F("0.8074")   # 01-retention weight on m=2 natural double success when k=0 (absent minority)
H_M2 = F("0.9601")   # minority 01-retention when m=2
H_M1 = F("0.8131")   # minority 01-retention when m=1
H_M0 = F(1)          # minority 01-retention when m=0

# Rational invariant certificates indexed by incoming majority edge-factor label:
#   '1'   : alpha = 1
#   '10s' : alpha = alpha_10(s)  (context k=1, y_min=1, single majority success)
#   '10a' : alpha = alpha_10(a)  (context k=0, single majority success)
#   '11s' : alpha = GW_S         (context k=1, y_min=1, double majority success)
#   '11a' : alpha = GW_A         (context k=0, double majority success)
T_BOUNDS = {
    "1":   F("343153/1000000"),
    "10s": F("171843/500000"),
    "10a": F("343347/1000000"),
    "11s": F("17417/50000"),
    "11a": F("21633/62500"),
}
U_BOUNDS = {
    "1":   F("902481/1000000"),
    "10s": F("2893/3125"),
    "10a": F("910847/1000000"),
    "11s": F("1189991/1000000"),
    "11a": F("524361/500000"),
}
V_MIN_LB = F("81971/200000")
Z_BOUNDS = {
    "10s": F("408449/1000000"),
    "10a": F("438743/1000000"),
    "11s": F("45097/100000"),
    "11a": F("268201/500000"),
    "1":   F("459073/1000000"),
}
M_BOUNDS = {
    "10s": F("86033/200000"),
    "10a": F("219371/500000"),
    "11s": F("236569/500000"),
    "11a": F("268201/500000"),
    "1":   F("7173/15625"),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"Certificate verification failed: {msg}")


def upsets(dim: int) -> list[int]:
    """Return bitmasks of all nontrivial upward-closed subsets of {0,1}^dim."""
    masks = [0, 1]
    for j in range(dim):
        w = 1 << j
        masks = [lo | (hi << w) for lo in masks for hi in masks if (lo & hi) == lo]
    full = (1 << (1 << dim)) - 1
    return [m for m in masks if m not in (0, full)]


def f_ratio(al: F, x01: F, x10: F) -> F:
    """Branch/message ratio F_alpha(X01, X10) = (p + q*X01) / (p + alpha*q*X01 + q*X10)."""
    return (P + Q * x01) / (P + al * Q * x01 + Q * x10)


def main() -> None:
    require(F(0) < Q < F(1) and P == F(1) - Q, "parameter q range")
    for name, val in (("GW_S", GW_S), ("GW_A", GW_A), ("H_M2", H_M2), ("H_M1", H_M1), ("H_M0", H_M0)):
        require(F(0) < val <= F(1), f"{name} in (0, 1]")

    gws = {"s": GW_S, "f": F(1), "a": GW_A}
    dm = {c: (F(1) - gws[c]) * P * Q for c in ("s", "f", "a")}
    fd = {c: Q * Q + dm[c] for c in ("s", "f", "a")}
    al10 = {c: (Q * Q + dm[c] * (F(1) + gws[c]) / F(2)) / fd[c] for c in ("s", "f", "a")}
    al_vals = {"1": F(1), "10s": al10["s"], "10a": al10["a"], "11s": GW_S, "11a": GW_A}
    al_min = min(GW_S, GW_A)
    for k, v in al_vals.items():
        require(al_min <= v <= F(1), f"alpha[{k}] range")

    b_maj = F(1) / Q

    def a_maj(al: F) -> F:
        return F(1) / (F(1) + al * Q)

    def a_min(h: F) -> F:
        return F(1) / (F(1) + h * Q)

    def b_min(h: F) -> F:
        return F(1) / (F(1) - h * P)

    # ------------------------------------------------------------------
    # Stage 1: Exact brute-force audit of the 2-majority thinning kernel
    # and bilinear factorization over all 3 contexts, 3 parent states,
    # 16 child-state pairs, and 9 basis subtree weight pairs.
    # ------------------------------------------------------------------
    priors = [Q * Q, P * Q, P * Q, P * P]  # states: 0=00, 1=01, 2=10, 3=11

    def e_maj(s: int, t: int) -> int:
        if s == 1:
            return 1 if t in (1, 3) else 0
        return 1 if t != 0 else 0

    def g_child(gw: F, t: int) -> F:
        return gw if t == 1 else F(1)

    basis_wts = [
        [F(0), F(1), F(0), F(0)],
        [F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(1)],
    ]
    fact_checks = 0
    for c_name in ("s", "a", "f"):
        gw_c = gws[c_name]
        fd_c = fd[c_name]
        a10_c = al10[c_name]
        for s in (1, 2, 3):
            for t1, t2 in product(range(4), repeat=2):
                e1, e2 = e_maj(s, t1), e_maj(s, t2)
                if e1 == 1 and e2 == 1 and s in (2, 3):
                    g1, g2 = g_child(gw_c, t1), g_child(gw_c, t2)
                    pm = [F(0), (F(1) + g1) / F(2) * (F(1) - g2), (F(1) - g1) * (F(1) + g2) / F(2), g1 * g2]
                else:
                    pm = [F(1) if y == e1 + 2 * e2 else F(0) for y in range(4)]
                require(sum(pm) == F(1), f"prob sum c={c_name} s={s} t=({t1},{t2})")
                for y, pr in enumerate(pm):
                    require(pr >= F(0), f"prob nonneg c={c_name} s={s} y={y}")
                    if pr > F(0):
                        require((y & 1) <= e1 and ((y >> 1) & 1) <= e2, f"thinning domination c={c_name}")
            for wt1, wt2 in product(basis_wts, repeat=2):
                def ev_child(wt: list[F], al: F) -> F:
                    if s == 1:
                        return priors[1] * wt[1] + priors[3] * wt[3]
                    return al * priors[1] * wt[1] + priors[2] * wt[2] + priors[3] * wt[3]

                for y in range(4):
                    y1, y2 = y & 1, (y >> 1) & 1
                    lhs = F(0)
                    for t1, t2 in product(range(4), repeat=2):
                        e1, e2 = e_maj(s, t1), e_maj(s, t2)
                        if e1 == 1 and e2 == 1 and s in (2, 3):
                            g1, g2 = g_child(gw_c, t1), g_child(gw_c, t2)
                            pr = [F(0), (F(1) + g1) / F(2) * (F(1) - g2), (F(1) - g1) * (F(1) + g2) / F(2), g1 * g2][y]
                        else:
                            pr = F(1) if y == e1 + 2 * e2 else F(0)
                        w = priors[t1] * priors[t2]
                        if y1:
                            w *= wt1[t1]
                        if y2:
                            w *= wt2[t2]
                        lhs += w * pr
                    if y == 0:
                        rhs = Q * Q if s == 1 else Q ** 4
                    elif y == 1:
                        rhs = (Q if s == 1 else fd_c) * ev_child(wt1, a10_c)
                    elif y == 2:
                        rhs = (Q if s == 1 else fd_c) * ev_child(wt2, a10_c)
                    else:
                        rhs = ev_child(wt1, gw_c) * ev_child(wt2, gw_c)
                    require(lhs == rhs, f"bilinear factorization c={c_name} s={s} y={y}")
                    fact_checks += 1

    # ------------------------------------------------------------------
    # Stage 2: Exact upward branch-ratio invariants [T_alpha, U_alpha].
    # ------------------------------------------------------------------
    def d_min(h: F) -> F:
        return min(
            a_min(h),
            f_ratio(F(1), F(1), h * b_min(H_M0)),
            f_ratio(F(1), b_maj, h * b_min(H_M1)),
            f_ratio(F(1), T_BOUNDS["1"], h * b_min(H_M1)),
        )

    d2, d1, d0 = d_min(H_M2), d_min(H_M1), d_min(H_M0)
    require(F(0) < d2 <= a_min(H_M2) <= F(1) <= b_min(H_M2), "d2 ordering")
    require(F(0) < d1 <= a_min(H_M1) <= F(1) <= b_min(H_M1), "d1 ordering")
    require(F(0) < d0 <= a_min(H_M0) <= F(1) <= b_min(H_M0), "d0 ordering")

    w_lo = {"s": d2, "f": b_min(H_M2), "a": F(1)}
    w_hi = {"s": F(1), "f": b_min(H_M2), "a": F(1)}
    ctx_k10 = {"s": "10s", "f": "1", "a": "10a"}
    ctx_k11 = {"s": "11s", "f": "1", "a": "11a"}

    # All (X01_lo, X01_hi, X10_lo, X10_hi) boxes for an expanded majority child.
    boxes = [
        (F(1), F(1), d0, b_min(H_M0)),
        (b_maj, b_maj, d1, b_min(H_M1)),
        (T_BOUNDS["1"], U_BOUNDS["1"], d1, b_min(H_M1)),
    ]
    for c in ("s", "f", "a"):
        bf = Q / fd[c]
        k10, k11 = ctx_k10[c], ctx_k11[c]
        boxes.append((b_maj * b_maj, b_maj * b_maj, w_lo[c], w_hi[c]))
        boxes.append((T_BOUNDS[k10] * bf, U_BOUNDS[k10] * bf, w_lo[c], w_hi[c]))
        boxes.append((T_BOUNDS[k11] * T_BOUNDS[k11], U_BOUNDS[k11] * U_BOUNDS[k11], w_lo[c], w_hi[c]))

    for k, al in al_vals.items():
        require(F(0) < T_BOUNDS[k] <= a_maj(al) <= U_BOUNDS[k], f"leaf ratio {k}")
        for xlo, xhi, wlo, whi in boxes:
            require(f_ratio(al, xlo, whi) >= T_BOUNDS[k], f"T_BOUNDS[{k}]")
            require(f_ratio(al, xhi, wlo) <= U_BOUNDS[k], f"U_BOUNDS[{k}]")

    # ------------------------------------------------------------------
    # Stage 3: Type-changing effective input lower bound V_MIN_LB.
    # ------------------------------------------------------------------
    av_m2_s = min(b_maj * b_maj, T_BOUNDS["10s"] * Q / fd["s"], T_BOUNDS["11s"] * T_BOUNDS["11s"])
    av_m1 = min(b_maj, T_BOUNDS["1"])
    require(F(0) < V_MIN_LB <= F(1), "V_MIN_LB range")
    require(H_M2 * f_ratio(F(1), al_min * av_m2_s, F(1)) >= V_MIN_LB, "V_MIN_LB m=2")
    require(H_M1 * f_ratio(F(1), al_min * av_m1, F(1)) >= V_MIN_LB, "V_MIN_LB m=1")
    require(H_M0 * f_ratio(F(1), al_min * F(1), F(1)) >= V_MIN_LB, "V_MIN_LB m=0")

    # ------------------------------------------------------------------
    # Stage 4: Generic downward path-message invariants Z_BOUNDS.
    # ------------------------------------------------------------------
    for k in al_vals:
        require(F(0) < Z_BOUNDS[k] <= F(1), f"Z_BOUNDS[{k}] range")

    def check_from_all_maj_parents(t: F, r_fac: F, target: F, label: str) -> None:
        for kx, alx in al_vals.items():
            zx = Z_BOUNDS[kx]
            cw = F(1) - (F(1) - alx) * zx
            require(f_ratio(F(1), t * zx, cw * r_fac) >= target, f"{label} from {kx}")

    check_from_all_maj_parents(w_lo["s"], Q / fd["s"], Z_BOUNDS["10s"], "Z_10s")
    check_from_all_maj_parents(w_lo["a"], Q / fd["a"], Z_BOUNDS["10a"], "Z_10a")
    check_from_all_maj_parents(w_lo["s"], U_BOUNDS["11s"], Z_BOUNDS["11s"], "Z_11s")
    check_from_all_maj_parents(w_lo["a"], U_BOUNDS["11a"], Z_BOUNDS["11a"], "Z_11a")
    check_from_all_maj_parents(w_lo["f"], Q / fd["f"], Z_BOUNDS["1"], "Z_1_f10")
    check_from_all_maj_parents(w_lo["f"], U_BOUNDS["1"], Z_BOUNDS["1"], "Z_1_f11")
    check_from_all_maj_parents(d1, F(1), Z_BOUNDS["1"], "Z_1_m1_maj")
    require(f_ratio(F(1), d1 * V_MIN_LB, F(1)) >= Z_BOUNDS["1"], "Z_1_m1_min")

    # ------------------------------------------------------------------
    # Stage 5: Terminal downward path-message invariants M_BOUNDS.
    # ------------------------------------------------------------------
    w_term = {"s": a_min(H_M2), "f": b_min(H_M2), "a": F(1)}
    for k in al_vals:
        require(F(0) < M_BOUNDS[k] <= F(1), f"M_BOUNDS[{k}] range")

    check_from_all_maj_parents(w_term["s"], Q / fd["s"], M_BOUNDS["10s"], "M_10s")
    check_from_all_maj_parents(w_term["a"], Q / fd["a"], M_BOUNDS["10a"], "M_10a")
    check_from_all_maj_parents(w_term["s"], U_BOUNDS["11s"], M_BOUNDS["11s"], "M_11s")
    check_from_all_maj_parents(w_term["a"], U_BOUNDS["11a"], M_BOUNDS["11a"], "M_11a")
    check_from_all_maj_parents(w_term["f"], Q / fd["f"], M_BOUNDS["1"], "M_1_f10")
    check_from_all_maj_parents(w_term["f"], U_BOUNDS["1"], M_BOUNDS["1"], "M_1_f11")
    check_from_all_maj_parents(a_min(H_M1), F(1), M_BOUNDS["1"], "M_1_m1_maj")
    require(f_ratio(F(1), a_min(H_M1) * V_MIN_LB, F(1)) >= M_BOUNDS["1"], "M_1_m1_min")

    # ------------------------------------------------------------------
    # Stage 6: Exact stochastic domination on all nontrivial upsets.
    # ------------------------------------------------------------------
    def maj_dist_strong(gw: F) -> list[F]:
        s_nat = F(1) - Q * Q
        dm_c = (F(1) - gw) * P * Q
        sk = s_nat - dm_c
        p10 = Q * Q * s_nat + dm_c * (s_nat + sk) / F(2)
        return [Q ** 4, p10, p10, sk * sk]

    def pub_law(m: int, k: int, s: int) -> list[F]:
        s_nat = F(1) - Q * Q
        if m == 2 and k == 0:
            return [Q * Q, P * Q, Q * P, P * P] if s == 1 else maj_dist_strong(GW_A)
        if m == 2 and k == 1:
            pmin = P if s == 2 else P * (F(1) + H_M2 * Q)
            mp_f = [Q * Q, P * Q, Q * P, P * P] if s == 1 else [Q ** 4, s_nat * Q * Q, Q * Q * s_nat, s_nat * s_nat]
            mp_s = [Q * Q, P * Q, Q * P, P * P] if s == 1 else maj_dist_strong(GW_S)
            return [(F(1) - pmin) * v for v in mp_f] + [pmin * v for v in mp_s]
        if m == 1:
            mp = [Q, P] if s == 1 else [Q * Q, s_nat]
            if k == 0:
                return mp
            pmin = P if s == 2 else P * (F(1) + H_M1 * Q)
            return [(F(1) - pmin) * v for v in mp] + [pmin * v for v in mp]
        pmin = P if s == 2 else P * (F(1) + H_M0 * Q)
        return [F(1) - pmin, pmin]

    upset_cache = {d: upsets(d) for d in (1, 2, 3)}
    min_margin = F(1) - Q * Q - Q
    require(min_margin > F(0), "root independent coupling 1 - q^2 > q")
    upset_checks = 1

    for m, k in product(range(3), range(2)):
        if m + k == 0:
            continue
        rows = [pub_law(m, k, s) for s in (1, 2, 3)]
        for row in rows:
            require(sum(row) == F(1) and all(x >= F(0) for x in row), f"pub_law sum m={m} k={k}")
        n = m + k
        endpoints = []
        for lbl, al in al_vals.items():
            endpoints.append((f"maj_{lbl}_lo", al, M_BOUNDS[lbl]))
            endpoints.append((f"maj_{lbl}_hi", al, F(1)))
        if m <= 1:
            endpoints.append(("min_lo", F(1), V_MIN_LB))
        for tag, al, z in endpoints:
            w = (Q * (F(1) - (F(1) - al) * z), Q * z, P)
            sw = sum(w)
            require(sw == F(1) + Q * al * z, f"weight normalizer {tag}")
            diff = [
                sum(wi * val for wi, val in zip(w, vals)) / sw
                - (Q ** mask.bit_count()) * (P ** (n - mask.bit_count()))
                for mask, vals in enumerate(zip(*rows))
            ]
            require(sum(diff) == F(0), f"diff sum zero {tag}")
            for u in upset_cache[n]:
                val = sum(d for mask, d in enumerate(diff) if (u >> mask) & 1)
                require(val > F(0), f"upset failed m={m} k={k} {tag} u={u}")
                if val < min_margin:
                    min_margin = val
                upset_checks += 1

    print(
        f"Verified p_c^site(Z^2) >= {Q_STR} ({Q}) in exact rational arithmetic: "
        f"{fact_checks} factorization identities, {upset_checks} upset checks, "
        f"min_margin ~ {float(min_margin):.6e}.",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [Q_STR, UPPER_STR]}))


if __name__ == "__main__":
    main()
