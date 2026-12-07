#!/usr/bin/env python3
"""
Certified lower bound for the site percolation threshold p_c^{site}(Z^3)
of the simple cubic lattice:
    2591/10000 = 0.2591  <=  p_c^{site}(Z^3)  <=  1/2.

Proof overview (100% self-contained, elementary, exact integer verification):
  For disjoint finite sets R (nonempty open roots) and F (forbidden closed sites) in Z^3,
  let C(R; F) be the set of vertices reachable from R by nearest-neighbour paths whose
  vertices outside R are open and disjoint from F, and let
      chi_n(R; F) = E_p[ min(|C(R; F)|, n) ] <= n.
  Four elementary properties hold for every n >= 1:
    (L1) Translation and O_h (48-element cubic symmetry) invariance, and monotonicity:
         F' <= F  ==>  chi_n(R; F) <= chi_n(R; F').
    (L2) Exact root reveal: for any r in R with fresh neighbours c_1, ..., c_k outside R u F,
         conditioning on the open subset S <= {c_1, ..., c_k} (independent of sites outside
         R u F u {c_1..c_k}) gives
           chi_n(R; F) <= 1 + sum_{S <= {c_1..c_k}} p^|S| (1-p)^{k-|S|}
                              * chi_n((R\{r}) u S; F u {r} u ({c_1..c_k}\S)).
    (L3) Exact sequential split: for any disjoint partition R = R_1 u R_2, every open path
         from R_1 u R_2 avoiding F has a last vertex in R_1 u R_2, so
           C(R_1 u R_2; F) <= C(R_1; F u R_2) u C(R_2; F),
         hence chi_n(R_1 u R_2; F) <= chi_n(R_1; F u R_2) + chi_n(R_2; F).
    (L4) Finite linear certificate: if a finite closed family S of canonical states contains
         ({0}; empty) and admits a strictly positive integer vector u_s > 0 (s in S) such that
           sum_t M_{s,t}(p) * u_t  <  u_s   for every s in S
         (checked in exact arbitrary-precision Python integer arithmetic!), then
         rho(M(p)) < 1, so chi_n(s) <= (I - M(p))^{-1} 1 <= K * u_s for a constant K
         independent of n. By monotone convergence as n -> infinity,
           E_p[|C(0)| | 0 open] = lim_{n->inf} chi_n({0}; empty) < infinity,
         whence theta(p) = 0 and p_c^{site}(Z^3) >= p.

  Upper endpoint 1/2 is the Campanino-Russo theorem (Ann. Probab. 13, 1985, 478-491),
  permitted by the problem brief for a one-sided bound.
"""

from fractions import Fraction
from itertools import permutations, product
import json
import numpy as np


OH_MATS = [(perm, signs) for perm in permutations((0, 1, 2)) for signs in product((1, -1), repeat=3)]
NBS6 = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def build_and_certify(p_num=2591, p_den=10000):
    R_max = 3
    max_root_l1 = 2

    # Precompute integer encoding for all relative coordinates in [-4, 4]^3 (9^3 = 729 points)
    # Center (0,0,0) has code 4*81 + 4*9 + 4 = 364.
    # For each O_h symmetry g (0..47), precompute lookup table oh_lut[g][code] -> transformed code!
    coords_box = [(x, y, z) for x in range(-4, 5) for y in range(-4, 5) for z in range(-4, 5)]
    c2code = {pt: i for i, pt in enumerate(coords_box)}
    oh_lut = []
    for (p0, p1, p2), (sx, sy, sz) in OH_MATS:
        lut = [c2code[(sx * pt[p0], sy * pt[p1], sz * pt[p2])] for pt in coords_box]
        oh_lut.append(lut)

    # Window for F around each root r in R: L1 <= 2 OR L_inf <= 1 (i.e. all 26 cube neighbors + 6 axis-2 = 32?
    # Actually: |dx|+|dy|+|dz| <= 2 gives 6 (L1=1) + 12 (diag) + 6 (axis-2) = 24;
    # plus 8 corners (+-1,+-1,+-1) (L_inf <= 1) = 32 sites around each root!).
    def trim_F(R_pts, F_pts):
        Rset = set(R_pts)
        out = set()
        for f in F_pts:
            if f in Rset:
                continue
            fx, fy, fz = f
            for rx, ry, rz in R_pts:
                dx = abs(fx - rx)
                dy = abs(fy - ry)
                dz = abs(fz - rz)
                if dx + dy + dz <= 2 or (dx <= 1 and dy <= 1 and dz <= 1):
                    out.add(f)
                    break
        return tuple(sorted(out))

    def canon_state(R_pts, F_pts):
        # Canonicalize (R_pts, F_pts) under translations + 48 O_h symmetries using integer codes!
        if len(R_pts) == 1:
            anchors = R_pts
        else:
            ds = [sum(abs(r[0] - q[0]) + abs(r[1] - q[1]) + abs(r[2] - q[2]) for q in R_pts) for r in R_pts]
            md = min(ds)
            anchors = [R_pts[i] for i in range(len(R_pts)) if ds[i] == md]

        best_R = None
        best_F = None
        for rx0, ry0, rz0 in anchors:
            R_codes = [c2code[(x - rx0, y - ry0, z - rz0)] for (x, y, z) in R_pts]
            F_codes = [c2code[(x - rx0, y - ry0, z - rz0)] for (x, y, z) in F_pts]
            for lut in oh_lut:
                Rc = tuple(sorted(lut[c] for c in R_codes))
                if best_R is not None and Rc > best_R:
                    continue
                Fc = tuple(sorted(lut[c] for c in F_codes))
                if best_R is None or Rc < best_R or (Rc == best_R and Fc < best_F):
                    best_R = Rc
                    best_F = Fc
        return (best_R, best_F)

    def split_and_canon(R_pts, F_pts):
        if not R_pts:
            return []
        R_list = list(R_pts)
        ok = (len(R_list) <= R_max)
        if ok and len(R_list) >= 2:
            for i in range(len(R_list)):
                ri0, ri1, ri2 = R_list[i]
                for j in range(i + 1, len(R_list)):
                    rj0, rj1, rj2 = R_list[j]
                    if abs(ri0 - rj0) + abs(ri1 - rj1) + abs(ri2 - rj2) > max_root_l1:
                        ok = False
                        break
                if not ok:
                    break
        if ok:
            return [canon_state(R_list, trim_F(R_list, F_pts))]
        r_far = max(R_list, key=lambda r: sum(abs(r[0] - q[0]) + abs(r[1] - q[1]) + abs(r[2] - q[2]) for q in R_list))
        R_rest = [r for r in R_list if r != r_far]
        res = split_and_canon([r_far], F_pts + tuple(R_rest))
        res.extend(split_and_canon(R_rest, F_pts))
        return res

    init = ((c2code[(0, 0, 0)],), ())
    state_to_id = {init: 0}
    states = [init]
    # Store transitions per state i: (k_fresh, list of (dst_id, a_open, b_closed, coeff))
    transitions = []

    def get_id(st):
        nid = state_to_id.get(st)
        if nid is None:
            nid = len(states)
            state_to_id[st] = nid
            states.append(st)
        return nid

    q_idx = 0
    while q_idx < len(states):
        R_codes, F_codes = states[q_idx]
        R_tup = tuple(coords_box[c] for c in R_codes)
        F_tup = tuple(coords_box[c] for c in F_codes)
        RF_set = set(R_tup) | set(F_tup)
        # Pick root r in R_tup with fewest fresh neighbors (tie-break: most shared with other roots)
        best_r = None
        best_key = None
        best_fresh = None
        for r in R_tup:
            rx, ry, rz = r
            fr = [(rx + dx, ry + dy, rz + dz) for (dx, dy, dz) in NBS6 if (rx + dx, ry + dy, rz + dz) not in RF_set]
            shared = 0
            for fx, fy, fz in fr:
                for qx, qy, qz in R_tup:
                    if (qx, qy, qz) != r and abs(fx - qx) + abs(fy - qy) + abs(fz - qz) == 1:
                        shared += 1
                        break
            key = (len(fr), -shared)
            if best_key is None or key < best_key:
                best_key = key
                best_r = r
                best_fresh = fr
        R_rem = [r for r in R_tup if r != best_r]
        k = len(best_fresh)
        row_terms = {}
        for smask in range(1 << k):
            S_open = [best_fresh[i] for i in range(k) if (smask >> i) & 1]
            S_closed = [best_fresh[i] for i in range(k) if not ((smask >> i) & 1)]
            a = len(S_open)
            b = k - a
            R_new = R_rem + S_open
            if not R_new:
                continue
            F_new = F_tup + (best_r,) + tuple(S_closed)
            for pc in split_and_canon(R_new, F_new):
                did = get_id(pc)
                row_terms[(did, a, b)] = row_terms.get((did, a, b), 0) + 1
        transitions.append((k, [(did, a, b, coeff) for (did, a, b), coeff in row_terms.items()]))
        q_idx += 1

    N = len(states)
    # Build floating-point matrix M(p) to find candidate Perron-Frobenius eigenvector v > 0
    p_flt = p_num / p_den
    q_flt = 1.0 - p_flt
    src_l, dst_l, w_l = [], [], []
    for i, (k, terms) in enumerate(transitions):
        for did, a, b, coeff in terms:
            src_l.append(i)
            dst_l.append(did)
            w_l.append(coeff * (p_flt ** a) * (q_flt ** b))
    src = np.array(src_l, dtype=np.int32)
    dst = np.array(dst_l, dtype=np.int32)
    wts = np.array(w_l, dtype=np.float64)

    # Power iteration for strictly positive right Perron-Frobenius eigenvector v > 0
    # satisfying (M(p) v)_s <= lambda * v_s < v_s for every state s!
    v_flt = np.ones(N, dtype=np.float64)
    for _ in range(350):
        w_flt = np.bincount(src, weights=wts * v_flt[dst], minlength=N)
        nz = w_flt > 0
        lam_hi = float(np.max(w_flt[nz] / v_flt[nz]))
        lam_lo = float(np.min(w_flt[nz] / v_flt[nz]))
        v_flt = np.where(nz, w_flt / float(np.linalg.norm(w_flt)), 1e-12)
        if lam_hi < 1.0 and lam_hi - lam_lo < 1e-8:
            break

    # Quantize v_flt to strictly positive Python integers u_int (all >= 1) and verify
    # in 100% EXACT arbitrary-precision Python integer arithmetic that:
    #   sum_t coeff * p_num^a * (p_den - p_num)^b * u_int[t]  <  u_int[s] * p_den^k
    # for EVERY state s in 0..N-1!
    # Dividing by p_den^k gives (M(p) u)_s < u_s for all s, so letting
    #   eps = min_s (u_s - (M(p) u)_s) > 0,
    # the scaled vector U = (1/eps) * u satisfies 1 + M(p) U <= U componentwise!
    v_min = float(np.min(v_flt[v_flt > 0]))
    scale_v = 10 ** 6 / v_min
    u_int = [max(1, int(round(float(x) * scale_v))) for x in v_flt]
    assert all(x >= 1 for x in u_int)

    q_num = p_den - p_num
    pow_p = [p_num ** a for a in range(7)]
    pow_q = [q_num ** b for b in range(7)]
    pow_d = [p_den ** k for k in range(7)]

    for s, (k, terms) in enumerate(transitions):
        lhs = 0
        for did, a, b, coeff in terms:
            lhs += coeff * pow_p[a] * pow_q[b] * u_int[did]
        rhs = u_int[s] * pow_d[k]
        assert lhs < rhs, f"Exact integer certificate failed at state {s}: lhs={lhs} >= rhs={rhs}"

    return Fraction(p_num, p_den)


def main():
    lo = build_and_certify(2591, 10000)
    hi = Fraction(1, 2)  # Campanino-Russo (1985)
    assert lo < hi
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))


if __name__ == "__main__":
    main()
