"""Desk GAMMA (20261207) -- depth probe |P| <= 8, |D| = 3 only, plus the k >= 4
and V3 faces.  Faces:
  J1  |D| = 3, D antichain, |P| <= NMAX : sigma quantized / all-2/3, twins, the
      arithmetic predicate [e = 2E+12c and A_a-2E_bc = A_b-2E_ac = A_c-2E_ab],
      D-pair values, lam_Q(a,b), GRID SURVIVORS
  J2  |D| = 3, D = V3 (a<b, c incomparable to both): sigma tuples of the
      quantized ones, killers, survivors
  J3  |D| = k >= 4 with a D-antichain pair: quantized / all-2/3 / survivors, and
      for the all-2/3 ones the D-pair value histogram
Usage: python w17c_deep.py [NMAX]
"""
import sys, time
from fractions import Fraction
import w15r2_quant2 as W
import w17_gamma as G
import w17b_faces as H

ONE3 = Fraction(1, 3)
TWO3 = Fraction(2, 3)


def run(NMAX=8):
    t0 = time.time()
    j1 = dict(n=0, q=0, a23=0, tw=0, pred=0, pred_not_tw=0, symAE=0,
              dpair={}, lam={}, surv=0, bad_pred=[])
    j2 = dict(n=0, q=0, sig={}, kill={}, surv=0)
    j3 = dict(n={}, q={}, a23={}, dpair={}, surv={})
    for n in range(4, NMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                k = bin(D).count("1")
                if k < 3:
                    continue
                el, r = G.rel_within(rows, D)
                if r >= (k * (k - 1)) // 2:      # D has no incomparable pair
                    continue
                sig, mu = W.sigma_vector(rows, C, idl, e)
                sv = tuple(sig[i] for i in sorted(sig))
                qz = all(s in (ONE3, TWO3) for s in sv)
                a23 = qz and all(s == TWO3 for s in sv)
                if k == 3 and r == 0:
                    # ---- J1
                    j1["n"] += 1
                    x, A, E, cc, eP, mm = G.masses3(rows, C, idl, e)
                    a, b, c3 = x
                    U = [H.uppermask(rows, C, t) for t in x]
                    tw = (U[0] == U[1] == U[2])
                    kappa = (A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0])
                    pred = (eP == 2 * sum(E) + 12 * cc) and kappa[0] == kappa[1] == kappa[2]
                    if pred and not tw:
                        j1["pred_not_tw"] += 1
                        if len(j1["bad_pred"]) < 5:
                            j1["bad_pred"].append((n, rows, C, A, E, cc, kappa, sv))
                    if qz:
                        j1["q"] += 1
                        if a23:
                            j1["a23"] += 1
                            j1["tw"] += tw
                            j1["pred"] += pred
                            if A[0] == A[1] == A[2] and E[0] == E[1] == E[2]:
                                j1["symAE"] += 1
                            Q = W.insert_below(rows, C)
                            cl = W.classify(Q)
                            kt = G.killer_types(n + 1, C, D, cl["pairs"])
                            key = "+".join(sorted(set(t for t, _, _, _ in kt))) if kt else "GRID"
                            if cl["grid"]:
                                j1["surv"] += 1
                            dpv = tuple(cl["pairs"].get((u, v))
                                        for u, v in [(x1, y1) for x1 in x for y1 in x
                                                     if x1 < y1])
                            j1["dpair"][dpv] = j1["dpair"].get(dpv, 0) + 1
                elif k == 3 and r == 1:
                    # ---- J2  (V3: one relation inside D)
                    j2["n"] += 1
                    if qz:
                        j2["q"] += 1
                        j2["sig"][sv] = j2["sig"].get(sv, 0) + 1
                        Q = W.insert_below(rows, C)
                        cl = W.classify(Q)
                        kt = G.killer_types(n + 1, C, D, cl["pairs"])
                        key = "+".join(sorted(set(t for t, _, _, _ in kt))) if kt else "GRID"
                        j2["kill"][key] = j2["kill"].get(key, 0) + 1
                        if cl["grid"]:
                            j2["surv"] += 1
                else:
                    # ---- J3
                    j3["n"][k] = j3["n"].get(k, 0) + 1
                    if qz:
                        j3["q"][k] = j3["q"].get(k, 0) + 1
                        if a23:
                            j3["a23"][k] = j3["a23"].get(k, 0) + 1
                            Q = W.insert_below(rows, C)
                            cl = W.classify(Q)
                            if cl["grid"]:
                                j3["surv"][k] = j3["surv"].get(k, 0) + 1
                            dpv = tuple(cl["pairs"].get((u, v))
                                        for u, v in [(x1, y1) for x1 in range(n) for y1 in range(n)
                                                     if x1 < y1 and (D >> x1 & 1) and (D >> y1 & 1)])
                            dd = j3["dpair"].setdefault(k, {})
                            dd[dpv] = dd.get(dpv, 0) + 1
        print("   ... n=%d  %.1fs" % (n, time.time() - t0))

    print("\nJ1  |D| = 3, D antichain, |P| <= %d : %d windows" % (NMAX, j1["n"]))
    print("    sigma quantized %d ; sigma all 2/3 %d" % (j1["q"], j1["a23"]))
    print("    all-2/3 windows that are literal twins %d ; symmetric A and E %d"
          % (j1["tw"], j1["symAE"]))
    print("    arithmetic predicate holds %d ; of those NOT twins %d"
          % (j1["pred"], j1["pred_not_tw"]))
    print("    GRID SURVIVORS %d" % j1["surv"])
    print("    D-pair value hist (all-2/3):", [(tuple(str(f) for f in k), v)
                                               for k, v in sorted(j1["dpair"].items(),
                                                                  key=lambda u: -u[1])[:5]])
    for z in j1["bad_pred"]:
        print("    PREDICATE-NON-TWIN", z)
    print("\nJ2  |D| = 3, D = V3, |P| <= %d : %d windows ; sigma quantized %d ; survivors %d"
          % (NMAX, j2["n"], j2["q"], j2["surv"]))
    print("    killers of the quantized ones:", j2["kill"])
    print("    sigma tuples (all):")
    for k in sorted(j2["sig"], key=lambda k: -j2["sig"][k]):
        print("       %-40s %d" % (tuple(str(f) for f in k), j2["sig"][k]))
    print("\nJ3  |D| >= 4 with a D-antichain pair:")
    for k in sorted(j3["n"]):
        print("    |D|=%d windows %-7d quantized %-5d all-2/3 %-4d survivors %d"
              % (k, j3["n"][k], j3["q"].get(k, 0), j3["a23"].get(k, 0), j3["surv"].get(k, 0)))
        dd = j3["dpair"].get(k)
        if dd:
            print("       D-pair hist (top):", [(tuple(str(f) for f in a), b)
                                                for a, b in sorted(dd.items(), key=lambda u: -u[1])[:4]])
    print("wall %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)