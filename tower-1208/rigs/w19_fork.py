"""Desk SHAPES (20261207) -- FORK shape residue: D = d3-rel2 windows.

orient V: center a with a<b, a<c (desk G's "fork (a<b,a<c)");  u,v = b,c.
orient L: u,v < center a.
OWN CODE; primitives from w15r2_quant2 re-validated (V0) vs brute force.

Closed sigma forms (mass table m(J)=e(J)e(P minus J) over the D-ideals):
  V: mu = e + A_a + E_ab + E_ac + 2c
     sigma(a) = e/mu                    (D/up a = empty)
     sigma(b) = (e + A_a + E_ac)/mu     (D/up b = {a,c}; ideals {},{a},{a,c})
     sigma(c) = (e + A_a + E_ab)/mu
  L: mu = e + A_b + A_c + 2E_bc + 2c
     sigma(a) = e/mu   (top center: D/up a = {})
     sigma(b) = (e + A_c)/mu    sigma(c) = (e + A_b)/mu

FACES
  V0  brute vs DP: e and every N[x][y], all posets n<=6 (primitive door)
  Y1  census |P|<=PMAX by orientation; sigma-quantized counts and patterns;
      GRID-TIGHT survivors; killers of quantized
  Y2  closed sigma forms vs DIRECT lambda_Q(z,x), ALL fork windows: mismatches
  Y3  quantized algebra faces (vacuous when the count is 0)
Usage: python w19_fork.py [PMAX]
"""
import sys, time
from fractions import Fraction

import w15r2_quant2 as W

GRID = W.GRID
ONE3 = Fraction(1, 3)
TWO3 = Fraction(2, 3)


def rel_within(rows, S):
    el = [i for i in range(len(rows)) if S >> i & 1]
    r = 0
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                r += 1
    return el, r


_ESUB = {}


def e_sub(rows, kill):
    key = (rows, tuple(sorted(kill)))
    v = _ESUB.get(key)
    if v is None:
        rows2 = W.strip(rows, set(kill)) if kill else rows
        idl2, isid2, e2, up2 = W.masks_tables(rows2)
        v = e2[(1 << len(rows2)) - 1]
        _ESUB[key] = v
    return v


def is_fork(rows, D):
    """d3-rel2 window: returns (center, u, v, 'V'|'L')."""
    el, r = rel_within(rows, D)
    if len(el) != 3 or r != 2:
        return None
    for a in el:
        others = [t for t in el if t != a]
        u, v = others
        cmp_uv = (rows[u] >> v & 1) or (rows[v] >> u & 1)
        if cmp_uv:
            continue
        if (rows[u] >> a & 1) and (rows[v] >> a & 1):
            return (a, u, v, "V")
        if (rows[a] >> u & 1) and (rows[a] >> v & 1):
            return (a, u, v, "L")
    return None


def swap_auto(rows, b, c):
    """b<->c swap is an automorphism of P (rows = down-masks)?"""
    n = len(rows)
    sw = {b: c, c: b}
    for i in range(n):
        j = sw.get(i, i)
        r2 = 0
        m = rows[i]
        while m:
            bit = m & -m
            k = bit.bit_length() - 1
            m ^= bit
            r2 |= 1 << sw.get(k, k)
        if rows[j] != r2:
            return False
    return True


def V0(NMAX=6):
    t0 = time.time()
    bad = tot = 0
    for n in range(1, NMAX + 1):
        for rows in W.read_bin(n):
            Eb, Nb = W.brute(rows)
            Ed, Nd = W.pair_counts_scatter(rows)
            tot += 1
            if Eb != Ed or Nb != Nd:
                bad += 1
    print("V0  brute(permutations) vs ideal DP, all posets n<=%d: %d posets, %d mismatches (%.1fs)"
          % (NMAX, tot, bad, time.time() - t0))
    return bad


def fork_census(PMAX=8):
    t0 = time.time()
    tot = 0
    totV = totL = 0
    qV = qL = 0
    quant = 0
    sigpat = {}
    surv = 0
    killers = {}
    bad2 = 0
    cond_a = 0
    cond_c0 = 0
    cond_auto = 0
    cond_lam = 0
    records = []
    for n in range(4, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3:
                    continue
                f = is_fork(rows, D)
                if f is None:
                    continue
                a, b, c, orient = f
                tot += 1
                if orient == "V":
                    totV += 1
                else:
                    totL += 1
                eP = e[full]
                A_a = e_sub(rows, {a})
                A_b = e_sub(rows, {b})
                A_c = e_sub(rows, {c})
                E_ab = e_sub(rows, {a, b})
                E_ac = e_sub(rows, {a, c})
                E_bc = e_sub(rows, {b, c})
                cc = e_sub(rows, [i for i in range(n) if D >> i & 1])
                if orient == "V":
                    mu = eP + A_a + E_ab + E_ac + 2 * cc
                    fa = Fraction(eP, mu)
                    fb = Fraction(eP + A_a + E_ac, mu)
                    fc = Fraction(eP + A_a + E_ab, mu)
                else:
                    mu = eP + A_b + A_c + 2 * E_bc + 2 * cc
                    fa = Fraction(eP + A_b + A_c + 2 * E_bc, mu)
                    fb = Fraction(eP + A_c, mu)
                    fc = Fraction(eP + A_b, mu)
                Q = W.insert_below(rows, C)
                EQ, NQ = W.pair_counts_scatter(Q)
                sa = Fraction(NQ[n][a], EQ)
                sb = Fraction(NQ[n][b], EQ)
                sc = Fraction(NQ[n][c], EQ)
                if (sa, sb, sc) != (fa, fb, fc):
                    bad2 += 1
                if not all(s in (ONE3, TWO3) for s in (sa, sb, sc)):
                    continue
                quant += 1
                if orient == "V":
                    qV += 1
                else:
                    qL += 1
                sigpat[(orient, str(sa), str(sb), str(sc))] = \
                    sigpat.get((orient, str(sa), str(sb), str(sc)), 0) + 1
                lam_bc = Fraction(NQ[b][c], EQ) if b < c else Fraction(NQ[c][b], EQ)
                cl = W.classify(Q)
                kt = []
                for (x, y), fv in sorted(cl["pairs"].items()):
                    if fv in GRID:
                        continue
                    z = n
                    if x == z or y == z:
                        t = "sigma"
                    elif (D >> x & 1) and (D >> y & 1):
                        t = "DD"
                    elif (C >> x & 1) and (C >> y & 1):
                        t = "CC"
                    else:
                        t = "DC"
                    kt.append(t)
                key = "+".join(sorted(set(kt))) if kt else "GRID"
                killers[key] = killers.get(key, 0) + 1
                third = any(v in (ONE3, TWO3) for v in cl["pairs"].values())
                if cl["grid"] and third:
                    surv += 1
                if orient == "V":
                    if A_a + E_ac == eP and A_a + E_ab == eP:
                        cond_a += 1
                    if A_a + E_ab + E_ac + 2 * cc == 2 * eP:
                        cond_c0 += 1
                    if swap_auto(rows, b, c):
                        cond_auto += 1
                    if lam_bc == Fraction(1, 2):
                        cond_lam += 1
                records.append(dict(n=n, P=rows, C=C, orient=orient, a=a, b=b,
                                    c3=c, e=eP, A_a=A_a, E_ab=E_ab, E_ac=E_ac,
                                    cc=cc, mu=mu, sa=str(sa), sb=str(sb),
                                    sc=str(sc), lam_bc=str(lam_bc),
                                    killers=key, grid=cl["grid"]))
        print("   n=%d done %.1fs (fork windows %d, quantized %d)" % (n, time.time() - t0, tot, quant))

    print()
    print("Y1  FORK census |P| <= %d : windows %d (V %d, L %d) ; sigma-quantized %d (V %d, L %d) ;"
          " GRID-TIGHT SURVIVORS %d" % (PMAX, tot, totV, totL, quant, qV, qL, surv))
    print("    quantized sigma patterns:", sigpat)
    print("    killers of quantized:", killers)
    print("Y2  closed sigma forms vs direct lambda_Q(z,x), ALL fork windows: %d windows, %d mismatches"
          % (tot, bad2))
    print("Y3  quantized V algebra: (A_a+E_ac=e & A_a+E_ab=e) %d/%d ; (A_a+E_ab+E_ac+2c=2e) %d/%d ;"
          " b<->c automorphism %d/%d ; lam(b,c)=1/2 %d/%d"
          % (cond_a, qV, cond_c0, qV, cond_auto, qV, cond_lam, qV))
    print("W4  records:")
    for r in records:
        print("   ", r)
    print("wall %.1fs" % (time.time() - t0))
    return dict(tot=tot, V=totV, L=totL, quant=quant, surv=surv, bad2=bad2)


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    V0(6)
    fork_census(PMAX)
