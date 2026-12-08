"""Desk SHAPES (20261207) -- V3 shape residue D = {beta<gamma, alpha} (d3-rel1).

OWN CODE.  Primitives from w15r2_quant2 re-validated (V0) against brute-force
permutation enumeration first.  Star masses written from the ideal table of the
V poset (6 ideals: 0, {b}, {a}, {a,b}, {b,g}, D with masses e, A_b, A_a,
2E_ab, E_bg, 3c) and re-checked against DIRECT pair counts of Q on every V3
window (X1).

FACES
  V0  brute vs DP, all posets n<=6 (door)
  X1  closed sigma forms on ALL V3 windows |P|<=PMAX, vs direct lambda_Q(z,x):
        sigma(b) = (e + A_a)/mu            (D\\up b = {alpha})
        sigma(g) = (e + A_a + A_b + 2E_ab)/mu
        sigma(a) = (e + A_b + E_bg)/mu
      + sigma(g) strictly maximal (face)
  X2  quantized census: count, patterns (gamma=2/3 count), survivors, killers,
      beta-on-floor count (Thm G4 overlap: expect 0)
  X3  beta=1/3 class structure (all-n theorem faces):
        Min(P) = {alpha,beta};  E_ab = A_a;  e = A_a + A_b;
        E_bg = 2A_a + A_b - 3c;  A_b = A_a + 2c (sigma(alpha)=2/3 forced);
        lam(a,b) = (3A_a + c)/(3(2A_a + A_b))  (closed form vs direct);
        lam(a,b) < 1/3  count
  X4  alpha=1/3 class structure:
        e = A_b + 2E_ab - A_a;  3A_a = 2A_b - E_bg - 6c;  mu = 3(e+A_a)/2;
        lam(a,g) mass formula: mu*lam(a,g) = N_P[a][g] + A_a + N_{P\\b}[a][g]
            + 2E_ab + 2c   (vs direct: mismatches)
        lam(a,g) NOT on grid: count; value histogram
  X5  per-quantized-window records (n,P,C,a,b,g,masses,lam(a,b),lam(a,g),killers)
Usage: python w19_v3.py [PMAX]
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


_NCACHE = {}


def N_pair(rows, i, j):
    """#LE(P) with i before j (i,j incomparable), via DP."""
    key = (rows, i, j)
    v = _NCACHE.get(key)
    if v is None:
        E, N = W.pair_counts_scatter(rows)
        v = (N[i][j] if i < j else E - N[j][i], E)
        _NCACHE[key] = v
    return v


def v3_labels(rows, D):
    """return (beta, gamma, alpha): beta<gamma the relation, alpha isolated."""
    el, r = rel_within(rows, D)
    if len(el) != 3 or r != 1:
        return None
    for a in el:
        for b in el:
            if a != b and (rows[b] >> a & 1):        # a < b
                others = [t for t in el if t not in (a, b)]
                if len(others) == 1:
                    return (a, b, others[0])
    return None


def run(PMAX=8):
    t0 = time.time()
    tot = 0
    x1_bad = [0, 0, 0]
    maxbad = 0
    maxbad_a = 0
    quant = 0
    qpats = {}
    surv = 0
    killers = {}
    floorq = 0
    c3 = dict(n=0, minp=0, eab=0, dec=0, ebg=0, a2c=0, lambad=0, lt13=0,
              family=0, formula_bad=0)
    a1 = dict(n=0, eqe=0, eq3=0, lam_bad=0, offgrid=0)
    g1 = 0
    lam_ab_hist = {}
    lam_ag_hist = {}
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
                lab = v3_labels(rows, D)
                if lab is None:
                    continue
                bt, gm, al = lab
                tot += 1
                eP = e[full]
                A_a = e_sub(rows, {al})
                A_b = e_sub(rows, {bt})
                E_ab = e_sub(rows, {al, bt})
                E_bg = e_sub(rows, {bt, gm})
                cc = e_sub(rows, [i for i in range(n) if D >> i & 1])
                mu = eP + A_a + A_b + 2 * E_ab + E_bg + 3 * cc
                Q = W.insert_below(rows, C)
                EQ, NQ = W.pair_counts_scatter(Q)
                sa = Fraction(NQ[n][al], EQ)
                sb = Fraction(NQ[n][bt], EQ)
                sg = Fraction(NQ[n][gm], EQ)
                if Fraction(eP + A_a, mu) != sb:
                    x1_bad[0] += 1
                if Fraction(eP + A_a + A_b + 2 * E_ab, mu) != sg:
                    x1_bad[1] += 1
                if Fraction(eP + A_b + E_bg, mu) != sa:
                    x1_bad[2] += 1
                if not (sg > sb):
                    maxbad += 1
                if not (sg > sa):
                    maxbad_a += 1
                qz = all(s in (ONE3, TWO3) for s in (sa, sb, sg))
                if not qz:
                    continue
                quant += 1
                pat = (sa == ONE3, sb == ONE3, sg == ONE3)
                qpats[tuple(str(x) for x in pat)] = qpats.get(tuple(str(x) for x in pat), 0) + 1
                # beta on floor: beta < every c in C
                onfloor = all((rows[i] >> bt & 1) for i in range(n) if C >> i & 1)
                if onfloor:
                    floorq += 1
                cl = W.classify(Q)
                kt = []
                for (x, y), fv in sorted(cl["pairs"].items()):
                    if fv in GRID:
                        continue
                    t = "sigma" if (x == n or y == n) else (
                        "DD" if ((D >> x & 1) and (D >> y & 1)) else (
                            "CC" if (C >> x & 1) and (C >> y & 1) else "DC"))
                    kt.append(t)
                key = "+".join(sorted(set(kt))) if kt else "GRID"
                killers[key] = killers.get(key, 0) + 1
                third = any(v in (ONE3, TWO3) for v in cl["pairs"].values())
                if cl["grid"] and third:
                    surv += 1
                # direct D-pair values
                lab_ab = Fraction(N_pair(rows, al, bt)[0], eP)  # lam_P; Q value:
                Nq_ab = NQ[al][bt] if al < bt else EQ - NQ[bt][al]
                lam_ab = Fraction(Nq_ab, EQ)
                Nq_ag = NQ[al][gm] if al < gm else EQ - NQ[gm][al]
                lam_ag = Fraction(Nq_ag, EQ)
                lam_ab_hist[str(lam_ab)] = lam_ab_hist.get(str(lam_ab), 0) + 1
                lam_ag_hist[str(lam_ag)] = lam_ag_hist.get(str(lam_ag), 0) + 1
                mins = [i for i in range(n) if rows[i] == 0]
                if sb == ONE3:
                    c3["n"] += 1
                    if set(mins) == {al, bt}:
                        c3["minp"] += 1
                    if E_ab == A_a:
                        c3["eab"] += 1
                    if eP == A_a + A_b:
                        c3["dec"] += 1
                    if E_bg == 3 * A_a:
                        c3["ebg"] += 1
                    if A_b == A_a + 3 * cc:
                        c3["a2c"] += 1
                    pred = Fraction(3 * A_a + cc, 9 * (A_a + cc))
                    if pred != lam_ab:
                        c3["formula_bad"] += 1
                    if lam_ab < ONE3:
                        c3["lt13"] += 1
                    if (eP, A_a, A_b, E_ab, E_bg, cc) == (5 * cc, cc, 4 * cc,
                                                           cc, 3 * cc, cc):
                        c3["family"] += 1
                elif sa == ONE3:
                    a1["n"] += 1
                    if eP == A_b + 2 * E_ab - A_a:
                        a1["eqe"] += 1
                    if 3 * A_a == 2 * A_b - E_bg - 6 * cc:
                        a1["eq3"] += 1
                    Nab = N_pair(rows, al, bt)[0]
                    Nqab = N_pair(W.strip(rows, {bt}),  # indices shift! recompute
                                  al, gm)
                    # lam(a,g) mass formula face using Q-side counts
                    npag = N_pair(rows, al, gm)[0]
                    # N_{P\b}[a][g]: reindex
                    keep = [i for i in range(n) if i != bt]
                    idx = {v: k for k, v in enumerate(keep)}
                    rows_b = W.strip(rows, {bt})
                    Eb_, Nb_ = W.pair_counts_scatter(rows_b)
                    na_b = Nb_[idx[al]][idx[gm]] if al < gm else Eb_ - Nb_[idx[gm]][idx[al]]
                    mu_pred = npag + A_a + na_b + 2 * E_ab + 2 * cc
                    if mu_pred != EQ * lam_ag:
                        a1["lam_bad"] += 1
                    if lam_ag not in GRID:
                        a1["offgrid"] += 1
                records.append(dict(n=n, P=rows, C=C, al=al, bt=bt, gm=gm,
                                    e=eP, A_a=A_a, A_b=A_b, E_ab=E_ab, E_bg=E_bg,
                                    c=cc, mu=mu, sa=str(sa), sb=str(sb), sg=str(sg),
                                    lam_ab=str(lam_ab), lam_ag=str(lam_ag),
                                    onfloor=onfloor, killers=key, grid=cl["grid"]))
        print("   n=%d done %.1fs (V3 windows %d, quantized %d)" % (n, time.time() - t0, tot, quant))

    print()
    print("X1  closed sigma forms vs direct, all V3 windows |P|<= %d: %d windows; mismatches "
          "sigma(b) %d, sigma(g) %d, sigma(a) %d; sigma(g) not > sigma(b): %d; not > sigma(a): %d"
          % (PMAX, tot, x1_bad[0], x1_bad[1], x1_bad[2], maxbad, maxbad_a))
    print("X2  quantized %d ; patterns (1/3-holder: alpha?,beta?,gamma?): %s ; beta-on-floor %d ;"
          " GRID-TIGHT SURVIVORS %d" % (quant, qpats, floorq, surv))
    print("    killers:", killers)
    print("X3  beta=1/3 class n=%d : Min(P)={a,b} %d ; E_ab=A_a %d ; e=A_a+A_b %d ;"
          " E_bg=3A_a %d ; A_b=A_a+3c %d ; lam(a,b) formula mismatches %d ; lam(a,b)<1/3 %d"
          % (c3["n"], c3["minp"], c3["eab"], c3["dec"], c3["ebg"], c3["a2c"],
             c3["formula_bad"], c3["lt13"]))
    print("X4  alpha=1/3 class n=%d : e=A_b+2E_ab-A_a %d ; 3A_a=2A_b-E_bg-6c %d ;"
          " lam(a,g) mass-formula mismatches %d ; lam(a,g) OFF-GRID %d/%d"
          % (a1["n"], a1["eqe"], a1["eq3"], a1["lam_bad"], a1["offgrid"], a1["n"]))
    print("    lam(a,b) hist:", dict(sorted(lam_ab_hist.items(), key=lambda u: -u[1])))
    print("    lam(a,g) hist:", dict(sorted(lam_ag_hist.items(), key=lambda u: -u[1])))
    print("X5  records:")
    for r in records:
        print("   ", r)
    print("wall %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    V0bad = 0
    for n in range(1, 7):
        for rows in W.read_bin(n):
            Eb, Nb = W.brute(rows)
            Ed, Nd = W.pair_counts_scatter(rows)
            if Eb != Ed or Nb != Nd:
                V0bad += 1
    print("V0  brute vs DP all posets n<=6: mismatches", V0bad)
    run(PMAX)
