"""Desk GAMMA (20261207) -- residue R2 branch (gamma): windows D with |D| >= 3
containing an antichain pair.  OWN CODE; primitives imported from w15r2_quant2
only AFTER G0 re-validates them against brute-force permutation enumeration.

THEOREM UNDER TEST (memo TO WER-GAMMA-20261207):
  (gamma)  no z-tight (grid) Q has a window D with |D| >= 3 containing an
           incomparable pair.
  Structure to be tested at |D| = 3, D = {a,b,c} an antichain (all minimal in P,
  C = P\\{a,b,c} != 0, 8 ideals of D, masses  m(J) = |J|! e(P\\J)):
    e = e(P), A_x = e(P\\x), E_xy = e(P\\{x,y}), c = e(C),
    mu = e + A_a+A_b+A_c + 2(E_ab+E_ac+E_bc) + 6c,
    sigma(a) = (e + A_b + A_c + 2E_bc)/mu  (star formula, ideals inside {b,c})
    A0-3:  sigma(x) > 1/3  for every x in D          (claims PROVED)
    T   :  x,y,z pairwise incomparable in a grid Q  =>  lam(x,y)=lam(y,z)=lam(z,x)
    grid => all three sigma = 2/3  and  all three D-pairs at 2/3.

FACES (every number printed here, GP841):
  G0  brute force (all permutations) vs ideal DP: e and every N, all posets n<=6
  G1  census |P|<=PMAX, every poset, every up-set C != 0:
      windows |D|>=3 with a D-antichain pair -> shape tally, |D| tally,
      sigma-quantized tally, all-sigma-2/3 tally, GRID-TIGHT SURVIVORS,
      killer-pair type histogram (sigma / DD / CC / DC)
  G2  |D| = 3 detail: per shape (antichain3 / V3 / chain3): counts, sigma
      histogram, D-pair value histogram, killer types, survivors
  G3  mixture identity for a 3-antichain D (Lemma M3) vs direct pair counts of Q
  G4  A0-3 face: min sigma over D on 3-antichain windows; and the same for
      antichain windows of size k = 4..7 (does A0 survive larger antichains?)
  G5  Lemma T face: on every poset n<=TMAX, every antichain triple, whenever
      the three pair values are all on the grid they are EQUAL (0 exceptions)
Usage: python w17_gamma.py [PMAX]        (default 7)
"""
import sys, os, time, json
from fractions import Fraction

import w15r2_quant2 as W

GRID = W.GRID
ONE3 = Fraction(1, 3)
TWO3 = Fraction(2, 3)

# ------------------------------------------------------------------ helpers
def rel_within(rows, S):
    """number of comparable pairs inside mask S"""
    el = [i for i in range(len(rows)) if S >> i & 1]
    r = 0
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                r += 1
    return el, r


def shape3(rows, D):
    el, r = rel_within(rows, D)
    if len(el) == 3:
        return {0: "antichain3", 1: "V3", 2: "chain3"}.get(r, "d3-rel%d" % r)
    return W.window_shape(rows, D)


def antichain_pair_in(rows, S):
    """True iff S contains two elements incomparable in P"""
    el, r = rel_within(rows, S)
    return r < len(el) * (len(el) - 1) // 2


_ESUB = {}


def e_sub(rows, kill):
    """e(P \\ kill) for an arbitrary deletion set (cache)"""
    key = (rows, tuple(sorted(kill)))
    v = _ESUB.get(key)
    if v is None:
        rows2 = W.strip(rows, set(kill)) if kill else rows
        idl2, isid2, e2, up2 = W.masks_tables(rows2)
        v = e2[(1 << len(rows2)) - 1]
        _ESUB[key] = v
    return v


def masses3(rows, C, idl, e):
    """(A_a,A_b,A_c,E_ab,E_ac,E_bc,c,e,mu) for D = P\\C of size 3 (labels in D order)"""
    n = len(rows)
    full = (1 << n) - 1
    D = full ^ C
    x = [i for i in range(n) if D >> i & 1]
    a, b, c3 = x
    eP = e[full]
    A = [e_sub(rows, {a}), e_sub(rows, {b}), e_sub(rows, {c3})]
    E = [e_sub(rows, {a, b}), e_sub(rows, {a, c3}), e_sub(rows, {b, c3})]
    cc = e_sub(rows, [i for i in range(n) if D >> i & 1])   # C is a filter: e(C) = e(P\D)
    mu = eP + sum(A) + 2 * sum(E) + 6 * cc
    return x, A, E, cc, eP, mu


def pairvals(Qrows):
    """all incomparable-pair values of a poset: dict (x,y)->Fraction, plus nd, E"""
    cl = W.classify(Qrows)
    return cl


def killer_types(qn, C, D, pairs):
    """types of the off-grid incomparable pairs of Q: 'sigma' (z-D), 'DD','CC','DC'"""
    z = qn - 1
    out = []
    for (x, y), f in pairs.items():
        if f in GRID:
            continue
        if y == z or x == z:
            t = "sigma"
        elif (D >> x & 1) and (D >> y & 1):
            t = "DD"
        elif (C >> x & 1) and (C >> y & 1):
            t = "CC"
        else:
            t = "DC"
        out.append((t, x, y, f))
    out.sort(key=lambda u: (u[0], u[1], u[2]))
    return out


# ------------------------------------------------------------------ G0
def G0(NMAX=6):
    t0 = time.time()
    bad = tot = 0
    for n in range(1, NMAX + 1):
        for rows in W.read_bin(n):
            Eb, Nb = W.brute(rows)
            Ed, Nd = W.pair_counts_scatter(rows)
            tot += 1
            if Eb != Ed or Nb != Nd:
                bad += 1
    print("G0  brute(permutations) vs ideal DP, all posets n<=%d: %d posets, %d mismatches  (%.1fs)"
          % (NMAX, tot, bad, time.time() - t0))
    return bad


# ------------------------------------------------------------------ census
def census(PMAX=7, verbose=True):
    t0 = time.time()
    tot_win = 0
    tot3 = 0                       # windows |D| >= 3
    tot3a = 0                      # ... containing a D-antichain pair
    shapes = {}
    bysize = {}
    quant = 0                      # every sigma(x) in {1/3,2/3}
    all23 = 0                      # every sigma(x) = 2/3
    surv = 0
    killer = {}
    detail3 = {}                   # shape -> counter dict
    all23_examples = []
    sigma_hist3 = {}
    dpair_hist3 = {}
    # A0 face
    a0bad = 0
    a0byk = {}
    for n in range(1, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            F = W.efilt(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                k = bin(D).count("1")
                if k < 3:
                    continue
                tot_win += 1
                if not antichain_pair_in(rows, D):
                    continue
                tot3a += 1
                sh = W.window_shape(rows, D)
                shapes[sh] = shapes.get(sh, 0) + 1
                bysize[k] = bysize.get(k, 0) + 1
                sig, mu = W.sigma_vector(rows, C, idl, e)
                sv = tuple(sig[i] for i in sorted(sig))
                # A0 face: is any sigma <= 1/3 ?
                kk = (k, "antichain" if rel_within(rows, D)[1] == 0 else "mixed")
                r = a0byk.setdefault(kk, [0, 0])
                r[0] += 1
                if any(s <= ONE3 for s in sv):
                    r[1] += 1
                if k == 3:
                    d = detail3.setdefault(sh, {"n": 0, "q": 0, "a23": 0, "surv": 0,
                                                "sig": {}, "dpair": {}, "kill": {}})
                    d["n"] += 1
                    d["sig"][sv] = d["sig"].get(sv, 0) + 1
                    sigma_hist3[sv] = sigma_hist3.get(sv, 0) + 1
                qz = all(s in (ONE3, TWO3) for s in sv)
                if not qz:
                    if k == 3:
                        detail3[sh]["kill"]["sigma"] = detail3[sh]["kill"].get("sigma", 0) + 1
                    continue
                if k == 3:
                    detail3[sh]["q"] += 1
                quant += 1
                is23 = all(s == TWO3 for s in sv)
                if is23:
                    all23 += 1
                    if k == 3:
                        detail3[sh]["a23"] += 1
                        if len(all23_examples) < 8:
                            all23_examples.append(
                                (n, rows, C, D, sv, sh))
                # grid test of Q
                Q = W.insert_below(rows, C)
                cl = W.classify(Q)
                kt = killer_types(n + 1, C, D, cl["pairs"])
                grid = cl["grid"]
                # z-tight: grid AND some pair at a third
                third = any(f in (ONE3, TWO3) for f in cl["pairs"].values())
                if grid and third:
                    surv += 1
                if k == 3:
                    dpv = [cl["pairs"].get((u, v)) for u, v in
                           [(x, y) for x in sorted(sig) for y in sorted(sig) if x < y]]
                    dpv = tuple(f for f in dpv if f is not None)
                    detail3[sh]["dpair"][dpv] = detail3[sh]["dpair"].get(dpv, 0) + 1
                    key = "+".join(sorted(set(t for t, _, _, _ in kt))) if kt else "GRID"
                    detail3[sh]["kill"][key] = detail3[sh]["kill"].get(key, 0) + 1
                    if grid and third:
                        detail3[sh]["surv"] += 1
                key = "+".join(sorted(set(t for t, _, _, _ in kt))) if kt else "GRID"
                killer[key] = killer.get(key, 0) + 1
        if verbose:
            print("   ... n=%d done  %.1fs  (windows %d, |D|>=3 w/ antichain %d)"
                  % (n, time.time() - t0, tot_win, tot3a))

    print()
    print("G1  CENSUS  |P| <= %d : windows with |D| >= 3 and a D-antichain pair : %d"
          % (PMAX, tot3a))
    print("    by |D| :", dict(sorted(bysize.items())))
    print("    by shape:")
    for s in sorted(shapes, key=lambda s: (-shapes[s], s)):
        print("       %-14s %d" % (s, shapes[s]))
    print("    sigma-quantized (every sigma in {1/3,2/3})   %d" % quant)
    print("    every sigma = 2/3                            %d" % all23)
    print("    GRID-TIGHT SURVIVORS  (grid Q + a pair at a third)   %d" % surv)
    print("    killer-type histogram (sigma / DD / CC / DC; sets):")
    for s in sorted(killer, key=lambda s: -killer[s]):
        print("       %-12s %d" % (s, killer[s]))
    print("G4  A0 face  (sigma <= 1/3 occurrences):", dict(sorted(a0byk.items())))
    print()
    print("G2  |D| = 3 detail")
    for s in sorted(detail3, key=lambda s: -detail3[s]["n"]):
        d = detail3[s]
        print("    shape %-12s windows %-7d quantized %-6d all-2/3 %-6d survivors %d"
              % (s, d["n"], d["q"], d["a23"], d["surv"]))
        print("       killers:", dict(sorted(d["kill"].items(), key=lambda u: -u[1])))
        hh = sorted(d["sig"].items(), key=lambda u: -u[1])[:6]
        print("       sigma hist (top):", [(tuple(str(f) for f in k), v) for k, v in hh])
        hd = sorted(d["dpair"].items(), key=lambda u: -u[1])[:6]
        if hd:
            print("       D-pair val hist (top):", [(tuple(str(f) for f in k), v) for k, v in hd])
    print()
    if all23_examples:
        print("    examples with every sigma = 2/3:")
        for n, rows, C, D, sv, sh in all23_examples:
            Q = W.insert_below(rows, C)
            cl = W.classify(Q)
            kt = killer_types(n + 1, C, D, cl["pairs"])
            print("       n=%d P=%s C=%d D=%d shape=%s sigma=%s killers=%s"
                  % (n, rows, C, D, sh, tuple(str(f) for f in sv),
                     [(t, x, y, str(f)) for t, x, y, f in kt]))
    print("    census wall %.1fs" % (time.time() - t0))
    return dict(tot3a=tot3a, quant=quant, all23=all23, surv=surv,
                shapes=shapes, killer=killer)


# ------------------------------------------------------------------ G3
def G3(PMAX=6):
    """mixture identity for a 3-antichain D:  mu*lam_Q(a,b) = e p + A_c q + A_a + 2E_ac + E_ab + 3c
       checked against direct pair counts of Q, all 3-antichain windows |P| <= PMAX."""
    bad = tot = 0
    for n in range(1, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3 or rel_within(rows, D)[1] != 0:
                    continue
                x, A, E, cc, eP, mu = masses3(rows, C, idl, e)
                a, b, c3 = x
                Q = W.insert_below(rows, C)
                Eq, Nq = W.pair_counts_scatter(Q)
                tot += 1
                if Eq != mu:
                    bad += 1
                    continue
                # p = lam_P(a,b), q = lam_{P\c}(a,b)
                Ep, Np = W.pair_counts_scatter(rows)
                p = Fraction(Np[a][b], Ep)
                rows_c = W.strip(rows, {c3})
                Ec, Nc = W.pair_counts_scatter(rows_c)
                ia, ib = (a, b) if a < b else (b, a)
                idx = {v: k for k, v in enumerate(
                    [i for i in range(n) if i != c3])}
                pv = Fraction(Nc[idx[ia]][idx[ib]], Ec) if not (
                    rows[ia] >> ib & 1 or rows[ib] >> ia & 1) else None
                if pv is None:
                    continue
                lhs = mu * Fraction(Nq[a][b], Eq)
                rhs = eP * p + A[2] * pv + A[0] + 2 * E[1] + E[0] + 3 * cc
                if lhs != rhs:
                    bad += 1
    print("G3  Lemma M3 (8-ideal mixture, 3-antichain D) vs direct pair counts of Q,"
          " |P| <= %d : %d windows, %d mismatches" % (PMAX, tot, bad))
    return bad


# ------------------------------------------------------------------ G5
def G5(TMAX=7):
    """Lemma T (as proved): x,y,z pairwise incomparable and each of the three pair
       values in {1/3,2/3}  =>  the three are EQUAL.  (The proof uses only the
       cyclic sum in {1,2}; no global grid hypothesis is needed.)  Test on EVERY
       poset n <= TMAX and every antichain triple."""
    tot = bad = 0
    ex = []
    for n in range(3, TMAX + 1):
        for rows in W.read_bin(n):
            cl = W.classify(rows)
            pairs = cl["pairs"]
            rel = W.rel_pairs(rows)
            for i in range(n):
                for j in range(i + 1, n):
                    for k in range(j + 1, n):
                        if (i, j) in rel or (j, i) in rel or (i, k) in rel or \
                           (k, i) in rel or (j, k) in rel or (k, j) in rel:
                            continue
                        vals = (pairs[(i, j)], pairs[(i, k)], pairs[(j, k)])
                        if not all(v in (ONE3, TWO3) for v in vals):
                            continue
                        tot += 1
                        if not (vals[0] == vals[1] == vals[2]):
                            bad += 1
                            if len(ex) < 4:
                                ex.append((rows, i, j, k, tuple(str(v) for v in vals)))
    print("G5  Lemma T: all posets n<=%d, antichain triples with all three values"
          " in {1/3,2/3}: %d ; NON-uniform: %d" % (TMAX, tot, bad))
    for e in ex:
        print("       VIOLATION", e)
    return bad


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    G0(6)
    G5(min(PMAX, 7))
    G3(min(PMAX, 6))
    census(PMAX)