"""Desk EXCHANGE (20261207) -- analysis of the C1 dump + the two exact identities.

FACES
  K1  R-corr  <=>  D3 + D2 = 0   (exact, every |D|=3 antichain window, |P| <= NMAX)
      where D3 = sum d3 over the triple multiset (Lemma Z3) and
            D2 = sum (min(al,be)+1)(be-al)  (the peeled k=2 value)
      R-corr: e*(lam_P(a,b)-1/2) + A_c*(lam_{P\\c}(a,b)-1/2) = 0
  K2  Min(C) <= U_x u U_y  =>  pair (x,y) at 1/2   [Theorem E4's face]
  K3  structure of the C1 dump at |P| <= NMAX
Usage: python w20_analyze.py [NMAX]
"""
import sys, json
from fractions import Fraction
import w18_rgamma as R


def face_K1(NMAX=8):
    print("K1  R-corr  <=>  D3 + D2 = 0   (all |D|=3 antichain windows, |P| <= %d)" % NMAX)
    tot = bad = 0
    for n in range(4, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in R.win_iter(n):
            a, b, c3 = x
            Crows, kept = R.strip(rows, D)
            iC = {v: k for k, v in enumerate(kept)}
            Us = [R.remap(up[i] & C, iC) for i in x]
            tri = R.firstpos(Crows, Us)
            D3 = sum(R.d3count(*t) for t in tri)
            D2 = sum((min(t[0], t[1]) + 1) * (t[1] - t[0]) for t in tri)
            Q = R.insert_below(rows, C)
            EQ, NQ = R.pair_counts(Q)
            _, NP = R.pair_counts(rows, e, idl, up)
            p = Fraction(NP[a][b], eP)
            rc, kept2 = R.strip(rows, {c3})
            i2 = {v: k for k, v in enumerate(kept2)}
            Ec, Nc = R.pair_counts(rc)
            q = Fraction(Nc[i2[a]][i2[b]], Ec)
            rc_corr = eP * (p - Fraction(1, 2)) + A[2] * (q - Fraction(1, 2))
            tot += 1
            if rc_corr != Fraction(D3 + D2, 2):
                bad += 1
                if bad < 4:
                    print("   MISMATCH rows=%s C=%d  rcorr=%s  (D3+D2)/2=%s"
                          % (rows, C, rc_corr, Fraction(D3 + D2, 2)))
    print("   windows %d   mismatches %d" % (tot, bad))
    return tot, bad


def face_K2(NMAX=8):
    print("K2  Lemma E5 (Min(C) <= U_x u U_y  =>  pair at 1/2, under C1): coverage and vacuity")
    tot = cov = covc1 = pairhalf = idbad = 0
    for n in range(4, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in R.win_iter(n):
            a, b, c3 = x
            Crows, kept = R.strip(rows, D)
            iC = {v: k for k, v in enumerate(kept)}
            Us = [R.remap(up[i] & C, iC) for i in x]
            mn = 0
            for i in range(len(Crows)):
                if Crows[i] == 0:
                    mn |= 1 << i
            tri = R.firstpos(Crows, Us)
            is_c1 = (eP == 2 * sum(E) + 12 * cc and
                     A[0] - 2 * E[2] == A[1] - 2 * E[1] == A[2] - 2 * E[0])
            tot += 1
            for (i, j) in ((0, 1), (0, 2), (1, 2)):
                if mn & ~(Us[i] | Us[j]) == 0:
                    cov += 1
                    if is_c1:
                        covc1 += 1
                    k3 = 3 - i - j
                    ok = all(R.d3count(t[i], t[j], t[k3])
                             + (min(t[i], t[j]) + 1) * (t[j] - t[i])
                             == (t[k3] + 3) * (t[j] - t[i])
                             + min(t[j], t[k3]) - min(t[i], t[k3])
                             for t in tri)
                    if not ok:
                        idbad += 1
                    if is_c1:
                        Q = R.insert_below(rows, C)
                        EQ, NQ = R.pair_counts(Q)
                        if Fraction(NQ[x[i]][x[j]], EQ) == Fraction(1, 2):
                            pairhalf += 1
                    break
    print("   windows %d   hypothesis met %d   of which C1 %d"
          % (tot, cov, covc1))
    print("   pointwise identity d3+d2 = dk failures %d" % idbad)
    print("   C1 + hypothesis windows with the pair at 1/2: %d / %d"
          % (pairhalf, covc1))


def face_K3(fn):
    recs = [json.loads(l) for l in open(fn)]
    print("K3  C1 dump: %d windows" % len(recs))
    tw = sum(1 for r in recs if r["twin"])
    au = sum(1 for r in recs if r["auto"])
    bal = sum(1 for r in recs if r["bal"])
    sw = sum(1 for r in recs if r["swap"])
    pt = sum(1 for r in recs if r["pointwise"])
    uni = sum(1 for r in recs if r["A"] == [6 * r["cc"]] * 3
              and r["E"] == [2 * r["cc"]] * 3 and r["e"] == 24 * r["cc"])
    ch = sum(1 for r in recs if r["cchain"])
    print("   twins %d   automorphic %d   multiset-swap %d   pointwise-induced %d"
          % (tw, au, sw, pt))
    print("   balanced %d   uniform arithmetic (A=6c,E=2c,e=24c) %d   C a chain %d"
          % (bal, uni, ch))
    from collections import Counter
    print("   |Min(P)| :", dict(Counter(r["minP"] for r in recs)))
    print("   |Min(C)| :", dict(Counter(r["cmin"] for r in recs)))
    print("   non-twins:")
    for r in recs:
        if not r["twin"]:
            print("      n=%d C=%d tri=%s minP=%d nauto=%d pointwise=%s |LE(C)|=%d Us=%s"
                  % (r["n"], r["C"], r["tri"], r["minP"], r["nauto"], r["pointwise"],
                     len(r["fp"]), r["Us"]))
    print("   non-uniform:")
    for r in recs:
        if not (r["A"] == [6 * r["cc"]] * 3 and r["E"] == [2 * r["cc"]] * 3
                and r["e"] == 24 * r["cc"]):
            print("      n=%d C=%d tri=%s A=%s E=%s e=%d c=%d twin=%s"
                  % (r["n"], r["C"], r["tri"], r["A"], r["E"], r["e"], r["cc"], r["twin"]))
    # E4 coverage on the dump
    cov = 0
    for r in recs:
        a, b, c3 = r["tri"]
        Us = r["Us"]
        # Min(C) in C-index space: we do not store Crows; recompute from rows
        rows = tuple(r["rows"])
        D = r["D"]
        Crows, kept = R.strip(rows, D)
        mn = 0
        for i in range(len(Crows)):
            if Crows[i] == 0:
                mn |= 1 << i
        if any(mn & ~(Us[i] | Us[j]) == 0 for (i, j) in ((0, 1), (0, 2), (1, 2))):
            cov += 1
    print("   E4 hypothesis (Min(C) <= U_x u U_y for some pair): %d / %d" % (cov, len(recs)))
    return recs


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    face_K1(NMAX)
    face_K2(NMAX)
    face_K3("w20-c1-dump-9.jsonl")