"""Desk EXIT mass faces (20261208) -- w27_mass.py

W1  Lemma E1 mass reading at every C1 window: S_x := A_x + 2E_xy + 2E_xz + 6c = mu/3,
    sigma(x) = 2/3;  at xyx windows S_a = S_c (the (a,c)-twin carries equal ideal mass),
    at yzz S_b = S_c.   [lead (1) of the head brief]
W2  minima-walk bookkeeping (desk L section 2 lemma 4): at the six,
        e(P) = P_x + R_x,  P_x = sum_{x in S} (|S|-1)! e(P\\S),
        R_x  = sum_{T <= D\\x} |T|! sum_{c in C, c minimal in P\\T} e(P\\(T+c)),
    and R_x >= (k-1)(k-2)! e(C) with k = 3.                  [lead (3)]
W3  Lemma M-k pair mixture at the six:
        mu lam_Q(u,v) = sum_{u in S, v notin S} m(S) + (1/2) sum_{u,v in S} m(S)
                        + sum_{u,v notin S} m(S) lam_{P\\S}(u,v),   m(S)=|S|! e(P\\S)
    vs the direct pair counts on Q = P+z;  lam_Q(a,b) = 1/2 checked.  [lead (2)]
Own code; w18 prims read-only; Fraction throughout.
Usage: python w27_mass.py [W1|W2|W3|all]
"""
import sys, os, time
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w27_measure as W27


def D_of(r):
    D = 0
    for t in r["tri"]:
        D |= 1 << t
    return D


def W1(R):
    print("W1  Lemma E1: S_x = mu/3 at every C1 window; twin-side mass equality")
    bad = Counter()
    tab = Counter()
    for r in R:
        a, b, c3 = r["tri"]
        A, E, cc, mu = r["A"], r["E"], r["cc"], r["mu"]
        S = [A[0] + 2 * E[0] + 2 * E[1] + 6 * cc,
             A[1] + 2 * E[0] + 2 * E[2] + 6 * cc,
             A[2] + 2 * E[1] + 2 * E[2] + 6 * cc]
        for i in range(3):
            if 3 * S[i] != mu:
                bad["S_x != mu/3"] += 1
        k = W27.cls_of(r["Us"])
        if k == "xyx" and S[0] != S[2]:
            bad["xyx S_a != S_c"] += 1
        if k == "yzz" and S[1] != S[2]:
            bad["yzz S_b != S_c"] += 1
        tab[(r["depth"], k)] += 1
    print("   windows %d  failures %s  (expect {})" % (len(R), dict(bad)))
    print("   (depth, U-class) coverage: %s"
          % dict((str(k), v) for k, v in sorted(tab.items(), key=str)))


def W2(R):
    print("W2  minima-walk bookkeeping e(P) = P_x + R_x at the six")
    six = [r for r in R if r["depth"] == "10" and not r.get("swap", True)]
    bad = 0
    for r in sorted(six, key=lambda z: z["C"]):
        rows = tuple(r["rows"])
        n = len(rows)
        full = (1 << n) - 1
        C = r["C"]
        D = D_of(r)
        e, idl, up = w18.dp_all(rows)
        eP = e[full]
        for x in r["tri"]:
            # P_x = sum over S containing x, S subset D, of (|S|-1)! e(P\S)
            Px = 0
            Rx = 0
            for S in range(1 << n):
                if S & ~D:
                    continue
                if not (S >> x & 1):
                    continue
                Px += w18.f3count(0, 0, 0) * 0 + factorial(bin(S).count("1") - 1) \
                    * e[full ^ S]
            for T in range(1 << n):
                if T & ~D:
                    continue
                if T >> x & 1:
                    continue
                tf = factorial(bin(T).count("1"))
                inner = 0
                for c in range(n):
                    if not (C >> c & 1):
                        continue
                    # c minimal in P\T
                    if rows[c] & (full ^ T) == 0:
                        inner += tf * e[full ^ (T | (1 << c))]
                Rx += inner
            if Px + Rx != eP:
                bad += 1
            if Rx < 2 * factorial(1) * r["cc"]:
                bad += 1
            print("   C=%-5s x=%d  P_x=%d R_x=%d  P_x+R_x=%d  e(P)=%d  [%s]  "
                  "R_x >= 2*e(C)=%d [%s]"
                  % (r["C"], x, Px, Rx, Px + Rx, eP, Px + Rx == eP,
                     2 * r["cc"], Rx >= 2 * r["cc"]))
    print("   walk failures %d (expect 0)" % bad)


def factorial(m):
    out = 1
    for i in range(2, m + 1):
        out *= i
    return out


def W3(R):
    print("W3  Lemma M-k pair mixture vs direct pair counts on Q, at the six")
    six = [r for r in R if r["depth"] == "10" and not r.get("swap", True)]
    bad = Counter()
    for r in sorted(six, key=lambda z: z["C"]):
        rows = tuple(r["rows"])
        n = len(rows)
        full = (1 << n) - 1
        C = r["C"]
        D = D_of(r)
        e, idl, up = w18.dp_all(rows)
        Q = w18.insert_below(rows, C)
        EQ, NQ = w18.pair_counts(Q)
        z = n
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                u, v = r["tri"][i], r["tri"][j]
                tot = Fraction(0)
                for S in range(1 << n):
                    if S & ~D:
                        continue
                    mS = factorial(bin(S).count("1")) * e[full ^ S]
                    if not mS:
                        continue
                    Su, Sv = (S >> u) & 1, (S >> v) & 1
                    if Su and not Sv:
                        tot += mS
                    elif Sv and not Su:
                        tot += 0
                    elif Su and Sv:
                        tot += Fraction(mS, 2)
                    else:
                        sub = full ^ S
                        kept = [t for t in range(n) if (sub >> t) & 1]
                        idx = {vv: k for k, vv in enumerate(kept)}
                        sm = 0
                        for t in kept:
                            mask = 0
                            rr = rows[t]
                            while rr:
                                bb = rr & -rr
                                q = bb.bit_length() - 1
                                rr ^= bb
                                if (sub >> q) & 1:
                                    mask |= 1 << idx[q]
                            sm |= 0
                        esub, idsub, upsub = w18.dp_all(
                            w18.strip(rows, {t for t in range(n) if not (sub >> t) & 1})[0])
                        eS, NS = w18.pair_counts(
                            w18.strip(rows, {t for t in range(n) if not (sub >> t) & 1})[0],
                            esub, idsub, upsub)
                        tot += mS * Fraction(NS[idx[u]][idx[v]], eS)
                lhs = Fraction(NQ[u][v], EQ)
                if tot != EQ * lhs:
                    bad["M-kpair %d,%d" % (i, j)] += 1
        if 2 * NQ[r["tri"][0]][r["tri"][1]] != EQ:
            bad["lambda_Q(a,b) != 1/2"] += 1
        print("   C=%-5s  mu=%d e(Q)=%d [%s]  lam_Q(a,b)=%s"
              % (r["C"], r["mu"], EQ, r["mu"] == EQ,
                 Fraction(NQ[r["tri"][0]][r["tri"][1]], EQ)))
    print("   mismatches %s  (expect {})" % dict(bad))


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    R = W27.recs_all()
    if which in ("W1", "all"):
        W1(R)
    if which in ("W2", "all"):
        W2(R)
    if which in ("W3", "all"):
        W3(R)
    print("(%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
