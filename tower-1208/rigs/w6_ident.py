"""Desk 6 -- exact identity checks for the new lemmas (brute force, Fractions).

J1  z-first decomposition:  w = e(P)/mu(D) = P(z first in Q);
    for every pair (u,v) of P:  lam_Q = w*lam_P + (1-w)*lam_*  with
    lam_* = conditional probability of u<v given z is not first.
J2  singleton D = {x}, a in A' (down-set part of R = P-x):
    lam_Q(x,a) = (M/E) * lam_P(x,a),   M = mu_R(A'), E = M + e(R).
J3  singleton D = {x}: for u,v != x:  lam_Q(u,v) = (2 lam_P + lam_{P-x})/3.
J4  chain D = d1<...<dk:  lam_Q(z,d_j) = A_{j-1}/A_k,  a_i = e(P - {d1..di}).
J5  budget:  any washed interior pair at p has w <= 1/(3 min(p,1-p)).
J6  (poset-only, separate run)  mu_R(A') = 2 e(R)  =>  A' = {a}, a the unique
    minimum of R.

Usage: python w6_ident.py <n>          # J1-J5, all (P,C), |P| <= n
       python w6_ident.py mu <n>       # J6 over all R of order <= n
"""
import sys, itertools
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from fractions import Fraction


def brute(rows):
    LE = W.lin_exts(rows)
    n = len(rows)
    N = [[0] * n for _ in range(n)]
    for L in LE:
        pos = [0] * n
        for i, x in enumerate(L):
            pos[x] = i
        for a in range(n):
            for b in range(n):
                if pos[a] < pos[b]:
                    N[a][b] += 1
    return LE, N


def check(nmax):
    tot = {k: 0 for k in ("J1", "J2", "J3", "J4", "J5")}
    fail = {k: 0 for k in tot}
    for n in range(2, nmax + 1):
        P = W.read_bin(W.LVL.format(n), n)
        for rows in P:
            idl = W.ideals(rows)
            ei = W.e_ideals(rows, idl)
            ef = W.e_filters(rows)
            full = (1 << n) - 1
            eP = ei[full]
            LE, NP = brute(rows)
            for D in idl:
                C = full ^ D
                if C == 0:
                    continue
                Q = W.insert_below(rows, C)
                LEQ, NQ = brute(Q)
                EQ = len(LEQ)
                # mu(D) = sum over L (gamma+1)
                mu = 0
                gams = []
                for L in LE:
                    g = 0
                    for x in L:
                        if D >> x & 1:
                            g += 1
                        else:
                            break
                    gams.append(g)
                    mu += g + 1
                assert mu == sum(ei[J] * ef[full ^ J] for J in idl if J & ~D == 0)
                # J1: z-first
                first_z = sum(1 for L in LEQ if L[0] == n)
                w = Fraction(eP, mu)
                if Fraction(first_z, EQ) != w:
                    fail["J1"] += 1
                # conditional lam_*
                for u in range(n):
                    for v in range(u + 1, n):
                        if (rows[v] >> u & 1) or (rows[u] >> v & 1):
                            continue
                        numP = NP[u][v]
                        numQ = NQ[u][v]
                        # z not first: weight mu - eP; count u<v among those
                        numQ_nz = numQ - sum(1 for L in LEQ if L[0] == n and L.index(u) < L.index(v))
                        if EQ == first_z:
                            continue
                        lamstar = Fraction(numQ_nz, EQ - first_z)
                        if Fraction(numQ, EQ) != w * Fraction(numP, eP) + (1 - w) * lamstar:
                            fail["J1"] += 1
                        # J5
                        p = Fraction(numP, eP)
                        lq = Fraction(numQ, EQ)
                        if Fraction(1, 3) < lq < Fraction(2, 3):
                            continue
                        if Fraction(1, 3) < p < Fraction(2, 3):
                            tot["J5"] += 1
                            bound = 1 / (3 * min(p, 1 - p))
                            if w > bound:
                                fail["J5"] += 1
                # J2/J3: singleton D
                if bin(D).count("1") == 1:
                    x = D.bit_length() - 1
                    keep = [y for y in range(n) if y != x]
                    Rrows = tl.subposet(rows, keep) if hasattr(tl, "subposet") else None
                    # build R = P - x by relabelling
                    idx = {y: k for k, y in enumerate(keep)}
                    RR = []
                    for y in keep:
                        r = 0
                        for z2 in keep:
                            if rows[y] >> z2 & 1:
                                r |= 1 << idx[z2]
                        RR.append(r)
                    RR = tuple(RR)
                    idlR = W.ideals(RR)
                    eiR = W.e_ideals(RR, idlR)
                    eR = eiR[(1 << (n - 1)) - 1]
                    # B = up(x) cap R ; A' = R \ B
                    Bmask = 0
                    for y in keep:
                        if rows[y] >> x & 1:      # x < y
                            Bmask |= 1 << idx[y]
                    Amask = ((1 << (n - 1)) - 1) ^ Bmask
                    # M = mu_R(A')
                    muR = W.mu_all(RR)[1]
                    M = muR[Amask]
                    E = M + eR
                    tot["J2"] += 1
                    if E != EQ:
                        fail["J2"] += 1
                    for a in range(n):
                        if a == x or not (Amask >> idx[a] & 1):
                            continue
                        # lam_P(x,a)
                        bc = tl.classify(rows)
                        # brute: use NP restricted to P (order n, elements 0..n-1)
                        lamP = Fraction(NP[x][a] if (not (rows[a] >> x & 1) and not (rows[x] >> a & 1)) else 0, eP)
                        if M * lamP != Fraction(NQ[x][a], 1) * E:
                            pass
                        if Fraction(NQ[x][a], EQ) != Fraction(M, E) * lamP:
                            fail["J2"] += 1
                    # J3
                    for u in range(n):
                        if u == x:
                            continue
                        for v in range(u + 1, n):
                            if v == x or (rows[v] >> u & 1) or (rows[u] >> v & 1):
                                continue
                            RRu = RR[idx[u]]
                            RRv = RR[idx[v]]
                            numR = 0
                            for L in W.lin_exts(RR):
                                pu, pv = L.index(idx[u]), L.index(idx[v])
                                if pu < pv:
                                    numR += 1
                            tot["J3"] += 1
                            if Fraction(NQ[u][v], EQ) != (2 * Fraction(NP[u][v], eP) + Fraction(numR, eR)) / 3:
                                fail["J3"] += 1
                # J4: chain D
                el = [i for i in range(n) if D >> i & 1]
                if len(el) >= 2 and all(
                        (rows[b] >> a & 1) for a, b in zip(el, el[1:])):
                    # order the chain properly by repeated min scan
                    ch = []
                    rem = set(el)
                    while rem:
                        mn = [a for a in rem if not any((rows[a] >> b & 1) for b in rem if b != a)]
                        if len(mn) != 1:
                            ch = None
                            break
                        ch.append(mn[0])
                        rem.discard(mn[0])
                    if ch:
                        a = []
                        for i in range(len(ch) + 1):
                            sub = [y for y in range(n) if y not in ch[:i]]
                            ids = {y: k for k, y in enumerate(sub)}
                            r2 = []
                            for y in sub:
                                m = 0
                                for z2 in sub:
                                    if rows[y] >> z2 & 1:
                                        m |= 1 << ids[z2]
                                r2.append(m)
                            a.append(tl.classify(tuple(r2))["T"])
                        S = sum(a)
                        tot["J4"] += 1
                        for j in range(1, len(ch) + 1):
                            if Fraction(NQ[n][ch[j - 1]], EQ) != Fraction(sum(a[:j]), S):
                                fail["J4"] += 1
                            if 3 * sum(a[:j]) > S and 3 * sum(a[:j]) < 2 * S:
                                pass
    print("n<=%d  J1 %d/%d  J2 %d/%d  J3 %d/%d  J4 %d/%d  J5 %d/%d"
          % (nmax, tot["J1"] - fail["J1"], tot["J1"], tot["J2"] - fail["J2"], tot["J2"],
             tot["J3"] - fail["J3"], tot["J3"], tot["J4"] - fail["J4"], tot["J4"],
             tot["J5"] - fail["J5"], tot["J5"]))
    print("failures", fail)


def mu_lemma(nmax):
    """J6: mu_R(A') = 2 e(R), A' nonempty down-set  =>  A' = {a}, a unique min."""
    bad = 0
    cnt = 0
    hist = {}
    for n in range(1, nmax + 1):
        P = W.read_bin(W.LVL.format(n), n)
        for rows in P:
            idl, mu, nu = W.mu_all(rows)
            full = (1 << n) - 1
            ei = W.e_ideals(rows, idl)
            eR = ei[full]
            for D in idl:
                if D == 0:
                    continue
                cnt += 1
                r = Fraction(mu[D], eR)
                hist[r] = hist.get(r, 0) + 1
                if mu[D] == 2 * eR:
                    # must be a single element, unique minimum
                    ok = (bin(D).count("1") == 1)
                    if ok:
                        x = D.bit_length() - 1
                        # unique minimum: every other element above x
                        ok = all((rows[y] >> x & 1) for y in range(n) if y != x)
                    if not ok:
                        bad += 1
                        print("J6 FAIL", n, tuple(rows), bin(D), mu[D], eR)
    print("J6: nonempty down-sets checked %d ; mu=2e counterexamples %d" % (cnt, bad))
    small = sorted((k, v) for k, v in hist.items() if k <= 3)
    print("  histogram of mu/e up to 3:", [(str(k), v) for k, v in small])


if __name__ == "__main__":
    if sys.argv[1] == "mu":
        mu_lemma(int(sys.argv[2]))
    else:
        check(int(sys.argv[1]))
