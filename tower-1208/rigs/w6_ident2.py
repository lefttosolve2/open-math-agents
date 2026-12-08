"""Desk 6 -- exact identities for the singleton-D theorem + the pair probe.

Identities (all (P,C) with D = {x}, brute force, exact Fractions):
  S1  lambda_Q(z,x) = e/(e+f),  f = #{L : L[0]=x} = e(P-x)
  S2  for a in A' = R\\B :   lambda_Q(x,a) = (e_R + M*lambda_P(x,a)) / (M + e_R)
      with M = mu_R(A')
  S3  for u,v != x :        lambda_Q(u,v) = (e*lambda_P + f*lambda_{P-x}) / (e+f)
  S4  lambda_Q(u,v) (u,v in R) = [2 e_R lambda_R + (e_R+Y) lambda_P]/(2e_R+Y),
      Y = M - e_R                          (the two-description convexity)
  S5  mu_Q = e + f = M + e_R

Probe: for every P of order <= nmax and every x in Min(P), with D = {x}:
  does P have an interior pair, where does it sit (involving x at 1/2 / at
  another value / inside R), and is Q naive?

Usage: python w6_ident2.py ident <n>
       python w6_ident2.py probe <n>
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from fractions import Fraction


def sub(rows, drop):
    n = len(rows)
    keep = [y for y in range(n) if y not in drop]
    idx = {y: k for k, y in enumerate(keep)}
    out = []
    for y in keep:
        r = 0
        for z in keep:
            if rows[y] >> z & 1:
                r |= 1 << idx[z]
        out.append(r)
    return tuple(out), idx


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


def ident(nmax):
    tot = dict(S1=0, S2=0, S3=0, S4=0, S5=0)
    fail = dict(S1=0, S2=0, S3=0, S4=0, S5=0)
    for n in range(2, nmax + 1):
        P = W.read_bin(W.LVL.format(n), n)
        for rows in P:
            e = tl.classify(rows)["T"]
            mins = [i for i in range(n) if rows[i] == 0]
            for x in mins:
                C = ((1 << n) - 1) ^ (1 << x)
                Q = W.insert_below(rows, C)
                EQ = tl.classify(Q)["T"]
                R, idx = sub(rows, {x})
                m = n - 1
                eR = tl.classify(R)["T"]
                LE, NP = brute(rows)
                LEQ, NQ = brute(Q)
                f = sum(1 for L in LE if L[0] == x)
                idR = W.ideals(R)
                muR = W.mu_all(R)[1]
                fullR = (1 << m) - 1
                B = 0
                for y in range(n):
                    if y != x and (rows[y] >> x & 1):
                        B |= 1 << idx[y]
                A = fullR ^ B
                M = muR[A]
                # S1
                tot["S1"] += 1
                if Fraction(NQ[n][x], EQ) != Fraction(e, e + f):
                    fail["S1"] += 1
                # S5
                tot["S5"] += 1
                if EQ != e + f or EQ != M + eR:
                    fail["S5"] += 1
                # S2
                for a in range(n):
                    if a == x or not (A >> idx[a] & 1):
                        continue
                    tot["S2"] += 1
                    lamP = Fraction(NP[x][a], e)
                    lhs = Fraction(NQ[x][a], EQ)
                    rhs = Fraction(eR, M + eR) + Fraction(M, M + eR) * lamP
                    if lhs != rhs:
                        fail["S2"] += 1
                # S4 then S3
                LER, NR = brute(R)
                for u in range(n):
                    if u == x:
                        continue
                    for v in range(u + 1, n):
                        if v == x:
                            continue
                        if (rows[v] >> u & 1) or (rows[u] >> v & 1):
                            continue
                        lamP = Fraction(NP[u][v], e)
                        lamR = Fraction(NR[idx[u]][idx[v]], eR)
                        Y = M - eR
                        tot["S4"] += 1
                        if Fraction(NQ[u][v], EQ) != (2 * eR * lamR + (eR + Y) * lamP) / (2 * eR + Y):
                            fail["S4"] += 1
                        tot["S3"] += 1
                        if Fraction(NQ[u][v], EQ) != (e * lamP + f * lamR) / (e + f):
                            fail["S3"] += 1
    print("ident n<=%d  %s" % (nmax, {k: "%d/%d" % (tot[k] - fail[k], tot[k]) for k in tot}))
    print("failures", fail)


def probe(nmax):
    from collections import Counter
    cnt = Counter()
    examples = {}
    for n in range(2, nmax + 1):
        P = W.read_bin(W.LVL.format(n), n)
        for rows in P:
            pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
            if not pint:
                continue
            mins = [i for i in range(n) if rows[i] == 0]
            for x in mins:
                C = ((1 << n) - 1) ^ (1 << x)
                Q = W.insert_below(rows, C)
                naive, iq, T, Nm = F.fast_has_interior(Q, want_pairs=False)
                # classify where the interior pairs sit
                kinds = set()
                for (u, v, num, den) in pint:
                    if u == x or v == x:
                        a = v if u == x else u
                        if 2 * num == den:
                            kinds.add("x-at-half")
                        else:
                            kinds.add("x-other")
                    else:
                        kinds.add("in-R")
                key = (tuple(sorted(kinds)), naive)
                cnt[key] += 1
                examples.setdefault(key, (n, tuple(rows), x))
    print("probe n<=%d : (kinds of interior pairs of P, Q naive) -> count" % nmax)
    for k in sorted(cnt):
        print("   %-40s %s  %6d   eg=%s" % (k[0], k[1], cnt[k], examples[k]))
    tot_i = sum(v for k, v in cnt.items())
    tot_naive = sum(v for k, v in cnt.items() if k[1])
    print("   total (P,x) with P interior:", tot_i, " of which Q naive:", tot_naive)


if __name__ == "__main__":
    if sys.argv[1] == "ident":
        ident(int(sys.argv[2]))
    else:
        probe(int(sys.argv[2]))
