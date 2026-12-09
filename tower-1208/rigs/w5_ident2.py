"""Desk 5 -- exact verification of the deformation identities for up-set insertions.

For every poset P of order 2..N and EVERY ideal D of P (C = P\\D an up-set),
Q = P + {z} with z below exactly C, verified by brute-force enumeration of LE:

  (I1) gap bijection :  LE(Q)  <->  { (L,t) : L in LE(P), 0 <= t <= gamma_D(L) },
                        gamma_D(L) = max{ t : L[0..t-1] subset D }
  (I2) e(Q) = sum_L (gamma_D(L)+1) = mu(D) = sum_{J ideal <= D} e(J) e(P\\J)
  (I3) ideal mixture :  lambda_Q(u,v) = sum_{J ideal <= D} [e(J)e(P\\J)/mu(D)] lambda^{(J)}(u,v)
       with lambda^{(J)} = lambda_J on J, lambda_{P\\J} on P\\J, 1 if u in J, v not,
       0 if v in J, u not
  (I4) star formula  :  lambda_Q(z,r) = mu(D \\ up(r))/mu(D)  (r in D);  = 1  (r in C)
  (I5) tilt identity :  lambda_Q(u,v) - lambda_P(u,v)
                        = sum_L gamma_D(L) (1[u<v in L] - lambda_P(u,v)) / (e(P)+Gamma)
  (I6) two-term form when |D| = 1, D = {d}:
                        lambda_Q(u,v) = [ e(P) lambda_P + e(P-d) lambda_{P-d} ] / (e(P)+e(P-d))
  (I7) monotone star :  r < s in D  =>  lambda_Q(z,r) >= lambda_Q(z,s)

All exact (Fractions).  Run: python w5_ident2.py N
"""
import sys
from fractions import Fraction
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F

LVL = W.LVL


def induced(rows, mask, n):
    el = [x for x in range(n) if mask >> x & 1]
    idx = {x: k for k, x in enumerate(el)}
    sub = []
    for x in el:
        r = 0
        for y in el:
            if rows[x] >> y & 1:
                r |= 1 << idx[y]
        sub.append(r)
    return tuple(sub), idx


def LE_stats(rows, n):
    LE = W.lin_exts(rows)
    e = len(LE)
    N = {}
    for L in LE:
        p = {x: i for i, x in enumerate(L)}
        for x in range(n):
            for y in range(n):
                if x != y and p[x] < p[y]:
                    N[(x, y)] = N.get((x, y), 0) + 1
    return LE, e, N


def run(N=5):
    cnt = {k: 0 for k in ["I1", "I2", "I3", "I4", "I5", "I6", "I7"]}
    bad = {k: 0 for k in cnt}
    ex = []
    for n in range(2, N + 1):
        for rows in W.read_bin(LVL.format(n), n):
            full = (1 << n) - 1
            up = F.closure_up(rows)
            upc = [up[x] | (1 << x) for x in range(n)]
            LEP, eP, NP = LE_stats(rows, n)
            idl = F.ideals(rows)
            EJ, NJ, EU, NU = {}, {}, {}, {}
            for J in idl:
                sub, idx = induced(rows, J, n)
                LJ, eJ, Nj = LE_stats(sub, len(idx))
                EJ[J] = eJ
                NJ[J] = (Nj, idx)
                U = full ^ J
                sub, idx = induced(rows, U, n)
                LU, eU, Nu = LE_stats(sub, len(idx))
                EU[U] = eU
                NU[U] = (Nu, idx)
            rel = set()
            for i in range(n):
                r = rows[i]
                while r:
                    b = r & -r
                    rel.add((b.bit_length() - 1, i))
                    r ^= b
            for D in idl:
                C = full ^ D
                Q = W.insert_below(rows, C)
                LEQ, muD, NQ = LE_stats(Q, n + 1)
                pairs = []
                Gam = 0
                for L in LEP:
                    g = 0
                    for x in L:
                        if D >> x & 1:
                            g += 1
                        else:
                            break
                    Gam += g
                    for t in range(g + 1):
                        pairs.append(tuple(L[:t]) + (n,) + tuple(L[t:]))
                cnt["I1"] += 1
                if sorted(pairs) != sorted(LEQ):
                    bad["I1"] += 1
                    ex.append(("I1", n, rows, D))
                cnt["I2"] += 1
                muid = sum(EJ[J] * EU[full ^ J] for J in idl if J & ~D == 0)
                if not (muD == len(pairs) == eP + Gam == muid):
                    bad["I2"] += 1
                    ex.append(("I2", n, rows, D, muD, len(pairs), eP + Gam, muid))
                cnt["I3"] += 1
                for u in range(n):
                    for v in range(u + 1, n):
                        if (u, v) in rel or (v, u) in rel:
                            continue
                        tot = Fraction(0)
                        for J in idl:
                            if J & ~D:
                                continue
                            w = Fraction(EJ[J] * EU[full ^ J], muD)
                            if not w:
                                continue
                            if (J >> u & 1) and (J >> v & 1):
                                Nj, idx = NJ[J]
                                val = Fraction(Nj.get((idx[u], idx[v]), 0), EJ[J])
                            elif not (J >> u & 1) and not (J >> v & 1):
                                Nu, idx = NU[full ^ J]
                                val = Fraction(Nu.get((idx[u], idx[v]), 0), EU[full ^ J])
                            elif (J >> u & 1):
                                val = Fraction(1)
                            else:
                                val = Fraction(0)
                            tot += w * val
                        if tot != Fraction(NQ.get((u, v), 0), muD):
                            bad["I3"] += 1
                            ex.append(("I3", n, rows, D, u, v, str(tot),
                                       "%d/%d" % (NQ.get((u, v), 0), muD)))
                cnt["I4"] += 1
                for r in range(n):
                    nq = NQ.get((n, r), 0)
                    if D >> r & 1:
                        A = D & ~upc[r]
                        I = A
                        ch = True
                        while ch:
                            ch = False
                            t = I
                            while t:
                                b = t & -t
                                x = b.bit_length() - 1
                                t ^= b
                                if rows[x] & ~I:
                                    I ^= b
                                    ch = True
                        pred = Fraction(sum(EJ[J] * EU[full ^ J] for J in idl if J & ~I == 0), muD)
                    else:
                        pred = Fraction(1)
                    if pred != Fraction(nq, muD):
                        bad["I4"] += 1
                        ex.append(("I4", n, rows, D, r, str(pred), "%d/%d" % (nq, muD)))
                cnt["I5"] += 1
                for u in range(n):
                    for v in range(n):
                        if u == v or (u, v) in rel or (v, u) in rel:
                            continue
                        s = 0
                        for L in LEP:
                            g = 0
                            for x in L:
                                if D >> x & 1:
                                    g += 1
                                else:
                                    break
                            if L.index(u) < L.index(v):
                                s += g
                        tilt = Fraction(s, eP + Gam) - Fraction(NP.get((u, v), 0) * Gam, eP * (eP + Gam))
                        if Fraction(NQ.get((u, v), 0), muD) - Fraction(NP.get((u, v), 0), eP) != tilt:
                            bad["I5"] += 1
                            ex.append(("I5", n, rows, D, u, v))
                if bin(D).count('1') == 1:
                    cnt["I6"] += 1
                    d = D.bit_length() - 1
                    Pm = full ^ D
                    sub, idx = induced(rows, Pm, n)
                    LEm, em, Nm = LE_stats(sub, len(idx))
                    for u in range(n):
                        for v in range(n):
                            if u == v or u == d or v == d:
                                continue
                            if (u, v) in rel or (v, u) in rel:
                                continue
                            pred = (Fraction(NP.get((u, v), 0)) + Fraction(Nm.get((idx[u], idx[v]), 0), 1)) / (eP + em)
                            if pred != Fraction(NQ.get((u, v), 0), muD):
                                bad["I6"] += 1
                                ex.append(("I6", n, rows, D, u, v))
                cnt["I7"] += 1
                for r in range(n):
                    for s in range(n):
                        if r == s or not (D >> r & 1) or not (D >> s & 1) or (r, s) not in rel:
                            continue
                        # r < s  =>  {s in J} subset {r in J}  =>  lambda(z,r) <= lambda(z,s)
                        if NQ.get((n, r), 0) > NQ.get((n, s), 0):
                            bad["I7"] += 1
                            ex.append(("I7", n, rows, D, r, s))
        print("n=%d done  %s" % (n, {k: (cnt[k], bad[k]) for k in ["I1", "I2", "I3", "I4", "I5", "I6", "I7"]}), flush=True)
    print("identities: instances / failures")
    for k in ["I1", "I2", "I3", "I4", "I5", "I6", "I7"]:
        print("  %s : %7d / %d" % (k, cnt[k], bad[k]))
    for e in ex[:10]:
        print("   EX", e)
    return cnt, bad


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
