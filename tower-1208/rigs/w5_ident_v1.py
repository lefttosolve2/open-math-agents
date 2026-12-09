"""Desk 5 -- exact verification of the deformation identities for up-set insertions.

For every poset P of order 2..N and EVERY up-set C of P (D = P \\ C = ideal),
Q = P + {z} with z below exactly C, verified by brute-force enumeration of LE:

  (I1) gap bijection :  LE(Q)  <->  { (L,t) : L in LE(P), 0 <= t <= gamma_D(L) }
                        gamma_D(L) = max{ t : L[0..t-1] subset D }
  (I2) e(Q) = sum_L (gamma_D(L)+1) = mu(D) = sum_{J ideal <= D} e(J) e(P\\J)
  (I3) ideal mixture :  lambda_Q(u,v) = sum_{J ideal <= D} [e(J)e(P\\J)/mu(D)] lambda^{(J)}(u,v)
        with lambda^{(J)} = lambda_J on J, lambda_{P\\J} on P\\J, 0 (u in J, v not), 1 (v in J, u not)
  (I4) star formula  :  lambda_Q(z,r) = mu(D\\up(r))/mu(D)      (r in D)
                        lambda_Q(z,r) = 1                      (r in C)
  (I5) tilt identity :  lambda_Q(u,v) - lambda_P(u,v)
                        = [ sum_L gamma_D(L) (1[u<v in L] - lambda_P(u,v)) ] / (e(P)+Gamma)
  (I6) two-term form when |D| = 1, D={d}:
                        lambda_Q(u,v) = [ e(P) lambda_P + e(P-d) lambda_{P-d} ] / (e(P)+e(P-d))
  (I7) monotone star :  r <= s in D  =>  lambda_Q(z,r) >= lambda_Q(z,s)

Every identity is exact (Fractions), no floating point.  Prints one line per check
family with the number of instances and the number of failures.
"""
import sys, itertools
from fractions import Fraction
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W

LVL = W.LVL


def largest_ideal(rows, A, n):
    """largest ideal of P contained in the subset A."""
    I = A
    changed = True
    while changed:
        changed = False
        t = I
        while t:
            b = t & -t
            x = b.bit_length() - 1
            t ^= b
            if rows[x] & ~I:
                I ^= b
                changed = True
    return I


def relset(rows):
    n = len(rows)
    R = set()
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            R.add((b.bit_length() - 1, i))
            r ^= b
    return R


def run(N=6, verbose=False):
    cnt = {k: 0 for k in ["I1", "I2", "I3", "I4", "I5", "I6", "I7"]}
    bad = {k: 0 for k in cnt}
    ex = []

    for n in range(2, N + 1):
        for rows in W.read_bin(LVL.format(n), n):
            full = (1 << n) - 1
            up = [0] * n
            for i in range(n):
                r = rows[i]
                while r:
                    b = r & -r
                    up[b.bit_length() - 1] |= 1 << i
                    r ^= b
            # transitive closure of up
            ch = True
            while ch:
                ch = False
                for x in range(n):
                    m = up[x]
                    t = m
                    while t:
                        b = t & -t
                        y = b.bit_length() - 1
                        t ^= b
                        if up[y] & ~m:
                            m |= up[y]
                            ch = True
                    up[x] = m
            upc = [up[x] | (1 << x) for x in range(n)]

            LEP = W.lin_exts(rows)
            eP = len(LEP)
            posP = [{x: i for i, x in enumerate(L)} for L in LEP]
            NP = [[0] * n for _ in range(n)]
            for L in LEP:
                p = {x: i for i, x in enumerate(L)}
                for x in range(n):
                    for y in range(n):
                        if p[x] < p[y]:
                            NP[x][y] += 1

            idl = W.ideals(rows)
            ei = W.e_ideals(rows, idl)
            ef = W.e_filters(rows)
            for D in idl:
                C = full ^ D
                Q = W.insert_below(rows, C)
                LEQ = W.lin_exts(Q)          # elements 0..n-1 plus z = n
                # ---- (I1)(I2)
                pairs = []
                for L in LEP:
                    g = 0
                    for x in L:
                        if D >> x & 1:
                            g += 1
                        else:
                            break
                    for t in range(g + 1):
                        pairs.append(tuple(L[:t]) + (n,) + tuple(L[t:]))
                cnt["I1"] += 1
                if sorted(pairs) != sorted(LEQ):
                    bad["I1"] += 1
                    ex.append(("I1", n, rows, D))
                muD = len(LEQ)
                cnt["I2"] += 1
                mub = sum(1 for _ in pairs)     # == sum_L (gamma+1)
                muid = sum(ei[J] * ef[full ^ J] for J in idl if J & ~D == 0)
                if not (muD == mub == muid):
                    bad["I2"] += 1
                    ex.append(("I2", n, rows, D, muD, mub, muid))
                # ---- (I3) mixture over ideals
                cnt["I3"] += 1
                for u in range(n):
                    for v in range(u + 1, n):
                        if (u, v) in relset(rows) or (v, u) in relset(rows):
                            continue
                        tot = Fraction(0)
                        for J in idl:
                            if J & ~D:
                                continue
                            w = Fraction(ei[J] * ef[full ^ J], muD)
                            if not w:
                                continue
                            if (J >> u & 1) and (J >> v & 1):
                                # lambda_J : count ideals inside J
                                # brute: linear extensions of induced J
                                el = [x for x in range(n) if J >> x & 1]
                                idx = {x: k for k, x in enumerate(el)}
                                sub = []
                                for x in el:
                                    r = 0
                                    for y in el:
                                        if rows[x] >> y & 1:
                                            r |= 1 << idx[y]
                                    sub.append(r)
                                LJ = W.lin_exts(tuple(sub))
                                val = Fraction(sum(1 for L in LJ if L.index(idx[u]) < L.index(idx[v])), len(LJ))
                            elif not (J >> u & 1) and not (J >> v & 1):
                                U = full ^ J
                                el = [x for x in range(n) if U >> x & 1]
                                idx = {x: k for k, x in enumerate(el)}
                                sub = []
                                for x in el:
                                    r = 0
                                    for y in el:
                                        if rows[x] >> y & 1:
                                            r |= 1 << idx[y]
                                    sub.append(r)
                                LJ = W.lin_exts(tuple(sub))
                                val = Fraction(sum(1 for L in LJ if L.index(idx[u]) < L.index(idx[v])), len(LJ))
                            elif (J >> u & 1) and not (J >> v & 1):
                                val = Fraction(1)
                            else:
                                val = Fraction(0)
                            tot += w * val
                        NQ = sum(1 for L in LEQ if L.index(u) < L.index(v))
                        if tot != Fraction(NQ, muD):
                            bad["I3"] += 1
                            ex.append(("I3", n, rows, D, u, v, str(tot), "%d/%d" % (NQ, muD)))
                # ---- (I4) star formula
                cnt["I4"] += 1
                for r in range(n):
                    NQ = sum(1 for L in LEQ if L.index(n) < L.index(r))
                    if D >> r & 1:
                        A = D & ~upc[r]
                        IA = largest_ideal(rows, A, n)
                        muA = sum(ei[J] * ef[full ^ J] for J in idl if J & ~IA == 0)
                        pred = Fraction(muA, muD)
                    else:
                        pred = Fraction(1)
                    if pred != Fraction(NQ, muD):
                        bad["I4"] += 1
                        ex.append(("I4", n, rows, D, r, str(pred), "%d/%d" % (NQ, muD)))
                # ---- (I5) tilt identity
                cnt["I5"] += 1
                Gam = muD - eP
                for u in range(n):
                    for v in range(n):
                        if u == v:
                            continue
                        if (u, v) in relset(rows) or (v, u) in relset(rows):
                            continue
                        s = 0
                        for L in LEP:
                            g = 0
                            for x in L:
                                if D >> x & 1:
                                    g += 1
                                else:
                                    break
                            s += g * (1 if L.index(u) < L.index(v) else 0)
                        tilt = Fraction(s, eP + Gam) - Fraction(NP[u][v] * Gam, eP * (eP + Gam))
                        NQ = sum(1 for L in LEQ if L.index(u) < L.index(v))
                        if Fraction(NQ, muD) - Fraction(NP[u][v], eP) != tilt:
                            bad["I5"] += 1
                            ex.append(("I5", n, rows, D, u, v))
                # ---- (I6) |D| = 1
                if bin(D).count('1') == 1:
                    cnt["I6"] += 1
                    d = D.bit_length() - 1
                    Pm = [x for x in range(n) if x != d]
                    idx = {x: k for k, x in enumerate(Pm)}
                    sub = []
                    for x in Pm:
                        r = 0
                        for y in Pm:
                            if rows[x] >> y & 1:
                                r |= 1 << idx[y]
                        sub.append(r)
                    LEm = W.lin_exts(tuple(sub))
                    e1 = len(LEm)
                    for u in range(n):
                        for v in range(n):
                            if u == v or u == d or v == d:
                                continue
                            if (u, v) in relset(rows) or (v, u) in relset(rows):
                                continue
                            Nm = sum(1 for L in LEm if L.index(idx[u]) < L.index(idx[v]))
                            pred = (Fraction(eP) * Fraction(NP[u][v], eP)
                                    + Fraction(e1) * Fraction(Nm, e1)) / (eP + e1)
                            NQ = sum(1 for L in LEQ if L.index(u) < L.index(v))
                            if pred != Fraction(NQ, muD):
                                bad["I6"] += 1
                                ex.append(("I6", n, rows, D, u, v))
                # ---- (I7) monotone star on D
                R = relset(rows)
                cnt["I7"] += 1
                for r in range(n):
                    for s in range(n):
                        if r == s or not (D >> r & 1) or not (D >> s & 1):
                            continue
                        if (r, s) not in R:
                            continue
                        Nr = sum(1 for L in LEQ if L.index(n) < L.index(r))
                        Ns = sum(1 for L in LEQ if L.index(n) < L.index(s))
                        if Nr < Ns:
                            bad["I7"] += 1
                            ex.append(("I7", n, rows, D, r, s))
    print("identities: instances / failures")
    for k in ["I1", "I2", "I3", "I4", "I5", "I6", "I7"]:
        print("  %s : %7d / %d" % (k, cnt[k], bad[k]))
    for e in ex[:10]:
        print("   EX", e)
    return cnt, bad


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
