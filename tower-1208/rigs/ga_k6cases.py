"""K6 case verification over all two-minima posets of order <= N.

Normal form (proved in the GAPB/BI memos): Q <-> (R, A', B') with A', B'
disjoint down-sets of R, C = R-(A'uB'), A = A'uC, B = B'uC.

Checked here (all numbers printed):
  (c1) A'=B'=empty              =>  lambda(a,b) = 1/2            [case 1]
  (c2) |Min(A')|=|Min(B')|=1, Q-a and Q-b both towers
                                =>  Q = (2-chain u 2-chain) (+) S and lambda(a,b)=1/2
  (c3) |Min(R)| >= 2 counts by case (A'B' / A' / B' / none)
  (c4) |Min(R)| >= 2 and Q naive-tight: must be 0 (K6 witness-free)
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter

LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"


def prep(Rrows):
    m = len(Rrows); size = 1 << m; full = size - 1
    up = tl.up_masks(Rrows)
    ordD = [0] * size; ordU = [0] * size
    IDP = [0]; IDQ = [0]
    isdown = bytearray(size); isdown[0] = 1
    for S in range(1, size):
        b = S & -S; i = b.bit_length() - 1; prev = S ^ b
        od = ordD[prev] | Rrows[i]; ordD[S] = od
        if od & (full ^ S) == 0:
            IDP.append(S); isdown[S] = 1
        ou = ordU[prev] | up[i]; ordU[S] = ou
        if ou & (full ^ S) == 0:
            IDQ.append(S)
    P = [0] * size; P[0] = 1
    for I in IDP[1:]:
        t = 0; s = I
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if up[i] & I == 0:
                t += P[I ^ b]
        P[I] = t
    F = [0] * size; F[0] = 1
    for U in IDQ[1:]:
        t = 0; s = U
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if Rrows[i] & U == 0:
                t += F[U ^ b]
        F[U] = t
    w = [0] * size
    for J in IDP:
        w[J] = P[J] * F[full ^ J]
    mu = w[:]
    for i in range(m):
        bit = 1 << i
        for S in range(size):
            if S & bit:
                mu[S] += mu[S ^ bit]
    return isdown, mu, P[full]


def build_Q(Rrows, m, Ap, Bp, full):
    Cc = full ^ (Ap | Bp)
    A = Ap | Cc; B = Bp | Cc
    rows = [0, 0]
    rows += [((Rrows[k] << 2) | (1 if (A >> k) & 1 else 0) | (2 if (B >> k) & 1 else 0))
             for k in range(m)]
    return rows


def induced(rows, keep):
    out = []
    for v in keep:
        r = 0
        for t, u in enumerate(keep):
            if rows[v] >> u & 1:
                r |= 1 << t
        out.append(r)
    return out


def run(N=8):
    st = Counter(); ex = []
    for n in range(3, N + 1):
        m = n - 2
        for Rrows in tl.read_bin(LVL.format(m), m):
            isdown, mu, e = prep(Rrows)
            if not e:
                continue
            size = 1 << m; full = size - 1
            mnR = [i for i in range(m) if Rrows[i] == 0]
            downs = [D for D in range(size) if isdown[D]]
            for Ap in downs:
                comp = full ^ Ap
                Bp = comp
                while True:
                    if isdown[Bp] and Ap <= Bp:
                        Q = build_Q(Rrows, m, Ap, Bp, full)
                        cq = tl.classify(Q)
                        nmin = len(tl.minmax(Q)[0])
                        if len(mnR) >= 2:
                            st["minR2"] += 1
                            st["minR2_" + ("AB" if (Ap and Bp) else
                                           ("A" if Ap else ("B" if Bp else "none")))] += 1
                            if cq["naive"]:
                                st["minR2_NAIVE_Q"] += 1
                                print("K6 FAIL", n, tuple(Rrows), Ap, Bp)
                        if not Ap and not Bp:
                            st["case1"] += 1
                            if Fraction(cq["N"][0][1], cq["T"]) == Fraction(1, 2):
                                st["case1_half"] += 1
                        if Ap and Bp:
                            m1 = [x for x in mnR if Ap >> x & 1]
                            m2 = [x for x in mnR if Bp >> x & 1]
                            if len(m1) == 1 and len(m2) == 1:
                                st["caseC"] += 1
                                twa, _ = tl.is_tower(induced(Q, [v for v in range(1, n)]))
                                twb, _ = tl.is_tower(induced(Q, [0] + list(range(2, n))))
                                if twa and twb:
                                    st["caseC_both_towers"] += 1
                                    lam = Fraction(cq["N"][0][1], cq["T"])
                                    ok = (lam == Fraction(1, 2))
                                    st["caseC_half"] += ok
                                    st["caseC_not_half"] += (not ok)
                                    # structure check: is {a,b,m1',m2'} a 2-chain u 2-chain
                                    # below everything else?  (a<m1', b<m2' only)
                                    a_, b_ = 0, 1
                                    mm1 = 2 + m1[0]; mm2 = 2 + m2[0]
                                    rest = [v for v in range(n) if v not in (a_, b_, mm1, mm2)]
                                    stru = True
                                    for v in rest:
                                        for w in (a_, b_, mm1, mm2):
                                            if not (Q[v] >> w & 1):
                                                stru = False
                                    for (u, v) in [(a_, b_), (a_, mm2), (b_, mm1), (mm1, mm2)]:
                                        if (Q[u] >> v & 1) or (Q[v] >> u & 1):
                                            stru = False
                                    if not (Q[mm1] >> a_ & 1) or not (Q[mm2] >> b_ & 1):
                                        stru = False
                                    st["caseC_structure"] += stru
                                    if len(ex) < 6:
                                        ex.append((n, tuple(Rrows), Ap, Bp, str(lam),
                                                   cq["naive"], len(cq["interior"]), stru))
                    if Bp == 0:
                        break
                    Bp = (Bp - 1) & comp
        print(f"n={n}: {dict(st)}", flush=True)
    print("\nFINAL", dict(st))
    for e in ex:
        print("  caseC example:", e)


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
