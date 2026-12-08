"""K6 probe: naive-tight two-minima Q => |Min(R)| = 1.

Enumeration is the proved (R, A', B') normal form: A' = A\\B and B' = B\\A are
DISJOINT DOWN-SETS of R, C = R-(A'uB'), A = A'uC, B = B'uC; conversely every
pair of disjoint down-sets gives a two-minima poset Q.  So running over the
level bin lvl{m}.bin for R covers every two-minima Q of order m+2 up to
isomorphism (with the same orbit over-count as bi_scan.py).

For each instance we record:
  * |Min(R)| and the membership of Min(R) in A', B', C,
  * lambda(a,b) = mu(A')/E,
  * the exact lambda of every pair with at least one endpoint in Min(R),
  * candidate lemmas:
      K6a: A',B' both non-empty  =>  lambda(m1,m2) is interior for
           m1 in Min(A'), m2 in Min(B')   (tested for every such pair)
      K6b: |Min(R)|>=2 => Q has an interior pair (the verified B-I fact)
      K6c: in the case B'=empty (B subset A), which pairs are interior
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter, defaultdict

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


def run(nmax=8):
    stat = Counter()
    k6a_bad = []
    examples = defaultdict(list)
    for n in range(3, nmax + 1):
        m = n - 2
        Rs = tl.read_bin(LVL.format(m), m)
        for Rrows in Rs:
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
                        stat["pairs"] += 1
                        MA = mu[Ap]; MB = mu[Bp]
                        E = MA + MB
                        if Ap and Bp:
                            stat["both_nonempty"] += 1
                        if len(mnR) >= 2:
                            stat["minR_ge2"] += 1
                            stat["minR_ge2_%s" % ("AB" if (Ap and Bp) else ("A" if Ap else ("B" if Bp else "none")))] += 1
                            Q = build_Q(Rrows, m, Ap, Bp, full)
                            cQ = tl.classify(Q)
                            if not cQ["interior"]:
                                stat["NO_INTERIOR_Q"] += 1
                                print("NO INTERIOR", n, Rrows, Ap, Bp)
                            # membership of Min(R)
                            if Ap and Bp:
                                k = 0
                                for m1 in mnR:
                                    if not (Ap >> m1 & 1):
                                        continue
                                    for m2 in mnR:
                                        if not (Bp >> m2 & 1):
                                            continue
                                        k += 1
                                        v = Fraction(cQ["N"][2 + m1][2 + m2], cQ["T"])
                                        lam = min(v, 1 - v)
                                        stat["k6a_pairs"] += 1
                                        if lam > Fraction(1, 3):
                                            stat["k6a_interior"] += 1
                                        else:
                                            stat["k6a_extreme"] += 1
                                            if len(k6a_bad) < 6:
                                                k6a_bad.append((n, tuple(Rrows), Ap, Bp, m1, m2, str(v)))
                                stat["k6a_instances"] += 1
                        if len(examples[min(n, 8)]) < 3 and len(mnR) >= 2 and Ap and Bp:
                            Q = build_Q(Rrows, m, Ap, Bp, full)
                            cQ = tl.classify(Q)
                            examples[min(n, 8)].append((tuple(Rrows), Ap, Bp, len(cQ["interior"]),
                                                        str(Fraction(MA, E))))
                    if Bp == 0:
                        break
                    Bp = (Bp - 1) & comp
    print(dict(stat))
    print("\nK6a extreme counterexamples (lambda(m1,m2) not interior):")
    for x in k6a_bad:
        print("  ", x)
    for n in sorted(examples):
        print(f"--- n={n} examples (Min(R)>=2, both A',B' non-empty) ---")
        for ex in examples[n]:
            print("   R=%s Ap=%s Bp=%s  #interiorQ=%s  lam(a,b)=%s" % ex)


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
