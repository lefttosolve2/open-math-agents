"""B-I exhaustive scan:  every poset Q with exactly two minimal elements,
orders 3..10, checked for the implication

    R = Q - {a,b} has a pair strictly inside (1/3,2/3)  =>  Q has such a pair.

Encoding (proved in the memo): every two-minima Q is uniquely described by its
R = Q-{a,b} together with the pair of DOWN-sets  A' = up(a)-up(b), B' = up(b)-up(a)
of R (they are disjoint), with C = R-(A' u B'), A = A' u C, B = B' u C.
Conversely every pair of disjoint down-sets gives such a Q.  So the scan is exhaust-
ive over all |Min|=2 posets of order n when run over the level bin lvl{n-2}.bin.

Exact star-pair formulas (mu[D] = sum_{J ideal, J <= D} e(J)e(R-J)):
    E = mu[A'] + mu[B'],     lambda(a,b) = mu[A']/E,
    lambda(r,a) = (mu[B']-mu[B'-r])/E   (r in B'),
    lambda(r,b) = (mu[A']-mu[A'-r])/E   (r in A').
mu is a zeta (subset-sum) transform, so all star pairs are O(1) lookups.

Gates: |Min|=2 totals 2,7,27,134,814,6258,60877 at n<=9 and naive-tight two-minima
counts 1,1,1,2,3,4,6 (9 at n=10).
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter

BASE = r"C:\Users\user\shop4\data\tower-lemma-1206"
LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"

def load(m):
    return tl.read_bin(LVL.format(m), m)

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

def scan(n, validate=False):
    m = n - 2
    Rs = load(m)
    stat = Counter()
    t0 = time.time()
    for ri, Rrows in enumerate(Rs):
        if ri % 1500 == 0:
            print(f"  [n={n}] R {ri}/{len(Rs)}  pairs={stat['pairs']}  full={stat['full_checked']}"
                  f"  naive={stat['naive_two_min']}  {time.time()-t0:.0f}s", flush=True)
        isdown, mu, e = prep(Rrows)
        if not e:
            continue
        size = 1 << m; full = size - 1
        downs = [D for D in range(size) if isdown[D]]
        for Ap in downs:
            comp = full ^ Ap
            Bp = comp
            while True:
                if isdown[Bp] and Ap <= Bp:
                    stat["pairs"] += 1
                    MA = mu[Ap]; MB = mu[Bp]
                    E = MA + MB
                    star = False
                    if 3 * MA > E and 3 * MA < 2 * E:
                        star = True
                    elif 3 * MB > E and 3 * MB < 2 * E:
                        star = True
                    else:
                        s = Bp
                        while s:
                            b = s & -s; s ^= b
                            nu = MB - mu[Bp ^ b]
                            if 3 * nu > E and 3 * nu < 2 * E:
                                star = True; break
                        if not star:
                            s = Ap
                            while s:
                                b = s & -s; s ^= b
                                nu = MA - mu[Ap ^ b]
                                if 3 * nu > E and 3 * nu < 2 * E:
                                    star = True; break
                    Q = build_Q(Rrows, m, Ap, Bp, full)
                    if star:
                        stat["star_pruned"] += 1
                    else:
                        # no interior star pair: any interior pair of Q must lie inside R
                        cQ = tl.classify(Q)
                        if cQ["T"] != E:
                            stat["E_MISMATCH"] += 1
                        stat["full_checked"] += 1
                        if cQ["naive"]:
                            stat["naive_two_min"] += 1
                        if not cQ["interior"]:
                            cR = tl.classify(Rrows)
                            stat["NO_INTERIOR_Q"] += 1
                            if cR["interior"]:
                                stat["COUNTEREXAMPLE"] += 1
                                print("COUNTEREXAMPLE", n, tuple(Rrows), Ap, Bp, list(Q))
                            else:
                                stat["R_also_naive"] += 1
                    if validate:
                        cQ = tl.classify(Q)
                        cR = tl.classify(Rrows)
                        if cR["interior"] and not cQ["interior"]:
                            stat["VALIDATE_FAIL"] += 1
                        if star and not cQ["interior"]:
                            stat["STAR_FALSE_POSITIVE"] += 1
                            print("STAR FALSE POSITIVE", n, tuple(Rrows), Ap, Bp, list(Q))
                if Bp == 0:
                    break
                Bp = (Bp - 1) & comp
    stat["Rs"] = len(Rs)
    stat["sec"] = round(time.time() - t0, 1)
    print(f"n={n}: {dict(stat)}", flush=True)
    return stat

if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "scan":
        out = {}
        for n in range(3, int(args[1]) + 1):
            out[n] = dict(scan(n))
        json.dump(out, open(BASE + r"\bi-scan.json", "w"), default=str)
        print("\nSUMMARY")
        for n in sorted(out):
            s = out[n]
            print(f"  n={n:2d}: |Min|=2 pairs={s.get('pairs',0):>9}  naive={s.get('naive_two_min',0):>4}"
                  f"  star_pruned={s.get('star_pruned',0):>8}  full={s.get('full_checked',0):>8}"
                  f"  COUNTEREX={s.get('COUNTEREXAMPLE',0)}  starFP={s.get('STAR_FALSE_POSITIVE',0)}"
                  f"  {s.get('sec')}s")
    else:
        n = int(args[0]) if args else 7
        scan(n, validate=True)
