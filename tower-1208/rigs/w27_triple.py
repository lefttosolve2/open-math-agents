"""Desk EXIT triple-check (20261208) -- w27_triple.py

FULLY INDEPENDENT enumeration: linear extensions by BRUTE FORCE over permutations,
e(.) by brute force, exit times read directly off the permutations.  No mask DP,
no firstpos, no chain recursion, over every C1 |D|=3 antichain window at |P|<=7.

  T1  brute exit-time multiset  ==  rig M (w18.firstpos)
  T2  CUT FORMULA with brute e(.)  ==  rig M          (independent of dp_all)
  T3  sum_L G = 0 ; sum_L dk = kappa_a - kappa_b
  T4  class law: xyx -> 4M(1,2,1)=6M(2,1,2) ; yzz -> 6M(1,2,2)=4M(2,1,1) ;
                   xyz -> M(t) = M(swap t) ;  twins -> G = 0 pointwise
  T5  two-route: e(p-1/2)+A_c(q-1/2) == sum(T)/2 , and sum(T) = sum(dk)+sum(G),
      with p,q from BRUTE pair counts on P and on P\\c
Usage: python w27_triple.py [NMAX]
"""
import sys, os, time, itertools
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w27_measure as W27
import w27_derive as Y


def brute_le(rows):
    n = len(rows)
    out = []
    for perm in itertools.permutations(range(n)):
        pos = [0] * n
        for k, v in enumerate(perm):
            pos[v] = k
        ok = True
        for i in range(n):
            r = rows[i]
            while r:
                b = r & -r
                j = b.bit_length() - 1
                r ^= b
                if pos[i] < pos[j]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            out.append(perm)
    return out


def brute_e(rows):
    return len(brute_le(rows))


def brute_pairs(rows):
    n = len(rows)
    N = [[0] * n for _ in range(n)]
    les = brute_le(rows)
    for perm in les:
        pos = [0] * n
        for k, v in enumerate(perm):
            pos[v] = k
        for i in range(n):
            for j in range(n):
                if i != j and pos[i] < pos[j]:
                    N[i][j] += 1
    return len(les), N


def strip_local(rows, killmask):
    n = len(rows)
    kept = [i for i in range(n) if not (killmask >> i & 1)]
    idx = {v: k for k, v in enumerate(kept)}
    out = []
    for i in kept:
        m = 0
        r = rows[i]
        while r:
            b = r & -r
            j = b.bit_length() - 1
            r ^= b
            if j in idx:
                m |= 1 << idx[j]
        out.append(m)
    return tuple(out), kept


def c1_windows(n):
    for rows in w18.read_bin(n):
        e, idl, up = w18.dp_all(rows)
        full = (1 << n) - 1
        for C in w18.upsets(rows, up):
            if C == 0:
                continue
            D = full ^ C
            if bin(D).count("1") != 3 or not w18.antichain(rows, D):
                continue
            x, A, E, cc, eP = w18.masses3(rows, C, e)
            kap = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
            if eP != 2 * sum(E) + 12 * cc:
                continue
            if not (kap[0] == kap[1] == kap[2]):
                continue
            yield rows, C, x, A, E, cc, eP


def chain_total(Crows, Ws, ts, nC):
    """CUT FORMULA evaluated with BRUTE e(); independent recursion"""
    act = [k for k in range(3) if ts[k] < nC]
    r = max([ts[k] + 1 for k in act], default=0)
    total = 0

    def rec(S, depth):
        nonlocal total
        if depth == r:
            rem = ((1 << nC) - 1) ^ S
            if all(not (rem & ~Ws[k]) for k in range(3) if k not in act):
                sub, _ = strip_local(Crows, S)
                total += brute_e(sub) if sub else 1
            return
        j = depth + 1
        for y in range(nC):
            if (S >> y) & 1:
                continue
            if Crows[y] & (((1 << nC) - 1) ^ S):
                continue                                  # not minimal in C\\S
            ok = True
            for k in range(3):
                inW = (Ws[k] >> y) & 1
                if k in act:
                    if ts[k] >= j and not inW:
                        ok = False
                        break
                    if ts[k] == j - 1 and inW:
                        ok = False
                        break
                elif not inW:
                    ok = False
                    break
            if ok:
                rec(S | (1 << y), depth + 1)

    rec(0, 0)
    return total


def main(NMAX=7):
    t0 = time.time()
    tot = 0
    bad = Counter()
    law = Counter()
    for n in range(4, NMAX + 1):
        for (rows, C, x, A, E, cc, eP) in c1_windows(n):
            tot += 1
            a, b, c3 = x
            nC = n - 3
            Crows, kept = strip_local(rows, (1 << a) | (1 << b) | (1 << c3))
            iC = {v: k for k, v in enumerate(kept)}
            up = w18.up_masks(rows)
            Us = [w18.remap(up[t] & C, iC) for t in (a, b, c3)]
            Ws = [((1 << nC) - 1) ^ u for u in Us]

            # ---- T1: brute exit times
            Mbr = Counter()
            for perm in brute_le(Crows):
                trip = []
                for k in range(3):
                    t = nC
                    for i, v in enumerate(perm):
                        if not ((Ws[k] >> v) & 1):
                            t = i
                            break
                    trip.append(t)
                Mbr[tuple(trip)] += 1
            Mrig = Counter(w18.firstpos(Crows, Us))
            if Mbr != Mrig:
                bad["T1"] += 1
                print("T1 FAIL n=%d C=%d %s vs %s" % (n, C, dict(Mbr), dict(Mrig)))

            # ---- T2: CUT FORMULA with brute e
            for t in Mbr:
                ct = chain_total(Crows, Ws, list(t), nC)
                if ct != Mbr[t]:
                    bad["T2"] += 1
                    print("T2 FAIL n=%d C=%d t=%s chain=%d brute=%d"
                          % (n, C, t, ct, Mbr[t]))

            # ---- T3
            kap = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
            if sum(W27.G(*t) for t in Mbr.elements()) != 0:
                bad["T3-sumG"] += 1
            if sum(Y.dk(*t) * c for t, c in Mbr.items()) != kap[0] - kap[1]:
                bad["T3-sumdk"] += 1

            # ---- T4 class law
            cls = W27.cls_of(Us)
            if cls == "xyx":
                ok = 4 * Mbr[(1, 2, 1)] == 6 * Mbr[(2, 1, 2)]
                law[("xyx", "3:2" if ok else "FAIL")] += 1
            elif cls == "yzz":
                ok = 6 * Mbr[(1, 2, 2)] == 4 * Mbr[(2, 1, 1)]
                law[("yzz", "2:3" if ok else "FAIL")] += 1
            elif cls == "xyz":
                ok = all(c == Mbr.get((t[1], t[0], t[2]), 0)
                         for t, c in Mbr.items() if W27.G(*t))
                law[("xyz", "1:1" if ok else "FAIL")] += 1
            else:
                ok = all(W27.G(*t) == 0 for t in Mbr)
                law[(cls, "carrier-free" if ok else "FAIL")] += 1

            # ---- T5 two-route with brute pair counts
            ePb, NP = brute_pairs(rows)
            Pc, i2 = strip_local(rows, 1 << c3)
            Ecb, Nc = brute_pairs(Pc)
            p = Fraction(NP[a][b], ePb)
            q = Fraction(Nc[i2[a]][i2[b]], Ecb)
            lhs = ePb * (p - Fraction(1, 2)) + Ecb * (q - Fraction(1, 2))
            sT = sum(W27.T(*t) for t in Mbr.elements())
            sG = sum(W27.G(*t) for t in Mbr.elements())
            if ePb != eP:
                bad["T5-e"] += 1
            if Ecb != A[2]:
                bad["T5-A_c"] += 1
            if lhs != Fraction(sT, 2):
                bad["T5-two-route-T"] += 1
            if sG + (kap[0] - kap[1]) != sT:
                bad["T5-T=dk+G"] += 1
    print("T-faces over C1 windows |P|<=%d: %d windows ; failures %s" % (NMAX, tot, dict(bad)))
    print("class law tally: %s" % dict(sorted((str(k), v) for k, v in law.items())))
    print("(%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
