"""Two verifications for the reduction.

(1) W-A' (the tower wash-out with two minima, PROVED in the memo):
    P = V3 (+) R'' a tower with exactly two minima; C an up-set of P with
    C n Min(P) = empty; Q = P + z below C.  Then Q has an interior pair.
    Enumerated over all towers P with |P| <= NP.

(2) K6 case facts, over all two-minima Q of order <= N (normal form (R,A',B')):
      case 1 = (A'=B'=empty)   -> lambda(a,b) = 1/2
      case C = (|Min(A')|=1 and |Min(B')|=1 and Q-a, Q-b both towers)
             -> Q = (2-chain u 2-chain) (+) S and lambda(a,b) = 1/2
      also: the 1+2+4+8 chain witness for the quadruple (15 elements).

Runs everything through tl.py.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter
from itertools import product

LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"


# ---------- tower construction ----------
def tower_rows(comps):
    """rows of the tower with block sizes comps (each 1 or 3); block 3 = V3
    with elements (iso, chain bottom, chain top) = (p, q<r)."""
    rows = []
    for b in comps:
        base = len(rows)
        if b == 1:
            rows.append(0)
        else:
            rows.append(0)                       # isolated
            rows.append(0)                       # chain bottom
            rows.append((1 << (base + 1)) | (1 << base))  # chain top above both? no!
    return rows


def tower_rows2(comps):
    """Correct V3 block: elements iso=base, bot=base+1, top=base+2 with bot<top only."""
    rows = []
    for b in comps:
        base = len(rows)
        if b == 1:
            rows.append(0)
        else:
            rows.append(0)                                  # iso
            rows.append(0)                                  # bottom
            rows.append(1 << (base + 1))                    # top above bottom only
    return rows


def rel_closure(rows):
    """add the ordinal-sum relations: every element of an earlier block below
    every element of a later block."""
    n = len(rows)
    sizes = []
    i = 0
    # recover block structure: V3 blocks are consecutive triples (iso,bot,top)
    # we pass block sizes explicitly instead; see build_tower()
    return rows


def build_tower(comps):
    """rows of the ordinal sum of blocks (each 1 or 3)."""
    n = sum(comps)
    rows = [0] * n
    off = 0
    blocks = []
    for b in comps:
        blocks.append((off, b))
        off += b
    for (o, b) in blocks:
        if b == 1:
            rows[o] = 0
        else:
            rows[o] = 0
            rows[o + 1] = 0
            rows[o + 2] = 1 << (o + 1)
    # ordinal sum: all earlier blocks below all later blocks
    cum = 0
    mask = 0
    for (o, b) in blocks:
        for j in range(o, o + b):
            rows[j] |= mask
        for j in range(o, o + b):
            mask |= 1 << j
    return rows


def upsets(rows):
    n = len(rows)
    size = 1 << n; full = size - 1
    up = tl.up_masks(rows)
    ordU = [0] * size
    out = []
    for S in range(size):
        if S:
            b = S & -S; i = b.bit_length() - 1
            ordU[S] = ordU[S ^ b] | up[i]
        if ordU[S] & (full ^ S) == 0:
            out.append(S)
    return out


def insert_below(rows, C, n):
    q = list(rows) + [0]
    for j in range(n):
        if C >> j & 1:
            q[j] |= 1 << n
    return q


def compositions(m):
    """all compositions of m into parts 1 and 3"""
    if m == 0:
        yield ()
        return
    if m >= 1:
        for c in compositions(m - 1):
            yield (1,) + c
    if m >= 3:
        for c in compositions(m - 3):
            yield (3,) + c


def check_wa(NP=12):
    stat = Counter(); bad = []
    for m in range(3, NP + 1):
        for comps in compositions(m):
            if comps[0] != 3:
                continue                      # needs exactly two minima
            P = build_tower(comps)
            mn = [i for i in range(m) if P[i] == 0]
            assert len(mn) == 2, (comps, mn)
            c = tl.classify(P)
            assert c["naive"], ("tower not naive", comps)
            for C in upsets(P):
                if C & ((1 << mn[0]) | (1 << mn[1])):
                    continue                  # C must avoid Min(P)
                Q = insert_below(P, C, m)
                cq = tl.classify(Q)
                stat["pairs"] += 1
                if not cq["interior"]:
                    stat["NO_INTERIOR"] += 1
                    if len(bad) < 10:
                        bad.append((comps, C))
    print("W-A' check: pairs =", stat["pairs"], " with NO interior pair =", stat["NO_INTERIOR"])
    print("  counterexamples:", bad)


def min_of(rows, keep):
    """minimal elements of the induced subposet on `keep` (index list)."""
    out = []
    for v in keep:
        if all(not (rows[v] >> u & 1) for u in keep if u != v):
            out.append(v)
    return out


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


def check_k6(N=8):
    stat = Counter(); ex = []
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
                        E = mu[Ap] + mu[Bp]
                        if not Ap and not Bp:
                            stat["case1"] += 1
                            cq = tl.classify(build_Q(Rrows, m, Ap, Bp, full))
                            lam = Fraction(cq["N"][0][1], cq["T"])
                            if lam == Fraction(1, 2):
                                stat["case1_half"] += 1
                        if Ap and Bp:
                            m1 = [x for x in mnR if Ap >> x & 1]
                            m2 = [x for x in mnR if Bp >> x & 1]
                            if len(m1) == 1 and len(m2) == 1:
                                stat["caseC"] += 1
                                Q = build_Q(Rrows, m, Ap, Bp, full)
                                twa, _ = tl.is_tower(Q[2:])   # Q - a  (a = index 0)
                                twb, _ = tl.is_tower([r >> 1 & ~1 | (r & 1) for r in Q[2:]])
                                # careful rebuild below
                                Qa = [0] * (n - 1)
                                keep = [v for v in range(1, n)]
                                Qa = []
                                for v in keep:
                                    r = 0
                                    for t, u in enumerate(keep):
                                        if Q[v] >> u & 1:
                                            r |= 1 << t
                                    Qa.append(r)
                                twa, _ = tl.is_tower(Qa)
                                keep = [0] + list(range(2, n))
                                Qb = []
                                for v in keep:
                                    r = 0
                                    for t, u in enumerate(keep):
                                        if Q[v] >> u & 1:
                                            r |= 1 << t
                                    Qb.append(r)
                                twb, _ = tl.is_tower(Qb)
                                if twa and twb:
                                    stat["caseC_both_towers"] += 1
                                    cq = tl.classify(Q)
                                    lam = Fraction(cq["N"][0][1], cq["T"])
                                    if lam == Fraction(1, 2):
                                        stat["caseC_half"] += 1
                                    # structure: is Q = (2-chain u 2-chain) (+) S ?
                                    if len(ex) < 8:
                                        ex.append((n, tuple(Rrows), Ap, Bp, str(lam),
                                                   cq["naive"], len(cq["interior"])))
                    if Bp == 0:
                        break
                    Bp = (Bp - 1) & comp
    print("K6 case facts:", dict(stat))
    for e in ex:
        print("   caseC example:", e)


def chain_witness():
    """disjoint union of chains 1,2,4,8: 4 minima, all six minimum-pairs extreme."""
    lens = [1, 2, 4, 8]
    rows = []
    off = 0
    for L in lens:
        for i in range(L):
            rows.append(((1 << i) - 1) << off)     # chain: i-th above the previous
        off += L
    n = len(rows)
    mn = [i for i in range(n) if rows[i] == 0]
    E, N = tl.pair_counts(rows)
    print(f"\nchain witness 1+2+4+8: n={n} minima={mn} e={E}")
    for a, b in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]:
        print(f"   lambda(min{a},min{b}) = {Fraction(N[mn[a]][mn[b]], E)}")
    c = tl.classify(rows)
    print("   naive?", c["naive"], " #interior pairs:", len(c["interior"]), " b =",
          max((min(v, 1 - v) for (_, _, v, T) in
               [(0, 0, Fraction(x, T), T) for (_, _, x, T) in c["interior"]]), default=None))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "wa":
        check_wa(int(sys.argv[2]) if len(sys.argv) > 2 else 12)
    elif len(sys.argv) > 1 and sys.argv[1] == "k6":
        check_k6(int(sys.argv[2]) if len(sys.argv) > 2 else 8)
    else:
        chain_witness()
