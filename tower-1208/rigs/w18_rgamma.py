"""Desk RGAMMA (20261207) -- residue R-gamma of desk G's TOWER-GAMMA-20261207.

R-gamma:  D = {a,b,c} a 3-antichain WINDOW (D an ideal of P, C = P\D a nonempty
up-set, Q = P + z with z < C, z perp D) with sigma(a)=sigma(b)=sigma(c)=2/3
(equivalently C1: e = 2E+12c and kappa_a=kappa_b=kappa_c, kappa_x := A_x-2E_yz)
=> every pair inside D sits at 1/2 in Q.

OWN CODE.  Primitives written from scratch here and validated (F0) against
brute-force permutation enumeration before anything else is printed.

FACES
  F0  brute force (all permutations) vs subset DP: e, e(S), N[x][y]  all posets n<=6
  F1  census |P| <= NMAX: |D|=3 antichain windows, C1 windows, D-pair values
  F2  balance identity, all |D|=3 antichain windows:
        mu*lam_Q(a,b) - mu/2 = e*(p-1/2) + A_c*(q-1/2) + (kappa_a-kappa_b)/2
  F3  firstpos triple (alpha,beta,gamma): Lemma Z3 sums and the antisymmetric part
        D_ab = sum_L (gamma+1)(min(alpha,beta)+1)(beta-alpha)
  F4  the triple multiset at C1 windows: swap symmetry / S3 / twins
  F5  the one-floor-element face
  F6  obstruction: integer multisets of triples satisfying the FULL counting
      system of Lemma Z3 + C1, sorted by whether the balance holds
  F7  |D| = 4..7 antichain windows: quantized / all-2/3 / D-pair at 1/2
Usage: python w18_rgamma.py [NMAX] [FACE]
"""
import sys, os, struct, time
from fractions import Fraction
from itertools import permutations

BIN = r"C:\Users\user\shop4\data\fence-1206\lvl%d.bin"
ONE3 = Fraction(1, 3)
TWO3 = Fraction(2, 3)
GRID = {Fraction(0), ONE3, TWO3, Fraction(1)}


# ------------------------------------------------------------------ poset prims
def read_bin(n):
    path = BIN % n
    if not os.path.exists(path):
        return []
    rec = 2 * n
    data = open(path, "rb").read()
    assert len(data) % rec == 0
    return [tuple(struct.unpack("<%dH" % n, data[o:o + rec]))
            for o in range(0, len(data), rec)]


def up_masks(rows):
    n = len(rows)
    up = [0] * n
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            up[b.bit_length() - 1] |= 1 << i
            r ^= b
    return up


def dp_all(rows):
    """e[S] for EVERY subset S (e of the induced subposet), the ideals, up-masks.
       Recursion e[S] = sum_{i minimal in S} e[S\\i]  (first element of an ext.)."""
    n = len(rows)
    full = (1 << n) - 1
    up = up_masks(rows)
    e = [0] * (1 << n)
    e[0] = 1
    idl = [0]
    for S in range(1, 1 << n):
        t = 0
        m = S
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & S == 0:          # i minimal in S
                t += e[S ^ b]
        e[S] = t
        ok = True
        m = S
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & ~S & full:       # a predecessor of i outside S
                ok = False
                break
        if ok:
            idl.append(S)
    return e, idl, up


def pair_counts(rows, e=None, idl=None, up=None):
    """(e_full, N) with N[x][y] = #LE with x before y, at the unique position of y."""
    n = len(rows)
    full = (1 << n) - 1
    if e is None:
        e, idl, up = dp_all(rows)
    N = [[0] * n for _ in range(n)]
    for J in idl:
        G = e[full ^ J]
        if not G:
            continue
        m = J
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if up[i] & J:
                continue                   # i not maximal in J
            w = e[J ^ b] * G
            t = J ^ b
            while t:
                bb = t & -t
                x = bb.bit_length() - 1
                t ^= bb
                N[x][i] += w
    return e[full], N


def strip(rows, kill):
    n = len(rows)
    if isinstance(kill, int):
        kill = {i for i in range(n) if kill >> i & 1}
    kept = [i for i in range(n) if i not in kill]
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


def insert_below(rows, C):
    n = len(rows)
    q = list(rows)
    q.append(0)
    for i in range(n):
        if C >> i & 1:
            q[i] |= 1 << n
    return tuple(q)


def upsets(rows, up=None):
    n = len(rows)
    if up is None:
        up = up_masks(rows)
    out = []
    full = (1 << n) - 1
    for S in range(1 << n):
        ok = True
        m = S
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if up[i] & ~S & full:          # successor of i outside S: S not an up-set
                ok = False
                break
        if ok:
            out.append(S)
    return out


def antichain(rows, S):
    el = [i for i in range(len(rows)) if S >> i & 1]
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                return False
    return True


def brute(rows):
    n = len(rows)
    cnt = 0
    N = [[0] * n for _ in range(n)]
    for perm in permutations(range(n)):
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
                if pos[i] < pos[j]:        # j < i, but i placed first
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        cnt += 1
        for i in range(n):
            for j in range(n):
                if i != j and pos[i] < pos[j]:
                    N[i][j] += 1
    return cnt, N


def le_list(rows):
    """all linear extensions of a (small) poset, as tuples of element indices."""
    n = len(rows)
    full = (1 << n) - 1
    out = []
    L = []

    def rec(used):
        if used == full:
            out.append(tuple(L))
            return
        for i in range(n):
            if used >> i & 1:
                continue
            if rows[i] & ~used & full:
                continue
            L.append(i)
            rec(used | 1 << i)
            L.pop()

    rec(0)
    return out


def remap(U, iC):
    """re-index a P-mask into the index space of the surviving set"""
    out = 0
    while U:
        b = U & -U
        j = b.bit_length() - 1
        U ^= b
        if j in iC:
            out |= 1 << iC[j]
    return out


def firstpos(Crows, U_list):
    nC = len(Crows)
    m = (1 << nC) - 1
    keep = [U & m for U in U_list]
    out = []
    for L in le_list(Crows):
        t = []
        for U in keep:
            k = nC
            for i, v in enumerate(L):
                if U >> v & 1:
                    k = i
                    break
            t.append(k)
        out.append(tuple(t))
    return out


# ------------------------------------- interleaving counts of a minimal triple
_F3 = {}


def f3count(alpha, beta, gamma):
    """# shuffles of {a,b,c} into the gaps 0..alpha/beta/gamma of one extension L."""
    key = (alpha, beta, gamma)
    v = _F3.get(key)
    if v is not None:
        return v
    tot = 0
    for i in range(alpha + 1):
        for j in range(beta + 1):
            for k in range(gamma + 1):
                if i == j == k:
                    tot += 6
                elif i == j or i == k or j == k:
                    tot += 2
                else:
                    tot += 1
    _F3[key] = tot
    return tot


_D3 = {}


def d3count(alpha, beta, gamma):
    """N_P(a<b) - N_P(b<a) over ONE extension L with first positions (alpha,beta,gamma).
       a in gap i, b in gap j (i<j) -> c's gap k<=gamma contributes the within-gap
       orderings 2^{[k=i]+[k=j]}; summing k gives (gamma+1) + [i<=gamma] + [j<=gamma]."""
    key = (alpha, beta, gamma)
    v = _D3.get(key)
    if v is not None:
        return v

    def P(u, v_, g):
        t = 0
        for i in range(u + 1):
            for j in range(i + 1, v_ + 1):
                t += (g + 1) + (1 if i <= g else 0) + (1 if j <= g else 0)
        return t

    out = P(alpha, beta, gamma) - P(beta, alpha, gamma)
    _D3[key] = out
    return out


# ------------------------------------------------------------------- window data
def masses3(rows, C, e):
    """(x, A, E, c, eP) for D = P\C an antichain of size 3."""
    n = len(rows)
    full = (1 << n) - 1
    D = full ^ C
    x = [i for i in range(n) if D >> i & 1]
    a, b, c3 = x
    eP = e[full]
    A = [e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c3)]]
    E = [e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c3)],
         e[full ^ (1 << b) ^ (1 << c3)]]
    return x, A, E, e[C], eP


def sigmas(eP, A, E, mu):
    return [Fraction(eP + A[1] + A[2] + 2 * E[2], mu),
            Fraction(eP + A[0] + A[2] + 2 * E[1], mu),
            Fraction(eP + A[0] + A[1] + 2 * E[0], mu)]


def win_iter(n):
    for rows in read_bin(n):
        e, idl, up = dp_all(rows)
        full = (1 << n) - 1
        for C in upsets(rows, up):
            if C == 0:
                continue
            D = full ^ C
            if bin(D).count("1") != 3 or not antichain(rows, D):
                continue
            x, A, E, cc, eP = masses3(rows, C, e)
            mu = eP + sum(A) + 2 * sum(E) + 6 * cc
            yield rows, C, D, x, A, E, cc, eP, mu, e, idl, up


# ------------------------------------------------------------------- faces
def F0(NMAX=6):
    print("F0  brute force vs subset DP, all posets n <= %d" % NMAX)
    tot = bad = 0
    for n in range(1, NMAX + 1):
        for rows in read_bin(n):
            e_dp, idl, up = dp_all(rows)
            e_full, N_dp = pair_counts(rows, e_dp, idl, up)
            e_bf, N_bf = brute(rows)
            tot += 1
            if e_full != e_bf or N_dp != N_bf:
                bad += 1
                if bad < 4:
                    print("   MISMATCH n=%d rows=%s" % (n, rows))
    print("   posets %d, mismatches %d" % (tot, bad))
    # the interleaving primitives (firstpos / f3count) against BRUTE FORCE on
    # every |D|=3 antichain window at n <= 6
    bad2 = tot2 = 0
    for n in range(4, 7):
        for rows in read_bin(n):
            e_bf, N_bf = brute(rows)
            e, idl, up = dp_all(rows)
            full = (1 << n) - 1
            for C in upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3 or not antichain(rows, D):
                    continue
                x, A, E, cc, eP = masses3(rows, C, e)
                a, b, c3 = x
                Crows, kept = strip(rows, D)
                iC = {v: k for k, v in enumerate(kept)}
                Us = [remap(up[i] & C, iC) for i in x]
                tri = firstpos(Crows, Us)
                tot2 += 1
                if sum(f3count(*t) for t in tri) != e_bf:
                    bad2 += 1
                sD = sum(d3count(*t) for t in tri)
                if sD != N_bf[a][b] - N_bf[b][a]:
                    bad2 += 1
                sA = [sum((t[1] + 1) * (t[2] + 1) + min(t[1], t[2]) + 1 for t in tri),
                      sum((t[0] + 1) * (t[2] + 1) + min(t[0], t[2]) + 1 for t in tri),
                      sum((t[0] + 1) * (t[1] + 1) + min(t[0], t[1]) + 1 for t in tri)]
                if sA != A:
                    bad2 += 1
    print("   interleaving faces: %d windows, %d mismatches (e, D_ab, A sums)" % (tot2, bad2))
    return tot, bad


def F1(NMAX=8):
    print("F1  census: |D| = 3 antichain windows, |P| <= %d" % NMAX)
    t0 = time.time()
    tot = quant = c1 = pairhalf = pqhalf = 0
    badI2 = badI3 = badbal = a0bad = 0
    for n in range(1, NMAX + 1):
        w = 0
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in win_iter(n):
            a, b, c3 = x
            Q = insert_below(rows, C)
            EQ, NQ = pair_counts(Q)
            w += 1
            tot += 1
            if mu != EQ:
                badI2 += 1
            sg = sigmas(eP, A, E, mu)
            if any(sg[k] != Fraction(NQ[n][x[k]], EQ) for k in range(3)):
                badI2 += 1
            if any(s <= ONE3 for s in sg):
                a0bad += 1
            if all(s in GRID and s != 0 for s in sg):
                quant += 1
            if all(s == TWO3 for s in sg):
                c1 += 1
                ok = all(Fraction(NQ[x[i]][x[j]], EQ) == Fraction(1, 2)
                         for i in range(3) for j in range(3) if i != j)
                if ok:
                    pairhalf += 1
                else:
                    badbal += 1
                _, NP = pair_counts(rows, e, idl, up)
                p = Fraction(NP[a][b], eP)
                rc, kept = strip(rows, {c3})
                i2 = {v: k for k, v in enumerate(kept)}
                Ec, Nc = pair_counts(rc)
                q = Fraction(Nc[i2[a]][i2[b]], Ec)
                if p == Fraction(1, 2) and q == Fraction(1, 2):
                    pqhalf += 1
                lhs = mu * Fraction(NQ[a][b], EQ)
                rhs = eP * p + A[2] * q + A[0] + 2 * E[1] + E[0] + 3 * cc
                if lhs != rhs:
                    badI3 += 1
        print("   n=%d  windows %d" % (n, w))
    print("   TOTAL %d   quantized %d   all-2/3 (C1) %d" % (tot, quant, c1))
    print("   C1 with every D-pair at 1/2 : %d / %d   (failures %d)" % (pairhalf, c1, badbal))
    print("   C1 with p = q = 1/2          : %d / %d" % (pqhalf, c1))
    print("   A0-3 face: windows with a sigma <= 1/3 : %d" % a0bad)
    print("   identity mismatches: sigma %d, M3 %d" % (badI2, badI3))
    print("   (%.1f s)" % (time.time() - t0))
    return tot, quant, c1


def F2(NMAX=8):
    print("F2  balance identity  mu*lam - mu/2 = e(p-1/2)+A_c(q-1/2)+(kappa_a-kappa_b)/2")
    t0 = time.time()
    bad = tot = 0
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in win_iter(n):
            a, b, c3 = x
            Q = insert_below(rows, C)
            EQ, NQ = pair_counts(Q)
            _, NP = pair_counts(rows, e, idl, up)
            p = Fraction(NP[a][b], eP)
            rc, kept = strip(rows, {c3})
            i2 = {v: k for k, v in enumerate(kept)}
            Ec, Nc = pair_counts(rc)
            q = Fraction(Nc[i2[a]][i2[b]], Ec)
            k1 = A[0] - 2 * E[2]
            k2 = A[1] - 2 * E[1]
            lhs = mu * Fraction(NQ[a][b], EQ) - Fraction(mu, 2)
            rhs = (eP * (p - Fraction(1, 2)) + A[2] * (q - Fraction(1, 2))
                   + Fraction(k1 - k2, 2))
            tot += 1
            if lhs != rhs:
                bad += 1
                if bad < 4:
                    print("   MISMATCH rows=%s C=%d" % (rows, C))
    print("   windows %d, mismatches %d  (%.1f s)" % (tot, bad, time.time() - t0))
    return tot, bad


def F3face(NMAX=8):
    print("F3  firstpos triple: Lemma Z3 sums and the antisymmetric part")
    t0 = time.time()
    tot = 0
    badE = badA = badF = badD = badD2 = 0
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in win_iter(n):
            a, b, c3 = x
            Crows, kept = strip(rows, D)
            iC = {v: k for k, v in enumerate(kept)}
            Us = [remap(up[a] & C, iC), remap(up[b] & C, iC), remap(up[c3] & C, iC)]
            tri = firstpos(Crows, Us)
            tot += 1
            if len(tri) != cc:
                badE += 1
            sE = [sum(t[2] + 1 for t in tri), sum(t[1] + 1 for t in tri),
                  sum(t[0] + 1 for t in tri)]
            if sE != E:
                badE += 1
            sA = [sum((t[1] + 1) * (t[2] + 1) + min(t[1], t[2]) + 1 for t in tri),
                  sum((t[0] + 1) * (t[2] + 1) + min(t[0], t[2]) + 1 for t in tri),
                  sum((t[0] + 1) * (t[1] + 1) + min(t[0], t[1]) + 1 for t in tri)]
            if sA != A:
                badA += 1
            if sum(f3count(*t) for t in tri) != eP:
                badF += 1
            _, NP = pair_counts(rows, e, idl, up)
            sD = sum(d3count(*t) for t in tri)
            if sD != NP[a][b] - NP[b][a]:
                badD += 1
                if badD < 4:
                    print("   D MISMATCH rows=%s tri=%s sD=%d dp=%d"
                          % (rows, tri, sD, NP[a][b] - NP[b][a]))
            rc, kept2 = strip(rows, {c3})
            i2 = {v: k for k, v in enumerate(kept2)}
            _, Nc = pair_counts(rc)
            sD2 = sum((min(t[0], t[1]) + 1) * (t[1] - t[0]) for t in tri)
            if sD2 != Nc[i2[a]][i2[b]] - Nc[i2[b]][i2[a]]:
                badD2 += 1
    print("   windows %d   mismatches: |LE(C)|+E %d, A %d, e %d, D_ab(k=3) %d, D_ab(k=2) %d"
          % (tot, badE, badA, badF, badD, badD2))
    print("   (%.1f s)" % (time.time() - t0))
    return tot


def F4(NMAX=8):
    print("F4  the triple multiset at C1 windows: swap symmetry, S3, twins")
    t0 = time.time()
    c1 = tw = sw = s3 = 0
    nonswap = []
    nos3 = []
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in win_iter(n):
            sg = sigmas(eP, A, E, mu)
            if not all(s == TWO3 for s in sg):
                continue
            c1 += 1
            a, b, c3 = x
            Crows, kept = strip(rows, D)
            iC = {v: k for k, v in enumerate(kept)}
            Us = [remap(up[a] & C, iC), remap(up[b] & C, iC), remap(up[c3] & C, iC)]
            tri = firstpos(Crows, Us)
            if Us[0] == Us[1]:
                tw += 1
            ms = {}
            for t in tri:
                ms[t] = ms.get(t, 0) + 1
            mp = {}
            for t in tri:
                u = (t[1], t[0], t[2])
                mp[u] = mp.get(u, 0) + 1
            if mp == ms:
                sw += 1
            else:
                nonswap.append((n, rows, C, "(" + ",".join(str(u) for u in Us) + ")", tri))
            inv = True
            for pm in permutations((0, 1, 2)):
                mq = {}
                for t in tri:
                    u = tuple(t[i] for i in pm)
                    mq[u] = mq.get(u, 0) + 1
                if mq != ms:
                    inv = False
                    break
            if inv:
                s3 += 1
            else:
                nos3.append((n, rows, C, Us, tri))
    print("   C1 windows %d   twins %d   (a,b)-swap-symmetric %d   S3-invariant %d"
          % (c1, tw, sw, s3))
    for r in nonswap[:4]:
        print("   non-swap: n=%d rows=%s C=%d U=%s tri=%s" % (r[0], r[1], r[2], r[3], r[4]))
    print("   non-S3 examples: %d" % len(nos3))
    for r in nos3[:3]:
        print("      n=%d rows=%s C=%d U=%s tri=%s" % r)
    print("   (%.1f s)" % (time.time() - t0))


def F5(NMAX=8):
    print("F5  one floor element: A0-3 at the peel")
    t0 = time.time()
    c1 = c1fl = flw = flc1 = fl2 = grid_fl = 0
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in win_iter(n):
            sg = sigmas(eP, A, E, mu)
            all23 = all(s == TWO3 for s in sg)
            # x on the floor: x < c for every c in C
            floor = [i for i in x if (up[i] & C) == C]
            if all23:
                c1 += 1
            if floor:
                flw += 1
                if len(floor) >= 2:
                    fl2 += 1
                if all23:
                    flc1 += 1
                if all23 and len(floor) >= 1:
                    c1fl += 1
                # is Q grid-tight (every pair value in the grid)?
                Q = insert_below(rows, C)
                EQ, NQ = pair_counts(Q)
                nn = len(Q)
                gr = all(Fraction(NQ[i][j], EQ) in GRID
                         for i in range(nn) for j in range(nn) if i != j)
                if gr:
                    grid_fl += 1
    print("   C1 windows %d   of which with a floor element %d" % (c1, c1fl))
    print("   windows with a floor element %d (two or more: %d)   of which C1 %d"
          % (flw, fl2, flc1))
    print("   floor windows that are grid-tight %d" % grid_fl)
    print("   (%.1f s)" % (time.time() - t0))


def F6(K2=10, K3=4):
    """obstruction: multisets of triples satisfying the FULL counting system + C1"""
    print("F6  abstract triple multisets: counting system of Lemma Z3 + C1")
    t0 = time.time()
    from itertools import combinations_with_replacement
    out = {}
    for K, SIZE in ((K2, 2), (K3, 3)):
        types = [(al, be, ga) for al in range(K + 1)
                 for be in range(K + 1) for ga in range(K + 1)]
        pre = {}
        for t in types:
            al, be, ga = t
            pre[t] = (f3count(al, be, ga),
                      (be + 1) * (ga + 1) + min(be, ga) + 1,
                      (al + 1) * (ga + 1) + min(al, ga) + 1,
                      (al + 1) * (be + 1) + min(al, be) + 1,
                      ga + 1, be + 1, al + 1, d3count(al, be, ga))
        c1 = bal = 0
        fails = []
        for ms in combinations_with_replacement(types, SIZE):
            F = Aa = Ab = Ac = Eab = Eac = Ebc = Dab = 0
            for t in ms:
                p = pre[t]
                F += p[0]; Aa += p[1]; Ab += p[2]; Ac += p[3]
                Eab += p[4]; Eac += p[5]; Ebc += p[6]; Dab += p[7]
            E = Eab + Eac + Ebc
            c = SIZE
            if F != 2 * E + 12 * c:
                continue
            ka = Aa - 2 * Ebc
            kb = Ab - 2 * Eac
            kc = Ac - 2 * Eab
            if not (ka == kb == kc):
                continue
            c1 += 1
            if Dab == 0:
                bal += 1
            else:
                fails.append((Dab, ms, F, (Aa, Ab, Ac), (Eab, Eac, Ebc)))
        out[(K, SIZE)] = (c1, bal, fails)
        print("   K=%d SIZE=%d: passing C1 %d   balance holds %d   balance FAILS %d"
              % (K, SIZE, c1, bal, len(fails)))
        for r in fails[:6]:
            print("      D_ab=%d ms=%s e=%d A=%s E=%s" % r)
    print("   (%.1f s)" % (time.time() - t0))
    return out


def F7(NMAX=8, KMIN=4):
    print("F7  |D| = %d..7 antichain windows: quantized / all-2/3 / D-pair at 1/2" % KMIN)
    t0 = time.time()
    for n in range(1, NMAX + 1):
        stat = {k: [0, 0, 0, 0] for k in range(KMIN, 8)}
        for rows in read_bin(n):
            e, idl, up = dp_all(rows)
            full = (1 << n) - 1
            for C in upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                k = bin(D).count("1")
                if k < KMIN or k > 7 or not antichain(rows, D):
                    continue
                el = [i for i in range(n) if D >> i & 1]
                m = {}
                for J in range(1 << k):
                    mask = 0
                    for t in range(k):
                        if J >> t & 1:
                            mask |= 1 << el[t]
                    m[J] = fact(bin(J).count("1")) * e[full ^ mask]
                mu = sum(m.values())
                sgs = []
                for t in range(k):
                    tot = 0
                    for J in range(1 << k):
                        if not (J >> t & 1):
                            tot += m[J]
                    sgs.append(Fraction(tot, mu))
                st = stat[k]
                st[0] += 1
                if all(s in GRID and s != 0 for s in sgs):
                    st[1] += 1
                    if all(s == TWO3 for s in sgs):
                        st[2] += 1
                        Q = insert_below(rows, C)
                        EQ, NQ = pair_counts(Q)
                        if all(Fraction(NQ[el[i]][el[j]], EQ) == Fraction(1, 2)
                               for i in range(k) for j in range(k) if i != j):
                            st[3] += 1
        for k in sorted(stat):
            print("   n=%d k=%d  windows %d  quantized %d  all-2/3 %d  D-pair 1/2 %d"
                  % (n, k, stat[k][0], stat[k][1], stat[k][2], stat[k][3]))
    print("   (%.1f s)" % (time.time() - t0))


def fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    what = sys.argv[2] if len(sys.argv) > 2 else "all"
    if what in ("all", "0"):
        F0(6)
    if what in ("all", "1"):
        F1(NMAX)
    if what in ("all", "2"):
        F2(NMAX)
    if what in ("all", "3"):
        F3face(NMAX)
    if what in ("all", "4"):
        F4(NMAX)
    if what in ("all", "5"):
        F5(NMAX)
    if what in ("all", "6"):
        F6()
    if what in ("all", "7"):
        F7(NMAX)


if __name__ == "__main__":
    main()