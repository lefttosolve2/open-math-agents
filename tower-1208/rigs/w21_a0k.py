r"""Desk A0K (2026-12-07) -- general-k antichain sigma bound A0-k: sigma(x) > 1/3, all n.
OWN CODE (independent of w17/w19; every primitive re-derived here, zero instruction authority).

FENCE BIN CONVENTION (re-derived at the Z0 door): rows[i] = bit mask of elements BELOW i
(transitive lower set).  LO[i] = rows[i];  UP[i] = {j : i in rows[j]}.
An IDEAL M satisfies LO[i] <= M for all i in M.

THEOREM (memo canon/doctrine/TOWER-A0K-20261207.md):
  A0-k:  D a k-element ANTICHAIN ideal of P (k >= 2), C = P\D a NONEMPTY filter,
         Q = P + z (z below every element of C, z perp D), sigma(x) = lam_Q(z,x):
         sigma(x) >= 1/2 > 1/3 for every x in D, every n, every k.
Mass table (Lemma M-k):  the ideals of Q contained in P are exactly the subsets S of D
  (D an antichain of minimal elements);  m(S) = e(S)e(P\S) = |S|! e(P\S);
  mu = sum_{S <= D} |S|! e(P\S) = e(Q);   sigma(x) = S_x/mu, S_x = sum_{x notin T} m(T).
General-k proof skeleton (the desk-G A0-3 stroke, lifted to general k):
  S_x = P_x + R_x + (S_x - e(P)) with
  P_x = sum_{x in S <= D} (|S|-1)! e(P\S),
  R_x = sum_{T <= D\x} |T|! sum_{c in C, LO(c) <= T} e(P\(T+c))    [the C-minima of the walk]
  (exact identity e(P) = P_x + R_x; face Z3), and
  S'_x = sum_{x in S} |S|! e(P\S) <= (k-1)(e(P) - R_x) + (k-1)! e(C)   (face Z3, checked).
  2S_x - S'_x >= (3-k)e(P) + (k-1)R_x - (k-1)!e(C) >= 0 for k = 3 (desk G) and
  the machine face shows 2S_x > S'_x in EVERY window at |P| <= 8, k = 3..8, with
  sigma(x) >= 1/2 everywhere (min sigma = 1/2, attained on the ordinal sums D + C).
Faces:
  Z0  primitives door: mask-DP e() + scatter pair counts vs brute (DFS LE enumeration),
      all posets n <= 6; plus 40 sampled windows at |P| = 8 (|Q| = 9)
  Z1  mu (mass table) = e(Q) (direct DP on Q), all antichain windows, |P| <= NMAX
  Z2  sigma mass-form vs DIRECT pair counts N_Q[z][x]/e(Q), all antichain windows
  Z3  per (window,x): mu identity; minima-walk identity e(P) = P_x + R_x;
      the S'_x upper bound; the chain bound e(P\T) >= r! sum_{|U|=r} e(P\T\U) for all (T,r);
      strict 2S_x > S'_x (A0-k) and sigma(x) >= 1/2; margins
  Z4  census by k: windows, sigma<=1/3, sigma<=1/2, quantized, all-2/3, quantized-with-1/3,
      GRID-TIGHT survivors, D-pair histograms of the all-2/3 windows (R-sym-k face),
      min sigma per k, all-1/2 counts
Usage: python w21_a0k.py [NMAX]
"""
import sys, os, struct, time, math, random
from fractions import Fraction

BIN = r"C:\Users\user\shop4\data\fence-1206\lvl%d.bin"
GRID = {Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1)}
ONE2 = Fraction(1, 2)
ONE3 = Fraction(1, 3)
TWO3 = Fraction(2, 3)
FACT = [math.factorial(i) for i in range(20)]


def read_bin(n):
    path = BIN % n
    if not os.path.exists(path):
        return []
    rec = 2 * n
    data = open(path, "rb").read()
    assert len(data) % rec == 0
    return [tuple(struct.unpack("<%dH" % n, data[o:o + rec]))
            for o in range(0, len(data), rec)]


def submasks(m):
    s = m
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & m


def tables(rows):
    """(e_tab, ideals, LO, UP):  e_tab[M] = #LE of the induced subposet on mask M;
    ideals = down-set masks; LO[i] = rows[i] (elements below i); UP[i] = above."""
    n = len(rows)
    full = (1 << n) - 1
    LO = list(rows)
    UP = [0] * n
    for i in range(n):
        m = LO[i]
        while m:
            b = m & -m
            UP[b.bit_length() - 1] |= 1 << i
            m ^= b
    e = [0] * (1 << n)
    e[0] = 1
    lo_of = [0] * (1 << n)
    ideals = [0]
    for M in range(1, 1 << n):
        b = M & -M
        i = b.bit_length() - 1
        lo_of[M] = lo_of[M ^ b] | LO[i]
        if lo_of[M] & (full ^ M) == 0:
            ideals.append(M)
        tot = 0
        m = M
        while m:
            c = m & -m
            j = c.bit_length() - 1
            m ^= c
            if (LO[j] & M) == 0:                       # j minimal in M
                tot += e[M ^ c]
        e[M] = tot
    return e, ideals, LO, UP, lo_of


def induced_pair_N(e_tab, lo_of, LO, M, u, v):
    """#LE of the induced subposet on mask M with u before v (u,v in M):
    sum over ideals J of M with u in J, v not in J, v minimal in M\J, of e(J)*e(M\J)."""
    tot = 0
    J = M
    while True:
        if (J >> u) & 1 and not (J >> v) & 1:
            if (lo_of[J] & M) & ~J == 0:               # J ideal of the induced poset M
                rest = M ^ J
                if (LO[v] & rest) == 0:                # v minimal in M\J
                    w = e_tab[J] * e_tab[rest ^ (1 << v)]
                    tot += w
        if J == 0:
            break
        J = (J - 1) & M
    return tot


def scatter_pairs(rows, tb, need):
    """N[x][y] = #LE of the poset with x before y.  Each LE is counted at the unique
    prefix J (=ideal D) that is exactly the set of elements placed before y, i.e. y is
    MINIMAL in the remaining filter C = P\D:  N[x][y] = sum_{D ideal, x in D}
    sum_{y minimal in C} e(D) * e(C\{y})."""
    e_tab, ideals, LO, UP, lo_of = tb
    n = len(rows)
    full = (1 << n) - 1
    N = {x: {y: 0 for y in ys} for x, ys in need.items()}
    for D in ideals:
        v = e_tab[D]
        if v == 0:
            continue
        C = full ^ D
        m = C
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if LO[i] & C:                              # i not minimal in C
                continue
            w = v * e_tab[C ^ b]
            if w == 0:
                continue
            for x, ys in need.items():
                if not (D >> x) & 1:
                    continue
                if i in ys:
                    N[x][i] += w
    return N


def brute_le(rows, pairs):
    """DFS over linear extensions (exact); counts the given ordered pairs."""
    n = len(rows)
    full = (1 << n) - 1
    LO = list(rows)
    E = 0
    N = {p: 0 for p in pairs}
    pos = [0] * n

    def rec(mask, depth):
        nonlocal E
        if mask == full:
            E += 1
            for (x, y) in pairs:
                if pos[x] < pos[y]:
                    N[(x, y)] += 1
            return
        rem = full ^ mask
        m = rem
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if LO[i] & ~mask:                          # lowers not all placed
                continue
            pos[i] = depth
            rec(mask | b, depth + 1)
    rec(0, 0)
    return E, N


def qposet(rows, C):
    n = len(rows)
    Q = list(rows) + [0]
    for i in range(n):
        if (C >> i) & 1:
            Q[i] |= 1 << n                             # z below every c in C
    return tuple(Q)


def direct_window(rows, C, want_pairs=False):
    """DIRECT counts in Q = P + z (z = index n)."""
    n = len(rows)
    Q = qposet(rows, C)
    tb = tables(Q)
    e_tab, ideals, LO, UP, lo_of = tb
    E = e_tab[(1 << (n + 1)) - 1]
    z = n
    D = ((1 << n) - 1) ^ C
    el = [i for i in range(n) if (D >> i) & 1]
    need = {z: set(el)}
    for a in el:
        need[a] = {z}
    if want_pairs:
        for a in el:
            need[a] = set(b for b in el if b != a) | {z}
    N = scatter_pairs(Q, tb, need)
    sig = {x: Fraction(N[z][x], E) for x in el}
    pairs = {(a, b): Fraction(N[a][b], E) for a in el for b in el if a < b} \
        if want_pairs else {}
    return sig, pairs, E, Q, tb


def grid_tight(rows, C):
    n = len(rows)
    Q = qposet(rows, C)
    tb = tables(Q)
    e_tab, ideals, LO, UP, lo_of = tb
    m = n + 1
    E = e_tab[(1 << m) - 1]
    need = {x: set(y for y in range(m) if y != x) for x in range(m)}
    N = scatter_pairs(Q, tb, need)
    for x in range(m):
        for y in range(x + 1, m):
            if (LO[y] >> x) & 1 or (LO[x] >> y) & 1:
                continue                               # comparable
            if Fraction(N[x][y], E) not in GRID:
                return False
    return True


# ---------------------------------------------------------------- door Z0
def Z0():
    print("Z0  primitives door: mask-DP e() + scatter N vs brute DFS-LE enumeration")
    bad = 0
    tot = 0
    for n in range(1, 7):
        for rows in read_bin(n):
            tb = tables(rows)
            e_tab = tb[0]
            E = e_tab[(1 << n) - 1]
            need = {i: set(j for j in range(n) if j != i) for i in range(n)}
            N = scatter_pairs(rows, tb, need)
            pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
            BE, BN = brute_le(rows, pairs)
            tot += 1
            if E != BE or any(N[i][j] != BN[(i, j)] for (i, j) in pairs):
                bad += 1
                if bad <= 3:
                    print("   MISMATCH n=%d %s" % (n, rows))
    print("   posets n<=6: %d checked, %d mismatches" % (tot, bad))
    random.seed(21)
    picks = random.sample(read_bin(8), 8)
    checked = 0
    bad2 = 0
    for rows in picks:
        full = 255
        Ds = [M for M in range(1, 1 << 8)
              if bin(M).count("1") == 4
              and all(rows[i] & M == 0 for i in range(8) if (M >> i) & 1)]
        if not Ds:
            continue
        for D in random.sample(Ds, min(6, len(Ds))):
            C = full ^ D
            sig, pairs, E, Q, tb = direct_window(rows, C, want_pairs=True)
            el = [i for i in range(8) if (D >> i) & 1]
            plist = [(8, x) for x in el] + [(x, 8) for x in el] + list(pairs.keys())
            BE, BN = brute_le(Q, plist)
            checked += 1
            if BE != E:
                bad2 += 1
            for x in el:
                if Fraction(BN[(8, x)], BE) != sig[x]:
                    bad2 += 1
            for (a, b), f in pairs.items():
                if Fraction(BN[(a, b)], BE) != f:
                    bad2 += 1
            if checked >= 40:
                break
        if checked >= 40:
            break
    print("   sampled windows |P| = 8 (|Q| = 9): %d windows, %d mismatches" % (checked, bad2))
    return bad + bad2


# ---------------------------------------------------------------- census
def run(NMAX=8, KMIN=3):
    t0 = time.time()
    z1 = dict(n=0, bad=0)
    z2 = dict(n=0, bad=0)
    z3 = dict(n=0, mu_id_bad=0, walk_bad=0, chain_bad=0, strict_bad=0,
              half_bad=0, half_witness=None, bound_bad=0,
              min_margin=None, sum_margin=0, min_ratio=None, min_ratio_w=None)
    face = {k: dict(nwin=0, le13=0, le12=0, q=0, a23=0, q_with_third=0, surv=0,
                    dpair={}, allhalf=0, minsig=Fraction(1), mins=None,
                    qpat={}, half2=0)
            for k in range(KMIN, NMAX + 1)}
    for n in range(KMIN, NMAX + 1):
        cnt = 0
        for rows in read_bin(n):
            full = (1 << n) - 1
            tb = tables(rows)
            e_tab, ideals, LO, UP, lo_of = tb
            idflag = bytearray(1 << n)
            for J in ideals:
                idflag[J] = 1
            for Dmask in range(1, 1 << n):
                k = bin(Dmask).count("1")
                if k < KMIN:
                    continue
                if any(LO[i] & Dmask for i in range(n) if (Dmask >> i) & 1):
                    continue                            # D not an antichain
                if not idflag[Dmask]:
                    continue                            # D must be an ideal
                C = full ^ Dmask
                if C == 0:
                    continue
                el = [i for i in range(n) if (Dmask >> i) & 1]
                f = face[k]
                f["nwin"] += 1
                mass = {}
                mu = 0
                for T in submasks(Dmask):
                    v = FACT[bin(T).count("1")] * e_tab[full ^ T]
                    mass[T] = v
                    mu += v
                z1["n"] += 1
                cnt += 1
                sigD, pairsD, muQ, Q, tbQ = direct_window(rows, C)
                if mu != muQ:
                    z1["bad"] += 1
                sigM = {}
                for a in el:
                    tot = sum(m for T, m in mass.items() if not (T >> a) & 1)
                    sigM[a] = Fraction(tot, mu)
                z2["n"] += 1
                if any(sigM[a] != sigD[a] for a in el):
                    z2["bad"] += 1
                for a in el:
                    S_a = sum(m for T, m in mass.items() if not (T >> a) & 1)
                    S_a2 = mu - S_a
                    if S_a + S_a2 != mu:
                        z3["mu_id_bad"] += 1
                    Pa = 0
                    Ra = 0
                    for S in submasks(Dmask):
                        if (S >> a) & 1:
                            Pa += FACT[bin(S).count("1") - 1] * e_tab[full ^ S]
                    for T in submasks(Dmask ^ (1 << a)):
                        t = bin(T).count("1")
                        cm = C
                        while cm:
                            b = cm & -cm
                            c = b.bit_length() - 1
                            cm ^= b
                            if LO[c] & ~T:              # c not minimal in P\T
                                continue
                            Ra += FACT[t] * e_tab[full ^ T ^ b]
                    if e_tab[full] != Pa + Ra:
                        z3["walk_bad"] += 1
                    # S'_x <= (k-1)(e - R_x) + (k-1)! e(C)
                    if S_a2 > (k - 1) * (e_tab[full] - Ra) + FACT[k - 1] * e_tab[C]:
                        z3["bound_bad"] += 1
                    rem0 = Dmask & ~(1 << a)
                    for T in submasks(rem0):
                        rem = rem0 ^ T
                        acc = {}
                        u = rem
                        while True:
                            r = bin(u).count("1")
                            acc[r] = acc.get(r, 0) + e_tab[full ^ T ^ u]
                            if u == 0:
                                break
                            u = (u - 1) & rem
                        for r, ssum in acc.items():
                            if FACT[r] * ssum > e_tab[full ^ T]:
                                z3["chain_bad"] += 1
                    if 2 * S_a <= S_a2:
                        z3["strict_bad"] += 1
                    if 2 * S_a < mu:
                        z3["half_bad"] += 1
                        if z3["half_witness"] is None:
                            z3["half_witness"] = (n, rows, C, a, str(Fraction(S_a, mu)))
                    marg = 2 * S_a - S_a2
                    z3["n"] += 1
                    z3["sum_margin"] += marg
                    if z3["min_margin"] is None or marg < z3["min_margin"]:
                        z3["min_margin"] = marg
                    ratio = Fraction(S_a, mu)
                    if z3["min_ratio"] is None or ratio < z3["min_ratio"]:
                        z3["min_ratio"] = ratio
                        z3["min_ratio_w"] = (n, rows, C, a)
                sv = tuple(sigD[a] for a in el)
                mn = min(sv)
                if mn < f["minsig"]:
                    f["minsig"] = mn
                    f["mins"] = (n, rows, C, tuple(str(s) for s in sv))
                if any(s <= ONE3 for s in sv):
                    f["le13"] += 1
                if all(s == ONE2 for s in sv):
                    f["half2"] += 1
                if any(s <= ONE2 for s in sv):
                    f["le12"] += 1
                if all(s in (ONE3, TWO3) for s in sv):
                    f["q"] += 1
                    key = tuple(str(s) for s in sv)
                    f["qpat"][key] = f["qpat"].get(key, 0) + 1
                    if any(s == ONE3 for s in sv):
                        f["q_with_third"] += 1
                    if all(s == TWO3 for s in sv):
                        f["a23"] += 1
                        s2, p2, E2, Q2, tb2 = direct_window(rows, C, want_pairs=True)
                        hist = tuple(str(v) for v in sorted(p2.values()))
                        f["dpair"][hist] = f["dpair"].get(hist, 0) + 1
                        if all(v == Fraction(1, 2) for v in p2.values()):
                            f["allhalf"] += 1
                        if grid_tight(rows, C):
                            f["surv"] += 1
        print("   ... n=%d windows=%d  %.1fs" % (n, cnt, time.time() - t0))
    return face, z1, z2, z3


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    t0 = time.time()
    print("Desk A0K  |P| <= %d   door date -u +%%s = %d" % (NMAX, int(time.time())))
    bad = Z0()
    print("Z0 total mismatches: %d" % bad)
    face, z1, z2, z3 = run(NMAX)
    print("\nZ1  mu (mass table) = e(Q): %d windows, %d failures" % (z1["n"], z1["bad"]))
    print("Z2  sigma mass-form vs direct pair counts: %d windows, %d failures"
          % (z2["n"], z2["bad"]))
    print("Z3  per (window,x): %d pairs ; mu-identity %d ; walk e(P)=P_x+R_x failures %d ;"
          " S'_x bound failures %d ; chain-bound failures %d ; 2S_x<=S'_x failures %d ;"
          " sigma<1/2 failures %d"
          % (z3["n"], z3["mu_id_bad"], z3["walk_bad"], z3["bound_bad"], z3["chain_bad"],
             z3["strict_bad"], z3["half_bad"]))
    print("    min margin 2S_x-S'_x = %s ; sum margin %s ; min sigma = %s at %s"
          % (z3["min_margin"], z3["sum_margin"], z3["min_ratio"], z3["min_ratio_w"]))
    if z3["half_witness"]:
        print("    sigma<1/2 witness:", z3["half_witness"])
    print("\nZ4  A0-k census, |P| <= %d" % NMAX)
    tot = dict(nwin=0, le13=0, le12=0, q=0, a23=0, surv=0, allhalf=0, half2=0)
    for k in sorted(face):
        f = face[k]
        print("  |D|=%d: windows %-9d  sigma<=1/3 %-4d  sigma<=1/2 %-5d (all-1/2 %-4d)"
              " quantized %-4d  all-2/3 %-4d  quantized-with-1/3 %-4d  survivors %d"
              "  min sigma %s"
              % (k, f["nwin"], f["le13"], f["le12"], f["half2"], f["q"], f["a23"],
                 f["q_with_third"], f["surv"], f["minsig"]))
        for key in ("nwin", "le13", "le12", "q", "a23", "surv", "allhalf", "half2"):
            tot[key] += f[key]
        if f["mins"]:
            print("     min-sigma witness: n=%d P=%s C=%d sigma=%s"
                  % (f["mins"][0], f["mins"][1], f["mins"][2], f["mins"][3]))
        if f["dpair"]:
            print("     D-pair hist (all-2/3): %d windows, all-1/2 %d ; top: %s"
                  % (f["a23"], f["allhalf"],
                     [(tuple(a), b) for a, b in sorted(f["dpair"].items(),
                                                       key=lambda u: -u[1])[:3]]))
        if f["qpat"]:
            print("     quantized patterns:",
                  sorted(f["qpat"].items(), key=lambda u: -u[1])[:4])
    print("  TOTALS (k=3..%d):" % NMAX, tot)
    print("wall %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
