"""Desk EXIT part B (20261208) -- the exit-times / ideal-cut derivation of the 3:2
G-carrier law.  Own rig; w18 prims read-only.

EXIT-TIMES MODEL.  W_x = C \\ U_x (ideals of C, x in D).  fp(L) = (alpha,beta,gamma)
= the triple of exit times: alpha(L) = min{ i : L_i notin W_a }.
A linear extension L of C is a maximal chain of prefix ideals
   I_0 = {} subset I_1 subset ... subset I_m = C,   |I_j| = j,  I_j = I_{j-1} + {y_j}.
Exit time t_x <=> I_j subset W_x for j <= t_x  and  I_{t_x+1} not subset W_x.
Hence, with r = max(alpha,beta,gamma)+1:
   M(alpha,beta,gamma) = sum over chains (y_1..y_r) with
        y_j in W_x        for all x with t_x >= j
        y_j notin W_x     for all x with t_x = j-1
     of  e(C \\ {y_1..y_r}).                                   (CUT FORMULA)

FACES
  Y0  CUT FORMULA vs direct enumeration: every triple of every C1 window at
      |P|<=8 (106), |P|<=9 (398), n=10 (1403)          -> expect 0 mismatches
  Y1  the six swap-false windows: atom table e(C\\S) for the prefix-feasible
      cuts |S|<=3, the chain expansions of M(1,2,1) and M(2,1,2), and the
      shape data (Min(C) split over the 4 regions A=Wa&Wb, B=Wa-Wb,
      Cp=Wb-Wa, D=C-(Wa|Wb))
  Y2  atom-span test: is the law form (2M(1,2,1)-3M(2,1,2), resp. the general
      sum-G form) in the Q-span of {C1a, C1b, C1c, walk identities, shape
      constraints} over the free atoms of the window?  Per-window exact rank.
  Y3  support census: fp-support of every C1 window at the three depths
      (is the xyx support exactly {(0,0,0),(1,1,1),(1,2,1),(2,1,2)}?),
      plus the carrier-support statement of the law
  Y4  the 1:1 side: xyz windows -- swap-pair ratios of carriers (measured face)
      and the G-value table  G(1,2,g)=2(g+1),  G(2,1,g)=-2(g+1)
Usage: python w27_derive.py [Y0|Y1|Y2|Y3|Y4|all]
"""
import sys, os, json, time
from collections import Counter
from fractions import Fraction
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w27_measure as W27                                      # own rig (X-faces)

DUMP10, DUMP9 = W27.DUMP10, W27.DUMP9


def bits(m):
    out = []
    i = 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return out


def e_of(Crows, S_mask):
    """e of the induced subposet C \\ S  (S_mask in C-space)"""
    n = len(Crows)
    keep = [i for i in range(n) if not (S_mask >> i & 1)]
    if not keep:
        return 1
    idx = {v: k for k, v in enumerate(keep)}
    sub = []
    for i in keep:
        m = 0
        r = Crows[i]
        while r:
            b = r & -r
            j = b.bit_length() - 1
            r ^= b
            if j in idx:
                m |= 1 << idx[j]
        sub.append(m)
    e, idl, up = w18.dp_all(tuple(sub))
    return e[(1 << len(keep)) - 1]


def minima_in(Crows, S_mask):
    """C-space indices minimal in C\\S"""
    n = len(Crows)
    rem = ((1 << n) - 1) ^ S_mask
    out = []
    for i in bits(rem):
        r = Crows[i]
        ok = True
        while r:
            b = r & -r
            if (rem >> (b.bit_length() - 1)) & 1:
                ok = False
                break
            r ^= b
        if ok:
            out.append(i)
    return out


def chain_expand(Crows, Ws, ts):
    """all prefix chains (y_1..y_r) realising the exit-time signature ts;
       Ws = [W_a,W_b,W_c] masks in C-space.  r = max(t_x+1) over active x."""
    n = len(Crows)
    full = (1 << n) - 1
    if any(t > n for t in ts):
        return []
    active = [x for x in range(3) if ts[x] < n]
    r = max([ts[x] + 1 for x in active], default=0)
    out = []

    def rec(S, depth, path):
        if depth == r:
            rem = full ^ S
            if all((not (rem & ~Ws[x])) for x in range(3) if x not in active):
                out.append(tuple(path))
            return
        j = depth + 1
        for y in minima_in(Crows, S):
            ok = True
            for x in range(3):
                inW = (Ws[x] >> y) & 1
                if x in active:
                    if ts[x] >= j and not inW:
                        ok = False
                        break
                    if ts[x] == j - 1 and inW:
                        ok = False
                        break
                elif not inW:
                    ok = False
                    break
            if ok:
                rec(S | (1 << y), depth + 1, path + [y])

    rec(0, 0, [])
    return out


def M_chain(Crows, W, V, Z, alpha, beta, gamma):
    """the CUT FORMULA:  M(alpha,beta,gamma) = sum_chain e(C \\ chain)."""
    return sum(e_of(Crows, 0 | sum(1 << y for y in p))
               for p in chain_expand(Crows, [W, V, Z], [alpha, beta, gamma]))



# ---------------------------------------------------------- window accessor
def window_pack(r):
    """C-space data of a measured window record from w27_measure.recs_all()"""
    rows = tuple(r["rows"])
    n = len(rows)
    C = r["C"]
    a, b, c3 = r["tri"]
    Crows, kept = w18.strip(rows, (1 << a) | (1 << b) | (1 << c3))
    iC = {v: k for k, v in enumerate(kept)}
    up = w18.up_masks(rows)
    Wa = w18.remap(~up[a] & C, iC)
    Wb = w18.remap(~up[b] & C, iC)
    Wc = w18.remap(~up[c3] & C, iC)
    Us = [w18.remap(up[t] & C, iC) for t in (a, b, c3)]
    fp = w18.firstpos(Crows, Us)
    return Crows, Wa, Wb, Wc, fp


def Y0(R):
    print("Y0  CUT FORMULA vs direct firstpos enumeration, every triple of every window")
    bad = 0
    tot = 0
    zhit = 0
    for r in R:
        Crows, Wa, Wb, Wc, fp = window_pack(r)
        M = Counter(fp)
        for t, cnt in M.items():
            tot += 1
            mc = M_chain(Crows, Wa, Wb, Wc, *t)
            if mc != cnt:
                bad += 1
                if bad < 6:
                    print("   MISMATCH depth %s C=%s t=%s chain=%d direct=%d"
                          % (r["depth"], r["C"], t, mc, cnt))
        if sum(M_chain(Crows, Wa, Wb, Wc, *t) for t in M) != len(fp):
            zhit += 1
    print("   triples checked %d  mismatches %d  windows with chain-sum != |LE(C)|: %d"
          % (tot, bad, zhit))
    print("   windows %d  (106 + 398 + 1403)" % len(R))


def Y1(R):
    print("Y1  the six swap-false windows: chain expansions + atom tables")
    six = [r for r in R if r["depth"] == "10" and not r.get("swap", True)]
    for r in sorted(six, key=lambda z: z["C"]):
        Crows, Wa, Wb, Wc, fp = window_pack(r)
        M = Counter(fp)
        nC = len(Crows)
        print("   C=%d cls=%s |C|=%d  W_a=%s W_b=%s W_c=%s  (C-space)"
              % (r["C"], W27.cls_of(r["Us"]), nC, bits(Wa), bits(Wb), bits(Wc)))
        A_ = Wa & Wb
        B_ = Wa & ~Wb
        Cp = Wb & ~Wa
        Dd = ((1 << nC) - 1) & ~(Wa | Wb)
        print("      regions: A=%s B=%s C'=%s D=%s   Min(C)=%s"
              % (bits(A_), bits(B_), bits(Cp), bits(Dd), minima_in(Crows, 0)))
        print("      measured M: %s" % dict(sorted(M.items())))
        for t in sorted(M):
            if W27.G(*t) == 0:
                continue
            mc = M_chain(Crows, Wa, Wb, Wc, *t)
            print("      t=%s  G=%+d  M=%d  chain=%d" % (t, W27.G(*t), M[t], mc))
            terms = [(p, e_of(Crows, sum(1 << y for y in p)))
                     for p in chain_expand(Crows, [Wa, Wb, Wc], list(t))]
            print("         chain terms (prefix, e(C\\prefix)): %s  sum=%d"
                  % (terms, sum(v for _, v in terms)))
        # atom table
        print("      atom table e(C\\S) for prefix-feasible S, |S|<=3:")
        for sz in range(0, 4):
            rows_ = []

            def rec(S, path):
                if len(path) == sz:
                    rows_.append((tuple(path), e_of(Crows, S)))
                    return
                for y in minima_in(Crows, S):
                    rec(S | (1 << y), path + [y])

            rec(0, [])
            print("        |S|=%d: %s" % (sz, rows_))


def Y2(R):
    print("Y2  atom-span test per window: sum-G and sharp law vs {C1a,C1b,C1c,walk}")
    six = [r for r in R if r["depth"] == "10" and not r.get("swap", True)]
    xyz = [r for r in R if W27.cls_of(r["Us"]) == "xyz"]
    for r in six + xyz:
        Crows, Wa, Wb, Wc, fp = window_pack(r)
        M = Counter(fp)
        Ws = [Wa, Wb, Wc]
        # atoms = all prefix chains of ideals, lengths 0..3
        atoms = [()]

        def collect(S, path):
            if len(path) == 3:
                return
            for y in minima_in(Crows, S):
                p = tuple(path) + (y,)
                atoms.append(p)
                collect(S | (1 << y), p)

        collect(0, [])
        aid = {p: i for i, p in enumerate(atoms)}
        Na = len(atoms)

        def vecof(ts):
            v = [Fraction(0)] * Na
            for p in chain_expand(Crows, Ws, list(ts)):
                if p in aid:
                    v[aid[p]] += 1
            return v

        def add(a, b, s=1):
            return [x + s * y for x, y in zip(a, b)]

        def F_of(t):
            tot = 0
            for i in range(t[0] + 1):
                for j in range(t[1] + 1):
                    for k in range(t[2] + 1):
                        tot += 6 if i == j == k else (2 if i == j or i == k or j == k else 1)
            return tot

        def form(coef):
            v = [Fraction(0)] * Na
            for t in M:
                v = add(v, vecof(t), coef(t))
            return v

        fC1a = form(lambda t: F_of(t) - 2 * (t[0] + t[1] + t[2] + 3) - 12)
        fC1b = form(lambda t: (t[2] + 3) * (t[1] - t[0])
                    + min(t[1], t[2]) - min(t[0], t[2]))
        fC1c = form(lambda t: (t[1] + 3) * (t[0] - t[2])
                    + min(t[0], t[1]) - min(t[2], t[1]))
        fconst = form(lambda t: 1)

        def rank(ms):
            Mx = [list(x) for x in ms]
            r_ = 0
            for col in range(Na):
                piv = None
                for i in range(r_, len(Mx)):
                    if Mx[i][col] != 0:
                        piv = i
                        break
                if piv is None:
                    continue
                Mx[r_], Mx[piv] = Mx[piv], Mx[r_]
                pv = Mx[r_][col]
                Mx[r_] = [x / pv for x in Mx[r_]]
                for i in range(len(Mx)):
                    if i != r_ and Mx[i][col] != 0:
                        f = Mx[i][col]
                        Mx[i] = [x - f * y for x, y in zip(Mx[i], Mx[r_])]
                r_ += 1
                if r_ == len(Mx):
                    break
            return r_

        base = [fC1a, fC1b, fC1c]
        labels = "C1a,C1b,C1c"
        rb = rank(base)
        gform = form(lambda t: W27.G(*t))
        rg = rank(base + [gform])
        line = ("   C=%-5s cls=%-4s depth %-3s atoms %d  rank{%s}=%d  "
                % (r["C"], W27.cls_of(r["Us"]), r["depth"], Na, labels, rb))
        print(line + "rank(+sumG)=%d  sumG in span: %s  (sumG value %s)"
              % (rg, rg == rb, sum(gform)))
        # sharp forms
        for pair in (((1, 2, 1), (2, 1, 2), 2, 3), ((1, 2, 2), (2, 1, 1), 2, 3),
                     ((1, 2, 1), (2, 1, 1), 1, 1), ((1, 2, 3), (2, 1, 3), 1, 1),
                     ((1, 3, 2), (3, 1, 2), 1, 1), ((2, 3, 1), (3, 2, 1), 1, 1)):
            t1, t2, c1, c2 = pair
            if (t1 in M) + (t2 in M) == 0:
                continue
            v = add(vecof(t1), vecof(t2), -1) if c1 == c2 == 1 else \
                add([c1 * x for x in vecof(t1)], vecof(t2), -c2)
            rs = rank(base + [v])
            print("      sharp %sM(%s)-%sM(%s): value %s  in C1-span: %s (rank %d)"
                  % (c1, t1, c2, t2, sum(v), rs == rb, rs))
        # with walk identities added
        walks = []
        for p in atoms:
            if len(p) >= 3:
                continue
            S = sum(1 << y for y in p)
            v = [Fraction(0)] * Na
            v[aid[p]] += 1
            for y in minima_in(Crows, S):
                p2 = tuple(p) + (y,)
                if p2 in aid:
                    v[aid[p2]] -= 1
                else:
                    v = None
                    break
            if v:
                walks.append(v)
        rw = rank(base + walks)
        rgw = rank(base + walks + [gform])
        print("      +walk (%d forms): rank %d ;  rank(+sumG) %d  in span: %s"
              % (len(walks), rw, rgw, rgw == rw))



def F_of(t):
    tot = 0
    for i in range(t[0] + 1):
        for j in range(t[1] + 1):
            for k in range(t[2] + 1):
                tot += 6 if i == j == k else (2 if i == j or i == k or j == k else 1)
    return tot


def dk(a, b, g):
    """per-triple kappa_a - kappa_b integrand (Lemma Z3);  sum_L dk = kappa_a-kappa_b"""
    return (g + 3) * (b - a) + min(b, g) - min(a, g)


def dk_ac(a, b, g):
    """per-triple kappa_a - kappa_c integrand"""
    return (b + 1) * (g + 1) + min(b, g) + 1 - 2 * (a + 1) \
        - ((a + 1) * (b + 1) + min(a, b) + 1) + 2 * (g + 1)


def DELTA(a, b, g):
    """DELTA = G - dk ;  at a C1 window  sum_L G = sum_L DELTA  (sum dk = kappa_a-kappa_b = 0)"""
    return W27.G(a, b, g) - dk(a, b, g)


def Y5(R, K=12):
    print("Y5  the DELTA = G - dk refinement")
    # antisymmetry + zero set on the box
    bad = 0
    nz = []
    zero_examples = []
    for a in range(K + 1):
        for b in range(K + 1):
            for g in range(K + 1):
                if DELTA(a, b, g) != -DELTA(b, a, g):
                    bad += 1
                if DELTA(a, b, g):
                    nz.append((a, b, g))
    print("   box 0..%d: antisymmetry failures %d ; DELTA != 0 on %d of %d types"
          % (K, bad, len(nz), (K + 1) ** 3))
    print("   DELTA support inside 0..3 box: %s"
          % [t for t in nz if max(t) <= 3])
    print("   DELTA(1,2,g) = %s (g=0..5)   DELTA(2,3,g) = %s"
          % ([DELTA(1, 2, g) for g in range(6)], [DELTA(2, 3, g) for g in range(6)]))
    print("   DELTA(1,3,g) = %s ; DELTA(2,4,g) = %s ; DELTA(3,4,g) = %s"
          % ([DELTA(1, 3, g) for g in range(6)], [DELTA(2, 4, g) for g in range(6)],
             [DELTA(3, 4, g) for g in range(6)]))
    # identity sum(L) dk = kappa_a - kappa_b on every window (own Z3 sums)
    bad1 = 0
    bad2 = 0
    cover = Counter()
    for r in R:
        fp = r["fp"]
        A, E = r["A"], r["E"]
        kap = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
        if sum(dk(*t) for t in fp) != kap[0] - kap[1]:
            bad1 += 1
        if sum(dk_ac(*t) for t in fp) != kap[0] - kap[2]:
            bad2 += 1
        M = Counter(fp)
        swapinv = all(M[t] == M.get((t[1], t[0], t[2]), 0) for t in M)
        dz = all(DELTA(*t) == 0 for t in M)
        sG = sum(W27.G(*t) for t in fp)
        sD = sum(DELTA(*t) for t in fp)
        if sG != sD:
            cover["sumG != sumDELTA"] += 1
        cover[(r["depth"], W27.cls_of(r["Us"]),
               "swapinv" if swapinv else "non-swap",
               "DELTA=0 on support" if dz else "DELTA-support nonempty",
               "sumG=0" if sG == 0 else "sumG!=0")] += 1
    print("   sum dk = kappa_a-kappa_b: %d failures over %d windows ; "
          "sum dk_ac = kappa_a-kappa_c: %d failures" % (bad1, len(R), bad2))
    for k in sorted(cover, key=str):
        print("      %-4s %-4s %-10s %-24s %-9s : %s"
              % (k[0], k[1], k[2], k[3], k[4], cover[k]))
    print("   COVERAGE: windows with (swap-invariant multiset) OR (DELTA=0 on support):")
    tot_cov = sum(v for k, v in cover.items()
                  if k[2] == "swapinv" or k[3] == "DELTA=0 on support")
    print("      %d / %d  (non-covered: %s)"
          % (tot_cov, len(R), dict((str(k), v) for k, v in cover.items()
                                   if not (k[2] == "swapinv"
                                           or k[3] == "DELTA=0 on support"))))


def Y6(R):
    print("Y6  ratio derivation + shape reduction (cut formula as e-atoms)")
    six = [r for r in R if r["depth"] == "10" and not r.get("swap", True)]
    for r in sorted(R, key=lambda z: (z["depth"], z["C"])):
        k = W27.cls_of(r["Us"])
        if k not in ("xyx", "yzz", "xyz"):
            continue
        M = Counter(r["fp"])
        if k == "xyx":
            m2, m3 = M[(1, 2, 1)], M[(2, 1, 2)]
            ok = 4 * m2 == 6 * m3
            print("   xyx  depth %-3s C=%-5d 4*M(1,2,1)=%d 6*M(2,1,2)=%d  %s  ratio %s"
                  % (r["depth"], r["C"], 4 * m2, 6 * m3, "OK" if ok else "FAIL",
                     W27.rat(m2, m3)))
        elif k == "yzz":
            m2, m3 = M[(1, 2, 2)], M[(2, 1, 1)]
            ok = 6 * m2 == 4 * m3
            print("   yzz  depth %-3s C=%-5d 6*M(1,2,2)=%d 4*M(2,1,1)=%d  %s  ratio %s"
                  % (r["depth"], r["C"], 6 * m2, 4 * m3, "OK" if ok else "FAIL",
                     W27.rat(m2, m3)))
    print("   shape reduction: carriers as single e-atoms at the six")
    for r in sorted(six, key=lambda z: z["C"]):
        Crows, Wa, Wb, Wc, fp = window_pack(r)
        M = Counter(fp)
        k = W27.cls_of(r["Us"])
        mins = minima_in(Crows, 0)
        if k == "xyx":
            W, V = Wa, Wb                     # twin pair (a,c)
            t1, t2 = (1, 2, 1), (2, 1, 2)
        else:
            W, V = Wb, Wa                     # twin pair (b,c)
            t1, t2 = (1, 2, 2), (2, 1, 1)
        A_ = W & V
        m = [y for y in mins if (A_ >> y) & 1]
        if len(m) != 1:
            print("      C=%s Min(A) not singleton: %s" % (r["C"], m))
            continue
        m = m[0]
        u = [y for y in minima_in(Crows, 1 << m) if (V & ~W) >> y & 1]
        v = [y for y in minima_in(Crows, 1 << m) if (W & ~V) >> y & 1]
        if len(u) != 1 or len(v) != 1:
            print("      C=%s B/C' generators not singletons: u=%s v=%s" % (r["C"], u, v))
            continue
        u, v = u[0], v[0]
        eu = e_of(Crows, (1 << m) | (1 << u))
        ev = e_of(Crows, (1 << m) | (1 << v))
        ch1 = chain_expand(Crows, [Wa, Wb, Wc], list(t1))
        ch2 = chain_expand(Crows, [Wa, Wb, Wc], list(t2))
        sat1 = all(p[0] == m and p[1] == u for p in ch1)
        sat2 = all(p[0] == m and p[1] == v for p in ch2)
        if k == "xyx":
            m1, m2, e1, e2 = M[t1], M[t2], eu, ev
        else:
            m1, m2, e1, e2 = M[t1], M[t2], ev, eu
        print("      C=%-5s cls=%s m=%d u=%d v=%d  M(%s)=%d = e(C\\{m,%s})=%d [%s]  "
              "M(%s)=%d = e(C\\{m,%s})=%d [%s]  saturated %s/%s  ratio %s"
              % (r["C"], k, m, u, v, t1, m1, "u" if k == "xyx" else "v", e1,
                 m1 == e1, t2, m2, "v" if k == "xyx" else "u", e2, m2 == e2,
                 sat1, sat2, W27.rat(m1, m2)))



def Y3(R):
    print("Y3  fp-support census by class")
    tab = Counter()
    for r in R:
        M = Counter(r["fp"])
        tab[(r["depth"], W27.cls_of(r["Us"]), tuple(sorted(M)))] += 1
    for k in sorted(tab, key=str):
        print("   %-3s %-4s support %-58s : %d" % (k[0], k[1], str(k[2]), tab[k]))
    print("   carrier support (G!=0) census:")
    tab2 = Counter()
    for r in R:
        M = Counter(r["fp"])
        cs = tuple(sorted(t for t in M if W27.G(*t)))
        tab2[(r["depth"], W27.cls_of(r["Us"]), cs)] += 1
    for k in sorted(tab2, key=str):
        print("   %-3s %-4s carriers %-48s : %d" % (k[0], k[1], str(k[2]), tab2[k]))


def Y4(R):
    print("Y4  G-value table + the 1:1 side")
    print("   G(1,2,g) = %s ; G(2,1,g) = %s (g=0..4)  [G(1,2,g)=2(g+1)]"
          % ([W27.G(1, 2, g) for g in range(5)], [W27.G(2, 1, g) for g in range(5)]))
    tot = Counter()
    for r in R:
        M = Counter(r["fp"])
        k = W27.cls_of(r["Us"])
        for t, cnt in M.items():
            g = W27.G(*t)
            if g:
                sw = (t[1], t[0], t[2])
                tot[(r["depth"], k, "carrier %s(%+d) x%d  swap %s x%d"
                     % (t, g, cnt, sw, M.get(sw, 0)))] += 1
    seen = Counter()
    for k, v in tot.items():
        seen[(k[0], k[1], "swap-equal" if "x%d  swap" % 0 not in k[2] else "")] += 0
    cls_eq = Counter()
    for k, v in tot.items():
        s = k[2]
        a = int(s.split("x")[1].split()[0])
        b = int(s.split("swap")[1].split("x")[1])
        cls_eq[(k[0], k[1], "1:1" if a == b else "NOT 1:1")] += v
    print("   carrier/swap count relation tally (depth, class, verdict):")
    for k in sorted(cls_eq):
        print("      %-4s %-4s %-9s : %d carrier types" % (k[0], k[1], k[2], cls_eq[k]))


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    R = None
    if which in ("Y0", "Y1", "Y2", "Y3", "Y4", "Y5", "Y6", "all"):
        R = W27.recs_all()
    for f in ("Y0", "Y1", "Y2", "Y3", "Y4", "Y5", "Y6"):
        if which in (f, "all"):
            {"Y0": Y0, "Y1": Y1, "Y2": Y2, "Y3": Y3, "Y4": Y4,
             "Y5": Y5, "Y6": Y6}[f](R)
    print("(%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
