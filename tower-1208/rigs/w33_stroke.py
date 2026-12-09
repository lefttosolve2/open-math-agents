"""Desk T (the stroke desk, 20261208) -- SHAPE-Q2 via the minima-ledger ASYMMETRY.

GP841: every number printed by THIS rig.
REUSED READ-ONLY (unmodified): w18_rgamma.py (dp_all/strip/remap/firstpos/le_list/read_bin/
up_masks), w29_census.py (recs/build/cls_of/maxexit/minimals/dk), w29_shape.py (minof/
ideals_of_size), w29_q1_twin.py (twin_ac/twin_bc/eP_del conventions), dumps w20-c1-dump-9.jsonl
+ w20-c1-dump-10.jsonl.  Integers only; no floats in any claim.  No ledger, no git.

FACES
  U0  measure first: joint tables at my door (1,907 / twins / 110 / six / 133) + the 110
      profile: regions, j-layers of Min(C), masses m0..m3, S5 slack, number of 2-ideals of A,
      pair mass P2, C1a/C1b values, kappas, |Min&OUT|
  U1  re-derivation at my door: the desk-R walk legs, the pair shells, the kappa book, and
      the balance identity (star)  sum_{Min&A}[e(b,m)-e(a,m)] = 3 sum_{Min&A}[e(a,c,m)-e(b,c,m)]
  U2  LEMMA T1 (region-antipodality) sign faces: per m in Min&A the signs of
      e(b,m)-e(a,m) and e(b,c,m)-e(a,c,m) against the four (B,C') emptiness cells;
      LEMMA T2 face: C1 ac-twin windows with exactly one of B,C' nonempty
  U3  strengthened ledger (S5 x L-R3 augmentation, level-2):
      12c >= 12 m0 + 30 P2 + 2 m1 + 4 T1'   <=>   10m1+12m2+12m3 >= 30 P2 + 4 T1'
      headroom roster on all 1,907, on the twins, on the 110, on the six
  U4  L-T1 (the m-augmented front bound for EVERY (x,y), x in D, y in C, all twins) +
      the j=0 deep floor  e(P\{y}) >= 6q(y) + 6 sum_{z in Min(C\{y})&A} e(C\{y,z})
  U5  the six: full anatomy, |A|=1 face, per-m asymmetry values, the antipodality face
Usage: python w33_stroke.py [U0|U1|U2|U3|U4|U5|all]
"""
import sys, os, json, time
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W
import w29_shape as WS
import w29_q1_twin as QT

minof = WS.minof
_EARR = {}


def earr(rows):
    a = _EARR.get(rows)
    if a is None:
        a = w18.dp_all(rows)[0]
        _EARR[rows] = a
    return a


def szs(mask):
    return bin(mask).count("1")


def reg(r):
    """A = Wa&Wb, B = Wa\\Wb, Cp = Wb\\Wa, OUT = C\\(Wa|Wb)  (C-index masks)."""
    Wa, Wb, Wc = r["W"]
    f = r["full"]
    return Wa & Wb, Wa & (f ^ Wb), Wb & (f ^ Wa), f & ~(Wa | Wb)


def swapinv(r):
    M = Counter(r["fp"])
    return all(M.get((b, a, g), 0) == v for (a, b, g), v in M.items())


def twin_ac(r):
    return r["Us"][0] == r["Us"][2]


def Dbelow(r, y):
    """tri-positions of the D-elements below the C-element y."""
    rr = r["rows"][r["kept"][y]]
    return [p for p in range(3) if (rr >> r["tri"][p]) & 1]


def ePm(r, dropD=(), dropC=()):
    """e(P \\ (D-elements by tri position) \\ (C-elements by C-index))."""
    e = earr(r["rows"])
    m = (1 << len(r["rows"])) - 1
    for p in dropD:
        m ^= 1 << r["tri"][p]
    for c in dropC:
        m ^= 1 << r["kept"][c]
    return e[m]


def qy(r, y):
    return r["eC"][r["full"] ^ (1 << y)]


def eC_del(r, cs):
    m = r["full"]
    for c in cs:
        m ^= 1 << c
    return r["eC"][m]


def minsets(r):
    """(MinC, MinA, MinB, MinCp, MinOUT) as C-index element lists."""
    A, B, Cp, OUT = reg(r)
    MinC = minof(r["Crows"], r["full"])
    return (MinC,
            [y for y in MinC if A >> y & 1],
            [y for y in MinC if B >> y & 1],
            [y for y in MinC if Cp >> y & 1],
            [y for y in MinC if OUT >> y & 1])


def minA_of(r):
    A, B, Cp, OUT = reg(r)
    return minof(r["Crows"], A)


def reg3(r):
    """A0 = Wa&Wb&Wc = the j=0 ideal (below no D-element), plus B, Cp, OUT."""
    Wa, Wb, Wc = r["W"]
    f = r["full"]
    return Wa & Wb & Wc, Wa & (f ^ Wb), Wb & (f ^ Wa), f & ~(Wa | Wb)


def ideals2(r, use_A0=True):
    """all 2-element ideals of A0 (the j=0 ideal), as pairs (min, min of A0\\{min})."""
    A = reg3(r)[0] if use_A0 else reg(r)[0]
    out = []
    for y in minof(r["Crows"], A):
        rest = A ^ (1 << y)
        for z in minof(r["Crows"], rest):
            out.append((y, z))
    return out


def masses(r):
    MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
    m = [0, 0, 0, 0]
    for y in MinC:
        m[len(Dbelow(r, y))] += qy(r, y)
    return m, MinC, MinA, MinB, MinCp, MinOUT


def P2_of(r):
    return sum(eC_del(r, [y, z]) for (y, z) in ideals2(r))


def T1p_of(r):
    """sum over y in Min(C)&B, m in Min(C)&A of e(C\\{y,m})."""
    _, MinA, MinB, _, _ = minsets(r)
    return sum(eC_del(r, [y, m]) for y in MinB for m in MinA)


def ledger(r):
    """S5 left side, and the two slack forms."""
    m, MinC, MinA, MinB, MinCp, MinOUT = masses(r)
    m0, m1, m2, m3 = m
    lhs = 0
    for y in MinC:
        db = Dbelow(r, y)
        if len(db) == 0:
            lhs += ePm(r, [], [y]) + sum(ePm(r, [x], [y]) for x in range(3))
        elif len(db) == 1:
            lhs += ePm(r, [db[0]], [y])
    slack = lhs - (12 * m0 + 2 * m1)
    return lhs, slack, (10 * m1 + 12 * m2 + 12 * m3), m


def kap(r):
    A, E = r["A"], r["E"]
    return [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]


# ------------------------------------------------------------------ U0
def U0(R):
    print("U0 measure first: joint tables + the 110 profile (GP841, own rig)")
    tw = [r for r in R if twin_ac(r)]
    six = [r for r in R if not swapinv(r)]
    print("   windows %d   ac-twins %d   non-swap-invariant %d roster %s"
          % (len(R), len(tw), len(six), sorted(r["C"] for r in six)))
    print("   by class %s" % dict(sorted(Counter(W.cls_of(r["Us"]) for r in R).items())))
    tab = Counter()
    for r in R:
        A, B, Cp, OUT = reg(r)
        tab[(twin_ac(r), swapinv(r), szs(A) >= 2)] += 1
    print("   joint (ac-twin, swapinv, |A|>=2): %s" % dict(sorted(tab.items())))
    lt2 = [r for r in tw if szs(reg(r)[0]) >= 2]
    print("   ac-twin |A|>=2: %d  roster C=%s" % (len(lt2), sorted(r["C"] for r in lt2)[:12]))
    n110 = [r for r in lt2 if W.cls_of(r["Us"]) == "xxx"]
    print("   the 110 (xxx ac-twin |A|>=2): %d   B=C'=empty: %d/%d"
          % (len(n110), sum(1 for r in n110 if reg(r)[1] == 0 and reg(r)[2] == 0), len(n110)))
    # the six
    print("   the six: cls |A| |B| |Cp| |OUT| |MinC| |MinA| |MinOUT|")
    for r in six:
        A, B, Cp, OUT = reg(r)
        MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
        print("      C=%-5d %-3s  |A|=%d |B|=%d |Cp|=%d |OUT|=%d  |MinC|=%d |MinA|=%d"
              " MinB=%d MinCp=%d MinOUT=%d"
              % (r["C"], W.cls_of(r["Us"]), szs(A), szs(B), szs(Cp), szs(OUT),
                 len(MinC), len(MinA), len(MinB), len(MinCp), len(MinOUT)))
    # profile of the 110
    print("   --- the 110 profile: n, |C|, |A|, n2 (2-ideals of A), m0,m3, slack, P2, T1', H")
    rows = []
    for r in sorted(n110, key=lambda x: x["C"]):
        A, B, Cp, OUT = reg(r)
        m, MinC, MinA, MinB, MinCp, MinOUT = masses(r)
        lhs, slack, slack2, m = ledger(r)
        P2, T1p = P2_of(r), T1p_of(r)
        n2 = len(ideals2(r))
        H = slack2 - 30 * P2 - 4 * T1p
        rows.append((r["C"], r["n"], r["nC"], szs(A), szs(OUT), n2, m[0], m[3], slack, P2, T1p,
                     H, len(MinA), len(MinOUT)))
        assert slack == slack2
    print("      C     n  |C| |A| |O| n2   m0   m3  slack   P2   T1'    H  |MinA| |MinOUT|")
    for t in rows:
        print("      %-6d %-2d %-3d %-3d %-3d %-2d %-4d %-4d %-6d %-4d %-4d %-6d %-2d %d" % t)
    Hs = [t[11] for t in rows]
    print("      headroom H = slack - 30 P2 - 4 T1' over the 110: min %d  max %d  at0 %d"
          % (min(Hs), max(Hs), sum(1 for h in Hs if h == 0)))
    # ledger identity face
    bad = 0
    for r in R:
        lhs, slack, slack2, m = ledger(r)
        if lhs != 12 * r["cc"] or slack != slack2:
            bad += 1
    print("   S5 ledger identity + slack form: %d/%d windows, failures %d" % (len(R) - bad, len(R), bad))
    # X1/X2 faces
    x1 = sum(1 for r in tw if len(minsets(r)[2]) == 0)
    x2 = sum(1 for r in tw if len(minsets(r)[3]) == 0)
    print("   at twins: Min(C)&B=empty %d/%d   Min(C)&Cp=empty %d/%d" % (x1, len(tw), x2, len(tw)))
    m0z = sum(1 for r in tw if len(minsets(r)[1]) == 0)
    print("   at twins: Min(C)&A = empty at %d windows %s"
          % (m0z, sorted(r["C"] for r in tw if len(minsets(r)[1]) == 0)[:12]))
    print("   kappas at the 110 (kap_a,kap_b,kap_c) distinct triples:",
          dict(Counter(tuple(kap(r)) for r in n110)))
    print("   C1a residual e-2E-12c at the 110:",
          dict(Counter(r["e"] - 2 * sum(r["E"]) - 12 * r["cc"] for r in n110)))


# ------------------------------------------------------------------ U1
def U1(R):
    print("U1 legs / pair shells / kappas / balance identity (star), re-derived at my door")
    tw = [r for r in R if twin_ac(r)]
    cnt = Counter()
    for r in R:
        Wa = r["W"][0]
        MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
        MinWa = [y for y in MinC if Wa >> y & 1]
        Aa, Ab, Ac = ePm(r, [0]), ePm(r, [1]), ePm(r, [2])
        Eab, Eac, Ebc = ePm(r, [0, 1]), ePm(r, [0, 2]), ePm(r, [1, 2])
        cc = r["cc"]
        legA = Eab + Eac + sum(ePm(r, [0], [m]) for m in MinA)
        legB = Eab + Ebc + sum(ePm(r, [1], [m]) for m in MinWa)
        legC = Ebc + Eac + sum(ePm(r, [2], [m]) for m in MinA)
        efull = earr(r["rows"])[(1 << len(r["rows"])) - 1]
        walk = Aa + Ab + Ac + sum(ePm(r, [], [m]) for m in MinA)
        sh_ac = cc + sum(ePm(r, [0, 2], [m]) for m in MinA) + sum(ePm(r, [0, 2], [m]) for m in MinCp)
        Wc = r["W"][2]
        MinWc = [y for y in MinC if Wc >> y & 1]
        sh_bc = cc + sum(ePm(r, [1, 2], [m]) for m in MinWa)
        sh_ab = cc + sum(ePm(r, [0, 1], [m]) for m in MinWc)
        cnt["fields_A"] += (tuple(r["A"]) == (Aa, Ab, Ac))
        cnt["fields_E"] += (tuple(r["E"]) == (Eab, Eac, Ebc))
        cnt["legA"] += (Aa == legA)
        cnt["legB"] += (Ab == legB)
        cnt["legC"] += (Ac == legC)
        cnt["walk"] += (efull == walk)
        cnt["C1a"] += (efull == 2 * (Eab + Eac + Ebc) + 12 * cc)
        cnt["sh_ac"] += (Eac == sh_ac)
        cnt["sh_bc"] += (Ebc == sh_bc)
        cnt["sh_ab"] += (Eab == sh_ab)
        k = kap(r)
        cnt["C1b"] += (k[0] == k[1] == k[2])
    n = len(R)
    for key in ("fields_A", "fields_E", "legA", "legB", "legC", "walk", "C1a", "C1b",
                "sh_ac", "sh_bc", "sh_ab"):
        print("   %-8s %d/%d" % (key, cnt[key], n))
    # the balance (star) at twins: kap_a = kap_b  ==>
    #  3(E_ac - E_bc) = sum_{Min&Wa} e(b,y) - sum_{Min&A} e(a,y)
    #  and with the shells + X1 + X2  ==>  (star)
    bad = 0
    ex = []
    for r in tw:
        Wa = r["W"][0]
        MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
        MinWa = [y for y in MinC if Wa >> y & 1]
        Eab, Eac, Ebc = ePm(r, [0, 1]), ePm(r, [0, 2]), ePm(r, [1, 2])
        L = sum(ePm(r, [1], [m]) for m in MinWa) - sum(ePm(r, [0], [m]) for m in MinA)
        Rr = 3 * (Eac - Ebc)
        if L != Rr:
            bad += 1
            if len(ex) < 4:
                ex.append((r["C"], L, Rr))
        # MinCp must be empty (X2)
    print("   kappa-balance form 3(E_ac-E_bc) = sum_{Min&Wa}e(b,y)-sum_{Min&A}e(a,y): %d/%d twins"
          % (len(tw) - bad, len(tw)))
    for t in ex:
        print("      FAIL C=%d L=%d R=%d" % t)
    bad2 = 0
    for r in tw:
        MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
        assert MinCp == [] and MinB == []
        D1 = sum(ePm(r, [1], [m]) - ePm(r, [0], [m]) for m in MinA)
        D2 = 3 * sum(ePm(r, [0, 2], [m]) - ePm(r, [1, 2], [m]) for m in MinA)
        if D1 != D2:
            bad2 += 1
    print("   (star) sum_{Min&A}[e(b,m)-e(a,m)] = 3 sum_{Min&A}[e(a,c,m)-e(b,c,m)]:"
          " %d/%d twins, failures %d" % (len(tw) - bad2, len(tw), bad2))
    both0 = sum(1 for r in tw
                if all(ePm(r, [1], [m]) == ePm(r, [0], [m]) for m in minsets(r)[1]))
    print("   twins with e(a,m)=e(b,m) for every m in Min&A: %d/%d" % (both0, len(tw)))


# ------------------------------------------------------------------ U2
def U2(R):
    print("U2 LEMMA T1 sign faces + LEMMA T2 antipodality face (twins)")
    tw = [r for r in R if twin_ac(r)]
    cells = Counter()
    viol = []
    signs = Counter()
    for r in tw:
        A, B, Cp, OUT = reg(r)
        MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
        cell = (B == 0, Cp == 0)
        s = []
        for m in MinA:
            d1 = ePm(r, [1], [m]) - ePm(r, [0], [m])
            d2 = ePm(r, [1, 2], [m]) - ePm(r, [0, 2], [m])
            s.append((d1, d2))
        # T1 predictions
        if B == 0 and Cp == 0:
            ok = all(d1 == 0 and d2 == 0 for d1, d2 in s)
        elif B == 0 and Cp != 0:
            ok = all(d1 < 0 and d2 < 0 for d1, d2 in s)
        elif B != 0 and Cp == 0:
            ok = all(d1 > 0 and d2 > 0 for d1, d2 in s)
        else:
            ok = True
        cells[(cell, len(MinA) > 0, ok)] += 1
        if not ok:
            viol.append((r["C"], W.cls_of(r["Us"]), szs(B), szs(Cp), s[:3]))
        for d1, d2 in s:
            signs[((B == 0), (Cp == 0), (d1 > 0) - (d1 < 0), (d2 > 0) - (d2 < 0))] += 1
    print("   cells (B empty, Cp empty) x (Min&A nonempty) x (T1 predictions hold): count")
    for k in sorted(cells):
        print("      B=%s Cp=%s MinA>0=%s T1ok=%s : %d" % (k[0][0], k[0][1], k[1], k[2], cells[k]))
    print("   T1 violations: %d" % len(viol))
    for t in viol[:8]:
        print("      C=%d cls=%s |B|=%d |Cp|=%d s=%s" % t)
    print("   sign census (Bempty, Cpempty, sign d1, sign d2): count")
    for k in sorted(signs):
        print("      %-5s %-5s d1=%-2d d2=%-2d : %d" % (k[0], k[1], k[2], k[3], signs[k]))
    one = [r for r in tw if (reg(r)[1] == 0) != (reg(r)[2] == 0)]
    print("   T2 FACE: ac-twin windows with EXACTLY ONE of B,Cp nonempty: %d %s"
          % (len(one), [(r["C"], W.cls_of(r["Us"])) for r in one][:8]))
    both = [r for r in tw if reg(r)[1] != 0 and reg(r)[2] != 0]
    print("   ac-twin windows with BOTH B,Cp nonempty: %d roster %s"
          % (len(both), sorted(r["C"] for r in both)))
    print("   ... of those, |A|>=2 (SHAPE-Q2 counterexample class): %d %s"
          % (sum(1 for r in both if szs(reg(r)[0]) >= 2),
             sorted(r["C"] for r in both if szs(reg(r)[0]) >= 2)))
    for r in both:
        MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
        d1 = [ePm(r, [1], [m]) - ePm(r, [0], [m]) for m in MinA]
        d2 = [ePm(r, [1, 2], [m]) - ePm(r, [0, 2], [m]) for m in MinA]
        print("      C=%-5d cls=%-3s |A|=%d |B|=%d |Cp|=%d |MinA|=%d sum_d1=%d sum_d2=%d"
              " d1=%s d2=%s  (star: sum_d1 == -3*sum_d2 -> %s)"
              % (r["C"], W.cls_of(r["Us"]), szs(reg(r)[0]), szs(reg(r)[1]), szs(reg(r)[2]),
                 len(MinA), sum(d1), sum(d2), d1, d2, sum(d1) == -3 * sum(d2)))


# ------------------------------------------------------------------ U3
def U3(R):
    print("U3 strengthened ledger: 12c >= 12 m0 + 30 P2 + 2 m1 + 4 T1'  (headroom H)")
    tw = [r for r in R if twin_ac(r)]
    bad = []
    hs = []
    for r in R:
        m, MinC, MinA, MinB, MinCp, MinOUT = masses(r)
        m0, m1, m2, m3 = m
        P2, T1p = P2_of(r), T1p_of(r)
        H = 12 * r["cc"] - (12 * m0 + 30 * P2 + 2 * m1 + 4 * T1p)
        hs.append((r["C"], W.cls_of(r["Us"]), twin_ac(r), szs(reg(r)[0]) >= 2, H, P2, m3, T1p,
                   swapinv(r)))
        if H < 0:
            bad.append((r["C"], W.cls_of(r["Us"]), m, P2, T1p, 12 * r["cc"], H))
    print("   windows %d   violations (H<0): %d" % (len(R), len(bad)))
    for t in bad[:6]:
        print("      FAIL C=%d cls=%s m=%s P2=%d T1'=%d 12c=%d H=%d" % t)
    def stats(sel, lab):
        v = [h for (C, cls, t, a2, h, P2, m3, T1p, sw) in hs
             if sel(C, cls, t, a2, P2, m3, T1p, sw)]
        print("   %-34s n=%-6d minH=%-8d maxH=%-9d at0=%d atMin=%d"
              % (lab, len(v), min(v) if v else 0, max(v) if v else 0,
                 sum(1 for x in v if x == 0), sum(1 for x in v if x == min(v)) if v else 0))
    stats(lambda C, cls, t, a2, P2, m3, T1p, sw: True, "ALL 1,907 windows")
    stats(lambda C, cls, t, a2, P2, m3, T1p, sw: t, "ac-twins 1,839")
    stats(lambda C, cls, t, a2, P2, m3, T1p, sw: t and a2, "ac-twin |A|>=2 (the 110)")
    stats(lambda C, cls, t, a2, P2, m3, T1p, sw: (not t) and a2, "non-twin |A|>=2 (xxy/xyz)")
    stats(lambda C, cls, t, a2, P2, m3, T1p, sw: not sw, "the six (non-swap-invariant)")
    print("   at the 110 the headroom face is 12 m3 - 30 P2 - 4 T1' (m1=m2=0):")
    print("   min ratio m3/P2 over twins with P2>0:",
          min(m3 / P2 for (C, cls, t, a2, H, P2, m3, T1p, sw) in hs if P2 > 0 and t))
    print("   the inequality at twins is 12 m3 >= 30 P2 + 4 T1', i.e. m3 >= (5/2) P2 + T1'/3")
    print("   so 2*m3 >= 5*P2 (dropping T1'): violations:",
          sum(1 for (C, cls, t, a2, H, P2, m3, T1p, sw) in hs if t and 2 * m3 < 5 * P2))


# ------------------------------------------------------------------ U4
def U4(R):
    print("U4 L-T1 augmented front bound for every (x,y) at twins + the deep j=0 floor")
    tw = [r for r in R if twin_ac(r)]
    pairs = 0
    fail = []
    pairs2 = 0
    fail2 = []
    for r in tw:
        A = reg(r)[0]
        n = len(r["rows"])
        fullP = (1 << n) - 1
        MinC0 = minof(r["Crows"], r["full"])
        Dm = 0
        for t in r["tri"]:
            Dm |= 1 << t
        for y in range(r["nC"]):
            yP = r["kept"][y]
            for x in range(3):
                # minima of P \\ {x,y} that lie in C
                ms = []
                rest = fullP ^ (1 << r["tri"][x]) ^ (1 << yP)
                for z in range(r["nC"]):
                    if z == y:
                        continue
                    zP = r["kept"][z]
                    if r["rows"][zP] & rest == 0:
                        ms.append(z)
                bound = 2 * qy(r, y) + 4 * sum(eC_del(r, [y, m]) for m in ms)
                got = ePm(r, [x], [y])
                pairs += 1
                if got < bound:
                    fail.append((r["C"], x, y, got, bound))
            # deep j=0 floor: e(P\{y}) >= 6q(y) + 6 sum_{z in Min(C\{y})&A} e(C\{y,z})
            if (A >> y & 1) and (y in MinC0):
                zs = minof(r["Crows"], (r["full"] ^ (1 << y)) & A)
                bound = 6 * qy(r, y) + 6 * sum(eC_del(r, [y, z]) for z in zs)
                got = ePm(r, [], [y])
                pairs2 += 1
                if got < bound:
                    fail2.append((r["C"], y, got, bound))
    print("   (x,y) augmented bound: %d pairs, violations %d" % (pairs, len(fail)))
    for t in fail[:6]:
        print("      FAIL C=%d x=%d y=%d e=%d bound=%d" % t)
    print("   deep j=0 floor e(P\\{y}) >= 6q + 6*Min(C\\{y})&A mass: %d pairs, violations %d"
          % (pairs2, len(fail2)))
    for t in fail2[:6]:
        print("      FAIL C=%d y=%d e=%d bound=%d" % t)
    # measured Q(y) = e(P\{a,y})/q(y) census at twins, by region
    qtab = {}
    for r in tw:
        _, MinA, MinB, MinCp, MinOUT = minsets(r)
        regmap = {}
        for y in MinA:
            regmap[y] = "A"
        for y in MinOUT:
            regmap[y] = "OUT"
        for y, g in regmap.items():
            for x in range(3):
                qtab.setdefault((g, x), []).append((ePm(r, [x], [y]), qy(r, y)))
    for k in sorted(qtab):
        v = qtab[k]
        rs = sorted(set(e // q for e, q in v if q and e % q == 0))
        print("   region %-4s x=%d: pairs %d  min ratio %.4f  max ratio %.4f  integral ratios %s"
              % (k[0], k[1], len(v), min(e / q for e, q in v), max(e / q for e, q in v), rs[:12]))


# ------------------------------------------------------------------ U5
def U5(R):
    print("U5 the six: anatomy + |A|=1 + per-m asymmetry + antipodality")
    six = [r for r in R if not swapinv(r)]
    for r in sorted(six, key=lambda x: x["C"]):
        A, B, Cp, OUT = reg(r)
        MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
        m, *_ = masses(r)
        lhs, slack, slack2, m = ledger(r)
        n2 = ideals2(r)
        print("  --- C=%d cls=%s n=%d |C|=%d e=%d c=%d A=%s E=%s kap=%s"
              % (r["C"], W.cls_of(r["Us"]), r["n"], r["nC"], r["e"], r["cc"], r["A"], r["E"],
                 tuple(kap(r))))
        print("      rows=%s tri=%s kept=%s" % (list(r["rows"]), list(r["tri"]), list(r["kept"])))
        print("      |A|=%d |B|=%d |Cp|=%d |OUT|=%d  Min(C)=%s MinA=%s MinOUT=%s"
              % (szs(A), szs(B), szs(Cp), szs(OUT), MinC, MinA, MinOUT))
        print("      2-ideals of A: %d %s   m=(m0,m1,m2,m3)=%s  slack=%d (=12 m3: %s)"
              % (len(n2), n2, m, slack, slack == 12 * m[3]))
        for mm in MinA:
            print("        m=%d: e(a,m)=%d e(b,m)=%d  d1=%d | e(a,c,m)=%d e(b,c,m)=%d d2=%d"
                  " | e(y)=%d q=%d"
                  % (mm, ePm(r, [0], [mm]), ePm(r, [1], [mm]),
                     ePm(r, [1], [mm]) - ePm(r, [0], [mm]),
                     ePm(r, [0, 2], [mm]), ePm(r, [1, 2], [mm]),
                     ePm(r, [1, 2], [mm]) - ePm(r, [0, 2], [mm]),
                     ePm(r, [], [mm]), qy(r, mm)))
        for u in MinOUT:
            print("        u=%d (OUT): q=%d  e(a,u)=%d e(b,u)=%d e(c,u)=%d  j=%d"
                  % (u, qy(r, u), ePm(r, [0], [u]), ePm(r, [1], [u]), ePm(r, [2], [u]),
                     len(Dbelow(r, u))))
        print("      swapinv=%s  twin_ac=%s  |A|=%d  SHAPE-Q2 claim |A|=1: %s"
              % (swapinv(r), twin_ac(r), szs(A), szs(A) == 1))
    proper = [r for r in R if twin_ac(r) and (reg(r)[1] != 0 or reg(r)[2] != 0)]
    print("   all proper ac-twin C1 windows (|P|<=10 corpus): %d roster %s with |A|=%s"
          % (len(proper), sorted(r["C"] for r in proper),
             [szs(reg(r)[0]) for r in sorted(proper, key=lambda x: x["C"])]))


# ------------------------------------------------------------------ U6
def minP_del(r, dropD, dropC):
    """C-elements minimal in P \\ (D by tri position) \\ (C by C-index)."""
    n = len(r["rows"])
    m = (1 << n) - 1
    for p in dropD:
        m ^= 1 << r["tri"][p]
    for c in dropC:
        m ^= 1 << r["kept"][c]
    out = []
    for z in range(r["nC"]):
        zP = r["kept"][z]
        if (m >> zP) & 1 and (r["rows"][zP] & m) == 0:
            out.append(z)
    return out


def ledgerbook(r):
    """full augmented floor F of the S5 left side, with the complete minima-of-P\\{x,y}
       m-sets, and the term-by-term mass book."""
    A, B, Cp, OUT = reg(r)
    MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
    m0 = m1 = m2 = m3 = 0
    F = 0
    Asum = Bsum = Cpsum = Tfull = 0
    lhs = 0
    for y in MinC:
        db = Dbelow(r, y)
        q = qy(r, y)
        j = len(db)
        if j == 0:
            m0 += q
        elif j == 1:
            m1 += q
        elif j == 2:
            m2 += q
        else:
            m3 += q
        if j == 0:
            S0 = minP_del(r, [], [y])
            SA = sum(eC_del(r, [y, z]) for z in S0)
            Asum += sum(eC_del(r, [y, z]) for z in S0 if A >> z & 1)
            Bsum += sum(eC_del(r, [y, z]) for z in S0 if B >> z & 1)
            Cpsum += sum(eC_del(r, [y, z]) for z in S0 if Cp >> z & 1)
            F += 6 * q + 18 * SA
            terms = ePm(r, [], [y])
            for x in range(3):
                Sx = minP_del(r, [x], [y])
                SX = sum(eC_del(r, [y, z]) for z in Sx)
                Tfull += SX
                F += 2 * q + 4 * SX
                terms += ePm(r, [x], [y])
            lhs += terms
        elif j == 1:
            x = db[0]
            Sx = minP_del(r, [x], [y])
            SX = sum(eC_del(r, [y, z]) for z in Sx)
            Tfull += SX
            F += 2 * q + 4 * SX
            lhs += ePm(r, [x], [y])
    return dict(F=F, lhs=lhs, m=(m0, m1, m2, m3), A=Asum, B=Bsum, Cp=Cpsum, T=Tfull,
                G=12 * r["cc"] - F)


def U6(R):
    print("U6 full augmented ledger: 12c >= F  (F = front + m-augmented floors, full m-sets)")
    tw = [r for r in R if twin_ac(r)]
    n110 = [r for r in tw if szs(reg(r)[0]) >= 2]
    six = [r for r in R if not swapinv(r)]
    viol = []
    Gs = {}
    for r in R:
        b = ledgerbook(r)
        if b["lhs"] != 12 * r["cc"]:
            print("   S5 RECHECK FAIL C=%d lhs=%d 12c=%d" % (r["C"], b["lhs"], 12 * r["cc"]))
        if b["G"] < 0:
            viol.append((r["C"], W.cls_of(r["Us"]), twin_ac(r), b))
        Gs[r["C"]] = Gs.get(r["C"], []) + [(id(r), b["G"], b)]
    def face(sel, lab, key):
        vals = [b["G"] for r in R if sel(r) for (i, g, b) in Gs[r["C"]] if id(r) == i]
        print("   %-34s n=%-5d minG=%-7d maxG=%-8d #G=0: %d" %
              (lab, len(vals), min(vals) if vals else 0, max(vals) if vals else 0,
               sum(1 for v in vals if v == 0)))
    print("   violations of 12c >= F: %d" % len(viol))
    for t in viol[:6]:
        print("      FAIL C=%d cls=%s twin=%s book=%s" % (t[0], t[1], t[2], t[3]))
    face(lambda r: True, "ALL 1,907", "G")
    face(lambda r: twin_ac(r), "ac-twins 1,839", "G")
    face(lambda r: twin_ac(r) and szs(reg(r)[0]) >= 2, "ac-twin |A|>=2 (the 110)", "G")
    face(lambda r: twin_ac(r) and szs(reg(r)[0]) == 1 and reg(r)[1] == 0 and reg(r)[2] == 0,
         "ac-twin |A|=1 B=Cp=empty", "G")
    face(lambda r: r["C"] in (702, 750, 815, 847, 942, 923), "the six", "G")
    print("   --- the six: full book (m, A-layer, B-layer, Cp-layer, T', G)")
    for r in sorted(six, key=lambda x: x["C"]):
        b = ledgerbook(r)
        print("      C=%-5d %-3s m=%s A=%-4d B=%-4d Cp=%-4d T=%-4d G=%-5d  12c=%d F=%d"
              % (r["C"], W.cls_of(r["Us"]), b["m"], b["A"], b["B"], b["Cp"], b["T"], b["G"],
                 12 * r["cc"], b["F"]))
    print("   --- the 110: full book (all have B=Cp=0 so Bsum=Cpsum=0 expected)")
    bad = 0
    for r in n110:
        b = ledgerbook(r)
        if b["B"] != 0 or b["Cp"] != 0:
            bad += 1
    print("      110 with nonzero B-layer or Cp-layer mass: %d/110" % bad)
    G110 = [ledgerbook(r)["G"] for r in n110]
    print("      G at the 110: min %d max %d #0 %d roster(nonzero) %s"
          % (min(G110), max(G110), sum(1 for g in G110 if g == 0),
             sorted((r["C"], ledgerbook(r)["G"]) for r in n110 if ledgerbook(r)["G"]))[:6])
    return Gs


# ------------------------------------------------------------------ U7
def U7(R):
    print("U7 closure test: the exact margin the target configuration must beat")
    tw = [r for r in R if twin_ac(r)]
    print("   at ac-twins with (X1)(X2):  F = 12 m0 + 18 P2 + 4*(3 P2 + MB) = 12 m0 + 30 P2 + 4 MB")
    print("   (S_a = S_c = the A-layer mass, S_b = A-layer + B-boundary; the C'-boundary needs")
    print("   BOTH a and c removed -> coefficient 0 in the S5 ledger, it pays in the pair shells)")
    print("   so  G = 12c - F = 12 m3 - 30 P2 - 4 MB   (MB = the B-boundary mass)")
    tab = Counter()
    rows = []
    for r in tw:
        b = ledgerbook(r)
        (m0, m1, m2, m3) = b["m"]
        P2 = P2_of(r)
        T1p = T1p_of(r)
        pred = 30 * P2 + 22 * b["B"] + 18 * b["Cp"] + 4 * T1p + 12 * m0 + 2 * m1
        cell = (szs(reg(r)[0]) >= 2, reg(r)[1] != 0, reg(r)[2] != 0)
        tab[(cell, b["G"] == 0)] += 1
        rows.append((r["C"], W.cls_of(r["Us"]), szs(reg(r)[0]), szs(reg(r)[1]), szs(reg(r)[2]),
                     m0, m3, P2, b["A"], b["B"], b["Cp"], b["T"], b["G"], 12 * r["cc"] - pred))
    print("   cells (|A|>=2, B<>0, Cp<>0) x (G==0): count")
    for k in sorted(tab):
        print("      |A|>=2=%-5s B=%-5s Cp=%-5s G=0=%-5s : %d" % (k[0][0], k[0][1], k[0][2], k[1], tab[k]))
    print("   rows with B<>0 or Cp<>0 (the proper twins):")
    for t in sorted(rows):
        if t[3] or t[4]:
            print("      C=%-5d %-3s |A|=%d |B|=%d |Cp|=%d m0=%-4d m3=%-4d P2=%-4d A=%-4d B=%-4d"
                  " Cp=%-4d T=%-4d G=%-6d margin(12c-pred)=%d" % t)
    print("   saturation census over ALL 1,907: G==0 by (twin, |A|>=2, B<>0|Cp<>0)")
    s = Counter()
    for r in R:
        b = ledgerbook(r)
        s[(twin_ac(r), szs(reg(r)[0]) >= 2, reg(r)[1] != 0 or reg(r)[2] != 0, b["G"] == 0)] += 1
    for k in sorted(s):
        print("      twin=%-5s |A|>=2=%-5s proper=%-5s G=0=%-5s : %d" % (k[0], k[1], k[2], k[3], s[k]))


# ------------------------------------------------------------------ U9
def layers(r, m):
    """the three boundary layers above a single minimum m in A:
       L_A  = Min(C\\{m}) & A   (no D-predecessor, C-preds subseteq {m})
       L_B  = {y0 in B : preds_P(y0) subseteq {b, m}}
       L_Cp = {z in Cp: preds_P(z)  subseteq {a, c, m}}   (at a twin Cp = ua\\ub = uc\\ub)"""
    A, B, Cp, OUT = reg(r)
    n = len(r["rows"])
    fullP = (1 << n) - 1
    tri = r["tri"]
    mA = r["kept"][m]
    LA = [z for z in minof(r["Crows"], (r["full"] ^ (1 << m)) & A)]
    LB = []
    LC = []
    for z in range(r["nC"]):
        if z == m:
            continue
        zP = r["kept"][z]
        if B >> z & 1 and (r["rows"][zP] & (fullP ^ (1 << tri[1]) ^ (1 << mA))) == 0:
            LB.append(z)
        if Cp >> z & 1 and (r["rows"][zP] & (fullP ^ (1 << tri[0]) ^ (1 << tri[2]) ^ (1 << mA))) == 0:
            LC.append(z)
    return LA, LB, LC


def U9(R):
    print("U9 level-2 asymmetry book at twins (exact recursions + the coefficient book)")
    tw = [r for r in R if twin_ac(r)]
    bad_rec = 0
    bad_book = 0
    bad_auto = 0
    rows = []
    for r in tw:
        MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
        MC2 = MB2 = 0
        MB1 = MC1 = 0
        pair = 0
        for m in MinA:
            LA, LB, LC = layers(r, m)
            eac = ePm(r, [0, 2], [m])
            ebc = ePm(r, [1, 2], [m])
            rec_ac = qy(r, m) + sum(ePm(r, [0, 2], [m, z]) for z in LA + LC)
            rec_bc = qy(r, m) + sum(ePm(r, [1, 2], [m, z]) for z in LA + LB)
            if eac != rec_ac or ebc != rec_bc:
                bad_rec += 1
            MC2 += sum(ePm(r, [0, 2], [m, z]) for z in LC)
            MB2 += sum(ePm(r, [1, 2], [m, z]) for z in LB)
            MC1 += sum(eC_del(r, [m, z]) for z in LC)
            MB1 += sum(eC_del(r, [m, z]) for z in LB)
            pair += sum(ePm(r, [0, 2], [m, z]) - ePm(r, [1, 2], [m, z]) for z in LA)
        d1 = sum(ePm(r, [1], [m]) - ePm(r, [0], [m]) for m in MinA)
        d2 = sum(ePm(r, [1, 2], [m]) - ePm(r, [0, 2], [m]) for m in MinA)
        if d1 != 3 * (MC2 - MB2 + pair):
            bad_book += 1
        # (a c) automorphism face: e(a,S) = e(c,S), E_ab = E_bc
        if ePm(r, [0]) != ePm(r, [2]) or ePm(r, [0, 1]) != ePm(r, [1, 2]):
            bad_auto += 1
        A, B, Cp, OUT = reg(r)
        rows.append((r["C"], W.cls_of(r["Us"]), szs(A), szs(B), szs(Cp), d1, d2, MB1, MC1,
                     MB2, MC2, pair, 12 * masses(r)[0][3]))
    print("   exact recursion e(a,c,m)/e(b,c,m) at level 2: failures %d (over all m of all twins)"
          % bad_rec)
    print("   book identity d1sum = 3*(MC2 - MB2 + pairsum): failures %d / %d twins"
          % (bad_book, len(tw)))
    print("   (a c) automorphism face e(a,S)=e(c,S) and E_ab=E_bc: failures %d / %d twins"
          % (bad_auto, len(tw)))
    print("   rows with B<>0 or Cp<>0 (proper twins): C cls |A| |B| |Cp| d1 d2 MB1 MC1 MB2 MC2 pair 12m3")
    for t in sorted(rows):
        if t[3] or t[4]:
            print("      C=%-5d %-3s %d %d %d  d1=%-5d d2=%-5d MB1=%-4d MC1=%-4d MB2=%-4d"
                  " MC2=%-4d pair=%-5d 12m3=%d" % t)
    nz = [t for t in rows if t[7] or t[8] or t[9] or t[10]]
    print("   twins with any nonzero boundary mass (MB1,MC1,MB2,MC2): %d %s"
          % (len(nz), [t[0] for t in nz][:12]))
    print("   boundary-mass ratio face at proper twins: 2*MC1 vs 3*MB1 and 2*MC2 vs 3*MB2")
    for t in sorted(rows):
        if t[3] or t[4]:
            print("      C=%-5d MB1=%-4d MC1=%-4d  2MC1-3MB1=%-4d | MB2=%-4d MC2=%-4d"
                  " 2MC2-3MB2=%-4d" % (t[0], t[7], t[8], 2 * t[8] - 3 * t[7], t[9], t[10],
                                        2 * t[10] - 3 * t[9]))


# ------------------------------------------------------------------ U10
def relab(r, perm):
    """relabel the D-elements: new position i carries the old D at position perm[i]."""
    d = dict(r)
    d["tri"] = tuple(r["tri"][i] for i in perm)
    d["Us"] = tuple(r["Us"][i] for i in perm)
    d["W"] = tuple(r["W"][i] for i in perm)
    d["fp"] = [tuple(t[i] for i in perm) for t in r["fp"]]
    d["A"] = tuple(r["A"][i] for i in perm)
    E = r["E"]                      # (E_ab, E_ac, E_bc)
    pair = {(0, 1): 0, (0, 2): 1, (1, 2): 2}
    inv = {v: k for k, v in pair.items()}
    newE = []
    for eidx in range(3):
        i, j = inv[eidx]
        oi, oj = perm[i], perm[j]
        newE.append(E[pair[(min(oi, oj), max(oi, oj))]])
    d["E"] = tuple(newE)
    return d


PERMS = {"ac (pair a,c, middle b)": (0, 1, 2),
         "ab (pair a,b, middle c)": (0, 2, 1),
         "bc (pair b,c, middle a)": (1, 0, 2)}


def U10(R):
    print("U10 the suite under ALL THREE twin conventions (the union the stroke must cover)")
    for lab, perm in sorted(PERMS.items()):
        Rc = [relab(r, perm) for r in R]
        tw = [r for r in Rc if twin_ac(r)]
        org = {id(c): o for c, o in zip(Rc, R)}
        tab = Counter()
        viol1 = viol2 = viol3 = viol4 = 0
        signs = Counter()
        Gs = []
        for r in tw:
            A, B, Cp, OUT = reg(r)
            MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
            tab["twin"] += 1
            if szs(A) >= 2:
                tab["a2"] += 1
                if B or Cp:
                    tab["shapeviol"] += 1
            if bool(B) != bool(Cp):
                tab["one"] += 1
                if not MinB and not MinCp and MinA:
                    tab["one_X1X2_MinA"] += 1
            if not MinB and not MinCp and MinA:
                tab["X12"] += 1
                cell = (bool(B), bool(Cp))
                for m in MinA:
                    d1 = ePm(r, [1], [m]) - ePm(r, [0], [m])
                    d2 = ePm(r, [1, 2], [m]) - ePm(r, [0, 2], [m])
                    signs[(cell, (d1 > 0) - (d1 < 0), (d2 > 0) - (d2 < 0))] += 1
                    if cell == (False, False) and (d1 or d2):
                        viol1 += 1
                    if cell == (True, False) and not (d1 > 0 and d2 > 0):
                        viol2 += 1
                    if cell == (False, True) and not (d1 < 0 and d2 < 0):
                        viol3 += 1
                if sum(ePm(r, [1], [m]) - ePm(r, [0], [m]) for m in MinA) != \
                   -3 * sum(ePm(r, [1, 2], [m]) - ePm(r, [0, 2], [m]) for m in MinA):
                    viol4 += 1
            b = ledgerbook(r)
            if b["G"] < 0:
                tab["ledviol"] += 1
            Gs.append((b["G"], szs(A) >= 2, bool(B) or bool(Cp)))
            if ePm(r, [0]) != ePm(r, [2]) or ePm(r, [0, 1]) != ePm(r, [1, 2]):
                tab["autoviol"] += 1
        print("  --- convention %s" % lab)
        print("      twins %d  |A|>=2 %d  SHAPE-Q2 counterexamples (|A|>=2 & B|Cp) %d"
              % (tab["twin"], tab["a2"], tab["shapeviol"]))
        print("      exactly one of B,Cp nonempty: %d   of these with (X1)(X2)+MinA: %d"
              % (tab["one"], tab["one_X1X2_MinA"]))
        print("      windows with (X1)(X2) and Min&A nonempty: %d   T1 violations %d/%d/%d"
              "   balance failures %d   ledger G<0: %d   (a c)-automorphism failures %d"
              % (tab["X12"], viol1, viol2, viol3, viol4, tab["ledviol"], tab["autoviol"]))
        print("      sign census (B,Cp emptiness; sgn d1; sgn d2): %s"
              % dict(sorted(signs.items())))
        print("      ledger G==0 count %d/%d  minG %d  (G==0 & |A|>=2: %d ; G==0 & proper: %d)"
              % (sum(1 for g, a2, pr in Gs if g == 0), len(Gs), min(g for g, a2, pr in Gs),
                 sum(1 for g, a2, pr in Gs if g == 0 and a2),
                 sum(1 for g, a2, pr in Gs if g == 0 and pr)))
    print("   swap-invariance / diagonality face per convention (alpha=beta pointwise at ab-twins):")
    for lab, perm in sorted(PERMS.items()):
        Rc = [relab(r, perm) for r in R]
        tw = [r for r in Rc if twin_ac(r)]
        diag = sum(1 for r in tw if all(t[0] == t[2] for t in r["fp"]))
        print("      %-28s twins %d  pointwise alpha=gamma(new labels) %d/%d" % (lab, len(tw), diag, len(tw)))


# ------------------------------------------------------------------ U11
def U11(R):
    print("U11 the level-2 boundary book in ALL THREE conventions (the union of proper twins)")
    tot = Counter()
    for lab, perm in sorted(PERMS.items()):
        Rc = [relab(r, perm) for r in R]
        tw = [r for r in Rc if twin_ac(r)]
        for r in tw:
            MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
            if MinB or MinCp or not MinA:
                continue
            A, B, Cp, OUT = reg(r)
            MB1 = MC1 = MB2 = MC2 = pair = 0
            ok = True
            for m in MinA:
                LA, LB, LC = layers(r, m)
                MC2 += sum(ePm(r, [0, 2], [m, z]) for z in LC)
                MB2 += sum(ePm(r, [1, 2], [m, z]) for z in LB)
                MC1 += sum(eC_del(r, [m, z]) for z in LC)
                MB1 += sum(eC_del(r, [m, z]) for z in LB)
                pair += sum(ePm(r, [0, 2], [m, z]) - ePm(r, [1, 2], [m, z]) for z in LA)
            d1 = sum(ePm(r, [1], [m]) - ePm(r, [0], [m]) for m in MinA)
            d2 = sum(ePm(r, [1, 2], [m]) - ePm(r, [0, 2], [m]) for m in MinA)
            m0, m1, m2, m3 = masses(r)[0]
            bal = (d1 == -3 * d2) and (d1 == 3 * (MC2 - MB2 + pair))
            prop = bool(B) or bool(Cp)
            tot["twins_" + lab] += 1
            tot["prop_" + lab] += prop
            tot["bal_ok"] += bal
            tot["law_ok_" + lab] += (2 * MC1 == 3 * MB1 and 2 * MC2 == 3 * MB2)
            tot["law_nonzero_" + lab] += (MB1 or MC1)
            if prop:
                tot["prop_MB_eq_23m3_" + lab] += (3 * MB1 == 2 * m3)
                tot["prop_d1_eq_m3_" + lab] += (d1 == m3)
                tot["prop_G_pos_" + lab] += (12 * m3 - 30 * sum(eC_del(r, [y, z]) for (y, z)
                                                                in ideals2(r))
                                             - 4 * MB1 > 0)
                print("      %-3s C=%-5d cls=%-3s |A|=%d |B|=%d |Cp|=%d m3=%-4d MB1=%-4d MC1=%-4d"
                      " MB2=%-4d MC2=%-4d d1=%-5d d2=%-5d 2MC1-3MB1=%-4d 3MB1-2m3=%-4d bal=%s"
                      % (lab[:2], r["C"], W.cls_of(r["Us"]), szs(reg(r)[0]), szs(B), szs(Cp),
                         m3, MB1, MC1, MB2, MC2, d1, d2, 2 * MC1 - 3 * MB1, 3 * MB1 - 2 * m3, bal))
    print("   totals:", dict(sorted(tot.items())))


# ------------------------------------------------------------------ U12
def U12(R):
    print("U12 the coexistence census: 2-ideal mass P2 vs boundary mass MB, all conventions")
    tot = Counter()
    ratios = []
    for lab, perm in sorted(PERMS.items()):
        Rc = [relab(r, perm) for r in R]
        tw = [r for r in Rc if twin_ac(r)]
        for r in tw:
            MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
            A, B, Cp, OUT = reg(r)
            MB1 = MC1 = 0
            for m in MinA:
                LA, LB, LC = layers(r, m)
                MB1 += sum(eC_del(r, [m, z]) for z in LB)
                MC1 += sum(eC_del(r, [m, z]) for z in LC)
            P2 = P2_of(r)
            m0, m1, m2, m3 = masses(r)[0]
            tot["twin_" + lab] += 1
            tot["both_" + lab] += (1 if (P2 > 0 and (MB1 or MC1)) else 0)
            tot["P2pos_" + lab] += (1 if P2 > 0 else 0)
            tot["MBpos_" + lab] += (1 if (MB1 or MC1) else 0)
            tot["G0_" + lab] += (1 if 12 * m3 == 30 * P2 + 4 * MB1 else 0)
            if P2 > 0:
                ratios.append((lab[:2], r["C"], m3, P2, MB1, MC1, Fraction(m3, P2),
                               bool(B) or bool(Cp)))
    print("   windows with BOTH a 2-ideal mass (P2>0) and boundary mass (MB1|MC1>0):")
    print("      %s" % dict(sorted(k for k in tot.items())))
    mn = min(t[6] for t in ratios)
    print("   min ratio m3/P2 over windows with P2>0: %s   (count of ratios at min: %d)"
          % (mn, sum(1 for t in ratios if t[6] == mn)))
    print("   windows with P2>0 and B|Cp nonempty (the SHAPE-Q2 target cell): %d"
          % sum(1 for t in ratios if t[7]))
    print("   conditional ratio face (Lemma T5): the boundary law MB=(2/3)m3 + LED-T force")
    print("      m3 >= (45/14) P2 = %s ; measured max ratio among |A|>=2 twin windows: %s"
          % (str(Fraction(45, 14)), str(max(t[6] for t in ratios))))


# ------------------------------------------------------------------ U13
def dedup(R):
    seen = set()
    out = []
    for r in R:
        k = (tuple(r["rows"]), r["C"], tuple(r["tri"]))
        if k in seen:
            continue
        seen.add(k)
        out.append(r)
    return out


def U13(R):
    print("U13 INVENTORY: record-check counts vs DISTINCT windows (dump9 is cumulative)")
    D = dedup(R)
    print("   records %d   distinct (rows,C,tri) %d   duplicates dropped %d"
          % (len(R), len(D), len(R) - len(D)))
    print("   per depth records %s" % dict(sorted(Counter(r["depth"] for r in R).items())))
    print("   per depth distinct %s" % dict(sorted(Counter(r["depth"] for r in D).items())))
    print("   win8 records that also occur in a dump (rows,C,tri match): %d"
          % (len(R) - len(D)))
    for lab, perm in sorted(PERMS.items()):
        Rc = [relab(r, perm) for r in D]
        tw = [r for r in Rc if twin_ac(r)]
        tab = Counter()
        Gs = []
        ratios = []
        for r in tw:
            A, B, Cp, OUT = reg(r)
            MinC, MinA, MinB, MinCp, MinOUT = minsets(r)
            if szs(A) >= 2:
                tab["a2"] += 1
                if B or Cp:
                    tab["shapeviol"] += 1
            if bool(B) != bool(Cp):
                tab["one"] += 1
            if bool(B) or bool(Cp):
                tab["proper"] += 1
            b = ledgerbook(r)
            if b["lhs"] != 12 * r["cc"]:
                tab["s5fail"] += 1
            if b["G"] < 0:
                tab["ledviol"] += 1
            if b["G"] == 0:
                tab["G0"] += 1
            MB1 = MC1 = MB2 = MC2 = 0
            for m in MinA:
                LA, LB, LC = layers(r, m)
                MB1 += sum(eC_del(r, [m, z]) for z in LB)
                MC1 += sum(eC_del(r, [m, z]) for z in LC)
                MB2 += sum(ePm(r, [1, 2], [m, z]) for z in LB)
                MC2 += sum(ePm(r, [0, 2], [m, z]) for z in LC)
            if 2 * MC2 != 3 * MB2:
                tab["lawviol"] += 1
            P2 = P2_of(r)
            m0, m1, m2, m3 = masses(r)[0]
            if P2 > 0:
                ratios.append(Fraction(m3, P2))
            if P2 > 0 and (MB1 or MC1):
                tab["coexist"] += 1
            if not MinA:
                tab["MinAempty"] += 1
            if MinB:
                tab["X1fail"] += 1
            if MinCp:
                tab["X2fail"] += 1
        print("   conv %-28s DISTINCT twins %-5d |A|>=2 %-4d shapeviol %-3d proper %-3d"
              " exactly-one %-3d s5fail %-3d ledviol %-3d G=0 %-5d lawviol %-3d coexist %-3d"
              " MinA-empty %-3d X1fail %d X2fail %d  minratio %s"
              % (lab[:2], len(tw), tab["a2"], tab["shapeviol"], tab["proper"], tab["one"],
                 tab["s5fail"], tab["ledviol"], tab["G0"], tab["lawviol"], tab["coexist"],
                 tab["MinAempty"], tab["X1fail"], tab["X2fail"],
                 str(min(ratios)) if ratios else "-"))
    six = [r for r in D if not swapinv(r)]
    print("   distinct non-swap-invariant windows: %d roster(rows,C,tri) %s"
          % (len(six), sorted((r["C"], tuple(r["tri"])) for r in six)))
    tw = [r for r in D if twin_ac(r)]
    print("   DISTINCT ac-twins %d ; ac-twin |A|>=2 %d ; ac-twin proper %d"
          % (len(tw), sum(1 for r in tw if szs(reg(r)[0]) >= 2),
             sum(1 for r in tw if reg(r)[1] or reg(r)[2])))


FACES = dict(U0=U0, U1=U1, U2=U2, U3=U3, U4=U4, U5=U5, U6=U6, U7=U7, U9=U9, U10=U10,
            U11=U11, U12=U12, U13=U13)


def main():
    face = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    R = W.recs()
    print("loaded %d C1 windows in %.1fs" % (len(R), time.time() - t0))
    if face == "all":
        for k in sorted(FACES):
            print()
            FACES[k](R)
    else:
        FACES[face](R)
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
