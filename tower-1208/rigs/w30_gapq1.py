r"""Desk R (20261208) -- GAP-Q1 attack: the SHARP lower bound on e(P\{a,y}) for
y in Min(C)&(Wb\Wa) at a,c-twin C1 windows, against the 12c budget (M').

GP841: every number printed by THIS rig.  Primitives dp_all/strip/remap/firstpos/
le_list/read_bin/up_masks READ-ONLY from w18_rgamma.py.  Window records via
w29_census.recs() (own |P|<=8 C1 + dumps w20-c1-dump-9/10 = 106+398+1403 = 1907).
w28_law.windows_fence NOT used as authority (own enumeration from the fence bins in
F5/F6/F7).  Integers/Fractions only; no floats in any claim.

NOTATION (desk Q TOWER-EXITDELTA 2.4 / desk O TOWER-EXIT 1, 2.4):
  D = {a,b,c} 3-antichain ideal of P, C = P\D filter, u_x = above_x cap C,
  W_x = C\u_x; a,c-twin: W_a = W_c.  A = Wa&Wb, B = Wa\Wb, Cp = Wb\Wa, OUT = C\(Wa|Wb).
  q(y) = e(C\y);  Sa/Sb/Sc/So = sum of q over Min(C) in A/B/Cp/OUT; Swb = Sa + Sc.
  c = |LE(C)|, e = e(P), E = E_ab+E_ac+E_bc.

MASS BOOKKEEPING (desk Q (M), machine-exact at 1839/1839, re-run at my door in F1):
  (M)   12c = sum_{y in Min&Wb}[e(a,y)+e(c,y)] + sum_{y in Min&W}e(b,y) + sum_{Min&A}e(y)
  Min&Wb = (Min&A) disjoint (Min&Cp); front placement e(P\X\y) >= |D\X|! q(y) gives
        12c >= 16Sa + 2Sb + 2*sum_{y in Min&Cp}[e(a,y)+e(c,y)]         (S-r1)
  and the Cp terms are the WHOLE content of GAP-Q1 (the (M)/(M') forms differ by them:
  (M') = 12c has no Cp term, so sum_{Min&Cp}[e(a,y)+e(c,y)] = 0 exactly).
  Front placement (factor 2) is the desk Q bound (6Sa+Sb <= 6c, slack 240 vs 312).
  The sought stroke is a SHARPER valid factor on Cp.  NOTE: the binom-shuffle factor is
  NOT valid in general -- a D-element may lie below C\y (desk Q's own disclosure), so the
  sharp factor K is MEASURED here at real Cp windows, never assumed.

FACES
  F1  minima walk (A0K 2.4 item 4: e = P_x + R_x, all three x) + the three walk legs
      + identities (M) and (M'), all 1839 a,c-twin C1 windows
  F2  MEASURE Q(y)=e(P\{a,y})/q(y) at every y in Min(C)&Wb over all twins, by region and
      |C|; integrality; brute-LE cross-check; front-placement face; the m-augmented
      bound L-R3: e(P\{a,y}) >= 2q(y) + 4*sum_{m in Min&A} e(C\y\m)
  F3  the six: per-y mass ledger, (M) exact, budget slacks (240/312 face)
  F4  SHARP SQUEEZE face: (S-r1) 12c >= 16Sa+2Sb at all twins; closure test with
      measured K: budget = 12c-16Sa-2Sb < 2K*Sc  =>  Sc=0 forced (GAP-Q1)
  F5  counterexample hunt over ALL ac-twin windows |P|<=10 (own enumeration, fence bins):
      windows / ac-twin / C1 / Min(C)&Cp / C1&Min(C)&Cp
  F6  WHERE THE Cp MASS ENTERS THE WALK (hand-off Q answered): at real Cp windows the
      y-term is minimal in P\(T+x) only in the deep shells (x=a: T={c},{b,c};
      x=b: T={a,c},{a,b,c}; x=c: T={a},{a,b}) -- shells, not the Min&A/Min&W leg sums
  F7  MEASURE Q(y) at REAL Cp windows (ac-twin & Min(C)&Cp<>empty, |P|<=8, fence bins):
      Q census by |C|, K>=4 face, max feasible K from the 12c budget at C1 Cp windows
Usage: python w30_gapq1.py [F1|F2|F3|F4|F5|F6|F7|all] [maxn]
"""
import sys, os, json, time, struct
from collections import Counter
from itertools import combinations
from math import comb, factorial

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W
import w29_shape as WS

minof = WS.minof


def twin_ac(r):
    return r["Us"][0] == r["Us"][2]


def eP_del(r, earr, extra_c_indices, drop_tri_positions):
    """e(P \ (D-elements by tri position) \ (C-elements by C-index))."""
    m = 0
    for p in drop_tri_positions:
        m |= 1 << r["tri"][p]
    for c in extra_c_indices:
        m |= 1 << r["kept"][c]
    return earr[((1 << len(r["rows"])) - 1) ^ m]


def ear(r):
    if "earr" not in r:
        r["earr"] = w18.dp_all(r["rows"])[0]
    return r["earr"]


def regions_of(r):
    Wa, Wb, Wc = r["W"]
    f = r["full"]
    return Wa & Wb, Wa & (f ^ Wb), Wb & (f ^ Wa), f & ~(Wa | Wb)


def region_of(y, A, B, Cp):
    if (A >> y) & 1:
        return "A"
    if (B >> y) & 1:
        return "B"
    if (Cp >> y) & 1:
        return "Cp"
    return "OUT"


def sums_of(r):
    A, B, Cp, OUT = regions_of(r)
    mc = minof(r["Crows"], r["full"])
    q = {y: r["eC"][r["full"] ^ (1 << y)] for y in mc}

    def S(mask):
        return sum(q[y] for y in mc if (mask >> y) & 1)
    return dict(mc=mc, q=q, A=A, B=B, Cp=Cp, OUT=OUT, Sa=S(A), Sb=S(B), Sc=S(Cp),
                So=S(OUT), Swb=S(r["W"][1]))


def leg_sums(r, earr):
    Wa, Wb, Wc = r["W"]
    mc = minof(r["Crows"], r["full"])
    sa = sum(eP_del(r, earr, [y], [0]) for y in mc if (Wb >> y) & 1)
    sc = sum(eP_del(r, earr, [y], [2]) for y in mc if (Wb >> y) & 1)
    sb = sum(eP_del(r, earr, [y], [1]) for y in mc if (Wa >> y) & 1)
    sy = sum(eP_del(r, earr, [y], []) for y in mc if (Wa & Wb) >> y & 1)
    return sa, sc, sb, sy, mc


# ---------------------------------------------------------------- F1
def walk_P(r, earr, x):
    r"""P_x = sum_{S subset D, x in S} (|S|-1)! e(P\S)   (A0K 2.4 item 4).
       |S| = k+1 with k = |S|-1 -> coefficient k!."""
    tot = 0
    others = [t for t in range(3) if t != x]
    for k in range(0, 3):
        for sub in combinations(others, k):
            tot += factorial(k) * eP_del(r, earr, [], [x] + list(sub))
    return tot


def walk_R(r, earr, x, mc):
    r"""R_x = sum_{T subset D\x} |T|! sum_{c in C, c minimal in P\T} e(P\(T+c)).
       (A0K 2.4 item 4 -- the shell is T, NOT T+x.)"""
    fullP = (1 << len(r["rows"])) - 1
    tot = 0
    others = [t for t in range(3) if t != x]
    for k in range(0, 3):
        for sub in combinations(others, k):
            shell = 0
            for t in sub:
                shell |= 1 << r["tri"][t]
            rest = fullP ^ shell
            inner = 0
            for y in mc:
                pk = r["kept"][y]
                if r["rows"][pk] & rest == 0:
                    inner += earr[rest ^ (1 << pk)]
            tot += factorial(k) * inner
    return tot


def F1(R):
    print("F1 minima walk (A0K 2.4 item 4) + legs + (M),(M') at a,c-twin C1 windows")
    n = 0
    ok = [0, 0, 0]
    bad = []
    ok_a = ok_b = ok_c = 0
    m_ok = mp_ok = 0
    for r in R:
        if not twin_ac(r):
            continue
        n += 1
        earr = ear(r)
        mc = minof(r["Crows"], r["full"])
        eP = earr[(1 << len(r["rows"])) - 1]
        for x in range(3):
            if eP == walk_P(r, earr, x) + walk_R(r, earr, x, mc):
                ok[x] += 1
            elif len(bad) < 4:
                bad.append((x, r["C"], W.cls_of(r["Us"])))
        sa, sc, sb, sy, _ = leg_sums(r, earr)
        E = r["E"]
        Aa, Ab, Ac = r["A"]
        ok_a += (Aa == E[0] + E[1] + sa)
        ok_b += (Ab == E[0] + E[2] + sb)
        ok_c += (Ac == E[1] + E[2] + sc)
        m_ok += (sa + sc + sb + sy == 12 * r["cc"])
        s = sums_of(r)
        mp = 0
        for y in mc:
            if (s["A"] >> y) & 1:
                mp += eP_del(r, earr, [y], [0]) + eP_del(r, earr, [y], [2]) + \
                    eP_del(r, earr, [y], [])
            if (r["W"][0] >> y) & 1:
                mp += eP_del(r, earr, [y], [1])
        mp_ok += (mp == 12 * r["cc"])
    print("   a,c-twin C1 windows %d" % n)
    print("   e = P_x + R_x:  x=a %d/%d  x=b %d/%d  x=c %d/%d  first bad %s"
          % (ok[0], n, ok[1], n, ok[2], n, bad))
    print("   legs  A_a=E_ab+E_ac+sum_{Min&Wb}e(a,y): %d/%d   A_b: %d/%d   A_c: %d/%d"
          % (ok_a, n, ok_b, n, ok_c, n))
    print("   identity (M) Min&Wb form = 12c: %d/%d     (M') Min&A form = 12c: %d/%d"
          % (m_ok, n, mp_ok, n))


# ---------------------------------------------------------------- F2
def F2(R):
    print("F2 MEASURE Q(y)=e(P\\{a,y})/q(y) for y in Min(C)&Wb at all a,c-twin C1 windows")
    tot = 0
    byregion = Counter()
    minq = {}
    nonint = 0
    brute_ok = brute_bad = 0
    lr3_ok = lr3_bad = 0
    lr3_ex = []
    fr_ok = fr_bad = 0
    binom_ok = binom_bad = 0
    for r in R:
        if not twin_ac(r):
            continue
        earr = ear(r)
        s = sums_of(r)
        nC = r["nC"]
        mc = s["mc"]
        mm = [y for y in mc if (s["A"] >> y) & 1]
        for y in mc:
            reg = region_of(y, s["A"], s["B"], s["Cp"])
            if reg == "OUT":
                continue
            tot += 1
            q = s["q"][y]
            ea = eP_del(r, earr, [y], [0])
            ec = eP_del(r, earr, [y], [2])
            eb = eP_del(r, earr, [y], [1])
            ey = eP_del(r, earr, [y], [])
            byregion[(reg, nC, ea // q, ea % q == 0)] += 1
            if ea % q:
                nonint += 1
            else:
                key = (reg, nC)
                minq[key] = min(minq.get(key, 10 ** 9), ea // q)
            okfr = ea >= 2 * q and ec >= 2 * q and eb >= 2 * q and ey >= 6 * q
            fr_ok += okfr
            fr_bad += not okfr
            # binom-shuffle candidate K = 2*binom(nC+1,2): validity test
            kb = 2 * comb(nC + 1, 2)
            binom_ok += (ea >= kb * q)
            binom_bad += (ea < kb * q)
            if mm and reg != "A":
                # L-R3 applies to y in a region disjoint from Min&A (Cp/B/OUT)
                v = 2 * q + sum(4 * r["eC"][r["full"] ^ (1 << y) ^ (1 << m)] for m in mm)
                lr3_ok += (ea >= v)
                lr3_bad += (ea < v)
                if ea < v and len(lr3_ex) < 5:
                    lr3_ex.append((r["C"], W.cls_of(r["Us"]), y, ea, v))
            if nC <= 7:
                sub, _ = w18.strip(r["rows"], {r["tri"][0], r["kept"][y]})
                brute_ok += (len(w18.le_list(sub)) == ea)
                brute_bad += (len(w18.le_list(sub)) != ea)
    print("   pairs (y in Min&Wb, region<>OUT) at twins: %d ;  brute-LE check on "
          "e(P\\{a,y}) at |C|<=7: %d ok / %d bad" % (tot, brute_ok, brute_bad))
    print("   front placement (2q,2q,2q,6q): %d/%d  violations %d" % (fr_ok, tot, fr_bad))
    print("   binom-shuffle K=2*binom(nC+1,2) (desk Q says NOT valid in general): %d ok / %d fail"
          % (binom_ok, binom_bad))
    print("   L-R3  e(P\\{a,y}) >= 2q(y) + 4*sum_{m in Min&A}e(C\\y\\m):  %d ok / %d fail  %s"
          % (lr3_ok, lr3_bad, lr3_ex))
    print("   non-integral e(P\\{a,y})/q(y): %d" % nonint)
    print("   --- (region,|C|,Q,integral) census:")
    for k in sorted(byregion):
        print("      reg=%-4s nC=%-2d Q=%-4d integral=%-5s : %d" % (k[0], k[1], k[2], k[3], byregion[k]))
    print("   --- minQ by (region,|C|): %s" % dict(sorted(minq.items())))


# ---------------------------------------------------------------- F3
def F3(R):
    print("F3 the six: per-y mass ledger, (M) exact, budgets")
    for r in R:
        if not twin_ac(r) or W.cls_of(r["Us"]) not in ("xyx", "yzz"):
            continue
        earr = ear(r)
        s = sums_of(r)
        nC, c = r["nC"], r["cc"]
        sa, sc, sb, sy, _ = leg_sums(r, earr)
        lhs = sa + sc + sb + sy
        print("   C=%-5d nC=%d c=%-5d 12c=%-5d (M)lhs=%-5d exact=%s | Sa=%-4d Sb=%d Sc=%d So=%-3d Swb=%d"
              % (r["C"], nC, c, 12 * c, lhs, lhs == 12 * c, s["Sa"], s["Sb"], s["Sc"],
                 s["So"], s["Swb"]))
        for y in s["mc"]:
            reg = region_of(y, s["A"], s["B"], s["Cp"])
            q = s["q"][y]
            ea, ec, eb, ey = (eP_del(r, earr, [y], [0]), eP_del(r, earr, [y], [2]),
                              eP_del(r, earr, [y], [1]), eP_del(r, earr, [y], []))
            print("        y=%-2d reg=%-4s q=%-4d e(a,y)=%-6d e(c,y)=%-6d e(b,y)=%-6d e(y)=%-6d Q_a=%s"
                  % (y, reg, q, ea, ec, eb, ey, ea // q if ea % q == 0 else "n/a"))
        print("        budget 12c-12Sa-2Sb = %d  vs  4Sc = %d ;  desk Q face 6Sa+Sb=%d <= 6c=%d"
              % (12 * c - 12 * s["Sa"] - 2 * s["Sb"], 4 * s["Sc"],
                 6 * s["Sa"] + s["Sb"], 6 * c))


# ---------------------------------------------------------------- F4
def F4(R, KbyNC):
    print("F4 SHARP CLOSURE TEST on REAL Cp windows (ac-twin, Min(C)&Cp<>empty, |P|<=8)")
    print("   exact walk identity at every ac-twin window:  e - 2E = S(M)  (PROVED, legs F1)")
    print("   C1a demands e-2E = 12c, so  S(M) > 12c  =>  window is NOT C1.")
    print("   front bound  S(M) >= 12Sa + 2Sb + 4Sc ;  SHARP (L-R3) adds 8T,")
    print("   T = sum_{y in Min&Cp} sum_{m in Min&A} e(C\\{y,m}).")
    tot = 0
    exact_ok = 0
    front_excl = sharp_excl = 0
    cp_over = 0
    scpos = 0
    rows = []
    for n in range(4, 9):
        for rws in w18.read_bin(n):
            if not rws:
                continue
            e, idl, up = w18.dp_all(rws)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rws[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                Wa, Wb = C ^ ua, C ^ ub
                Cp = Wb & ~Wa
                A = Wa & Wb
                B = Wa & ~Wb
                mc = [y for y in range(n) if (C >> y & 1) and (rws[y] & C) == 0]
                mcp = [y for y in mc if (Cp >> y) & 1]
                if not mcp:
                    continue
                tot += 1
                Eab, Eac, Ebc = (e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c)],
                                 e[full ^ (1 << b) ^ (1 << c)])
                Eabc = e[C]
                eP = e[full]
                Sm = 0
                Smp = 0
                Sa = Sb = Sc = T = 0
                for y in mc:
                    q = e[C ^ (1 << y)]
                    reg = "A" if (A >> y) & 1 else ("B" if (B >> y) & 1 else
                                                    ("Cp" if (Cp >> y) & 1 else "OUT"))
                    if reg == "A":
                        Sa += q
                    elif reg == "B":
                        Sb += q
                    elif reg == "Cp":
                        Sc += q
                    ea = e[full ^ (1 << a) ^ (1 << y)]
                    ec = e[full ^ (1 << c) ^ (1 << y)]
                    eb = e[full ^ (1 << b) ^ (1 << y)]
                    ey = e[full ^ (1 << y)]
                    if (Wb >> y) & 1:
                        Sm += ea + ec
                    if (Wa >> y) & 1:
                        Sm += eb
                    if (A >> y) & 1:
                        Sm += ey
                        Smp += ea + ec + ey
                    if reg == "Cp":
                        for m in mc:
                            if (A >> m) & 1:
                                T += e[C ^ (1 << y) ^ (1 << m)]
                Smp += sum(eb2 for y in mc if (Wa >> y) & 1
                           for eb2 in [e[full ^ (1 << b) ^ (1 << y)]])
                CpMass = Sm - Smp
                exact_ok += (eP - 2 * (Eab + Eac + Ebc) == Smp)
                scpos += 1
                fe = 12 * Sa + 2 * Sb + 4 * Sc > 12 * Eabc
                se = 12 * Sa + 2 * Sb + 4 * Sc + 8 * T > 12 * Eabc
                front_excl += fe
                sharp_excl += se
                cp_over += (CpMass > 12 * Eabc - (12 * Sa + 2 * Sb))
                rows.append((n, bin(C).count("1"), Eabc, Sa, Sb, Sc, T, Smp, CpMass,
                             eP - 2 * (Eab + Eac + Ebc), 12 * Eabc, fe, se))
    print("   real Cp windows scanned: %d   exact identity e-2E = S(M'): %d/%d" % (tot, exact_ok, tot))
    print("   budget test  12c - (12Sa+2Sb)  vs  CpMass (measured):  CpMass > budget: %d/%d"
          % (cp_over, tot))
    print("   excluded from C1 by FRONT placement (12Sa+2Sb+4Sc > 12c): %d/%d" % (front_excl, tot))
    print("   excluded from C1 by SHARP bound (adds 8T):                %d/%d" % (sharp_excl, tot))
    rows.sort(key=lambda t: (12 * t[2] - (12 * t[3] + 2 * t[4] + 4 * t[5] + 8 * t[6])))
    print("   --- tightest (12c - sharp bound), ascending:")
    for t in rows[:8]:
        print("      n=%d nC=%d c=%-5d Sa=%-4d Sb=%-3d Sc=%-3d T=%-4d S(M')=%-7d CpMass=%-6d 12c=%-6d gap=%-7d front=%s sharp=%s"
              % (t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8], t[10],
                 12 * t[2] - (12 * t[3] + 2 * t[4] + 4 * t[5] + 8 * t[6]), t[11], t[12]))
    return rows


# ---------------------------------------------------------------- F5
def F5(maxn=10):
    print("F5 counterexample hunt: ALL ac-twin windows at |P|<=%d (own enumeration, fence bins)" % maxn)
    tally = {}
    for n in range(4, maxn + 1):
        t0 = time.time()
        wins = tw = c1 = mincp = c1mincp = 0
        ex = []
        for rows in w18.read_bin(n):
            if not rows:
                continue
            e, idl, up = w18.dp_all(rows)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rows[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                wins += 1
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                tw += 1
                A = (e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)])
                E = (e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c)],
                     e[full ^ (1 << b) ^ (1 << c)])
                cc = e[C]
                eP = e[full]
                is1 = (eP == 2 * sum(E) + 12 * cc) and \
                      (A[0] - 2 * E[2] == A[1] - 2 * E[1] == A[2] - 2 * E[0])
                if is1:
                    c1 += 1
                Cp = ua & ~ub          # Cp = Wb\Wa = ua\ub in P-mask space
                mcp = [y for y in range(n) if (C >> y & 1) and (rows[y] & C) == 0 and (Cp >> y) & 1]
                if mcp:
                    mincp += 1
                    if is1:
                        c1mincp += 1
                        ex.append((n, rows, tri, cc, bin(C).count("1"),
                                   [e[full ^ (1 << a) ^ (1 << y)] for y in mcp]))
        tally[n] = (wins, tw, c1, mincp, c1mincp)
        print("   n=%-2d windows %-9d ac-twin %-8d C1 %-6d MinCp %-6d C1&MinCp %-3d (%.1fs)"
              % (n, wins, tw, c1, mincp, c1mincp, time.time() - t0))
        for t in ex[:4]:
            print("      C1&MinCp witness: n=%d rows=%s tri=%s c=%d nC=%d e(P\\{a,y})=%s" % t)
    tot = [sum(t[i] for t in tally.values()) for i in range(5)]
    print("   TOTAL |P|<=%d: windows %d  ac-twin %d  C1 %d  MinCp %d  C1&MinCp %d"
          % (maxn, tot[0], tot[1], tot[2], tot[3], tot[4]))
    return tally


# ---------------------------------------------------------------- F6
def F6(bins_maxn=7):
    print("F6 where the Cp mass enters the minima walk (real Cp windows, |P|<=%d)" % bins_maxn)
    shown = 0
    shells_seen = Counter()
    ncpair = 0
    for n in range(4, bins_maxn + 1):
        for rows in w18.read_bin(n):
            if not rows:
                continue
            e, idl, up = w18.dp_all(rows)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rows[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                Cp = ua & ~ub          # Cp = Wb\Wa = ua\ub in P-mask space
                mc = [y for y in range(n) if (C >> y & 1) and (rows[y] & C) == 0]
                mcp = [y for y in mc if (Cp >> y) & 1]
                if not mcp:
                    continue
                y = mcp[0]
                ncpair += 1
                lowD = [t for t in range(3) if rows[y] >> tri[t] & 1]
                qy = e[C ^ (1 << y)]
                hits = []
                for x in range(3):
                    others = [t for t in range(3) if t != x]
                    for k in range(0, 3):
                        for sub in combinations(others, k):
                            shell = 1 << tri[x]
                            for t in sub:
                                shell |= 1 << tri[t]
                            if rows[y] & (full ^ shell) == 0:
                                hits.append(("abc"[x] + "/T={" + ("".join("abc"[t] for t in sub) or "-") + "}="
                                             + str(factorial(k)) + "*" + str(e[full ^ shell ^ (1 << y)])))
                                shells_seen[("abc"[x], "".join("abc"[t] for t in sub) or "-")] += 1
                if shown >= 6:
                    continue
                shown += 1
                ea = e[full ^ (1 << a) ^ (1 << y)]
                print("   n=%d rows=%s tri=%s y=%d  y above D={%s}  q(y)=e(C\\y)=%d |Cp|=%d  Q_a=%s"
                      % (n, rows, tri, y, "".join("abc"[t] for t in lowD), qy,
                         bin(Cp).count("1"), ea // qy if ea % qy == 0 else "n/a"))
                print("      shells where y is minimal in P\\(T+x): %s" % hits)
    print("   Cp windows scanned: %d ; shell census (x,T) over real Cp windows |P|<=%d: %s"
          % (ncpair, bins_maxn, dict(sorted(shells_seen.items()))))


# ---------------------------------------------------------------- F7
def F7(bins_maxn=8):
    print("F7 MEASURE Q(y)=e(P\\{a,y})/q(y) at REAL Cp windows (ac-twin, Min(C)&Cp<>empty)")
    qs = Counter()
    minbyNC = {}
    maxbyNC = {}
    feas = {}
    tot = 0
    k4_ok = k4_bad = 0
    k4_ex = []
    tight = []
    lr3_ok = lr3_bad = 0
    for n in range(4, bins_maxn + 1):
        for rows in w18.read_bin(n):
            if not rows:
                continue
            e, idl, up = w18.dp_all(rows)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rows[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                Cp = ua & ~ub          # Cp = Wb\Wa = ua\ub in P-mask space
                mc = [y for y in range(n) if (C >> y & 1) and (rows[y] & C) == 0]
                mcp = [y for y in mc if (Cp >> y) & 1]
                if not mcp:
                    continue
                tot += 1
                nC = bin(C).count("1")
                cc = e[C]
                eP = e[full]
                Eab = e[full ^ (1 << a) ^ (1 << b)]
                Eac = e[full ^ (1 << a) ^ (1 << c)]
                Ebc = e[full ^ (1 << b) ^ (1 << c)]
                Aa, Ab, Ac = (e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)])
                is1 = (eP == 2 * (Eab + Eac + Ebc) + 12 * cc) and \
                      (Aa - 2 * Ebc == Ab - 2 * Eac == Ac - 2 * Eab)
                Wa, Wb = C ^ ua, C ^ ub
                A = Wa & Wb
                B = Wa & ~Wb
                Sa = Sb = Sc = 0
                for y in mc:
                    q = e[C ^ (1 << y)]
                    if (A >> y) & 1:
                        Sa += q
                    elif (B >> y) & 1:
                        Sb += q
                    elif (Cp >> y) & 1:
                        Sc += q
                Qs = []
                for y in mcp:
                    q = e[C ^ (1 << y)]
                    ea = e[full ^ (1 << a) ^ (1 << y)]
                    if q and ea % q == 0:
                        Q = ea // q
                        Qs.append(Q)
                        qs[(nC, Q)] += 1
                        k4_ok += (Q >= 4)
                        k4_bad += (Q < 4)
                        if Q < 4 and len(k4_ex) < 6:
                            k4_ex.append((n, rows, tri, y, ea, q, Q))
                    # L-R3 test at real Cp windows (m = Min(C)&A)
                    mm = [z for z in mc if (A >> z) & 1]
                    if mm and q:
                        v = 2 * q + sum(4 * e[C ^ (1 << y) ^ (1 << m)] for m in mm)
                        lr3_ok += (ea >= v)
                        lr3_bad += (ea < v)
                if not Qs:
                    continue
                minbyNC[nC] = min(minbyNC.get(nC, 10 ** 9), min(Qs))
                maxbyNC[nC] = max(maxbyNC.get(nC, 0), max(Qs))
                if is1 and Sc:
                    budget = 12 * cc - 16 * Sa - 2 * Sb
                    k = budget // (2 * Sc)
                    feas[nC] = min(feas.get(nC, 10 ** 9), k)
                    tight.append((nC, k, budget, Sc, min(Qs), rows, tri))
    print("   ac-twin windows with Min(C)&Cp<>empty: %d" % tot)
    print("   Q(y) >= 4 face: %d ok / %d fail ; first fails %s" % (k4_ok, k4_bad, k4_ex))
    print("   L-R3 at real Cp windows: %d ok / %d fail" % (lr3_ok, lr3_bad))
    print("   --- minQ / maxQ by |C|:")
    for k in sorted(minbyNC):
        print("      |C|=%-2d  minQ=%-3d  maxQ=%d" % (k, minbyNC[k], maxbyNC[k]))
    print("   --- C1 Cp windows (none expected): max feasible K in 12c>=16Sa+2Sb+2K*Sc: %s"
          % dict(sorted(feas.items())))
    tight.sort()
    print("   tightest (|C|,Kfeas,budget,Sc,minQ,rows,tri): %s" % tight[:5])
    return minbyNC


FACES = dict(F1=F1, F2=F2, F3=F3, F4=F4, F5=F5, F6=F6, F7=F7)


# ---------------------------------------------------------------- F8
def F8(R):
    print("F8 twin-side ledger: exact walk identity + front bound 12Sa+2Sb<=12c over all 1839")
    tot = 0
    exact = 0
    frontok = 0
    scpos = 0
    slacks = []
    bync = Counter()
    for r in R:
        if not twin_ac(r):
            continue
        tot += 1
        earr = ear(r)
        s = sums_of(r)
        sa, sc, sb, sy, mc = leg_sums(r, earr)
        Sm = sa + sc + sb + sy
        E = sum(r["E"])
        eP = earr[(1 << len(r["rows"])) - 1]
        exact += (eP - 2 * E == Sm)
        front = 12 * s["Sa"] + 2 * s["Sb"]
        ok = front <= 12 * r["cc"]
        frontok += ok
        if s["Sc"] > 0:
            scpos += 1
        slacks.append((12 * r["cc"] - front, r["C"], W.cls_of(r["Us"]), r["nC"], s["Sa"], s["Sb"], Sm))
        bync[(r["nC"], ok)] += 1
    print("   twins %d   exact identity e-2E = S(M): %d/%d" % (tot, exact, tot))
    print("   front bound 12Sa+2Sb <= 12c : %d/%d   Sc>0 windows: %d" % (frontok, tot, scpos))
    print("   census (|C|, bound ok): %s" % dict(sorted(bync.items())))
    slacks.sort()
    print("   --- tightest slack 12c-(12Sa+2Sb): %s" % slacks[:10])


FACES["F8"] = F8


# ---------------------------------------------------------------- F9
def F9(bins_maxn=8):
    print("F9 WHERE THE Cp MASS ENTERS: the pair-shell identity  E_ac = c + sum_{Min&Wb}e(a,c,y)")
    print("   (the M' minima walk is BLIND to Cp; the pair shell E_ac is not.)")
    tot = 0
    id_ok = 0
    cp_in = 0
    kface_ok = 0
    kface_bad = 0
    ks = []
    for n in range(4, bins_maxn + 1):
        for rws in w18.read_bin(n):
            if not rws:
                continue
            e, idl, up = w18.dp_all(rws)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rws[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                Wa, Wb = C ^ ua, C ^ ub
                mc = [y for y in range(n) if (C >> y & 1) and (rws[y] & C) == 0]
                Eac = e[full ^ (1 << a) ^ (1 << c)]
                Ebc = e[full ^ (1 << b) ^ (1 << c)]
                Eab = e[full ^ (1 << a) ^ (1 << b)]
                cc = e[C]
                rhs = cc + sum(e[full ^ (1 << a) ^ (1 << c) ^ (1 << y)] for y in mc if (Wb >> y) & 1)
                rhs_b = cc + sum(e[full ^ (1 << b) ^ (1 << c) ^ (1 << y)] for y in mc if (Wa >> y) & 1)
                tot += 1
                ok = (Eac == rhs and Ebc == rhs_b)
                id_ok += ok
                cp = [y for y in mc if (Wb & ~Wa >> y) & 1]
                if cp:
                    cp_in += 1
                A = Wa & Wb
                Aa, Ab, Ac = (e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)])
                # C1b: kappa_a = kappa_b  <=>  3(E_ac - E_bc) = sum_{Min&A}[e(b,y) - e(a,y)]
                lhs3 = 3 * (Eac - Ebc)
                rhs3 = sum(e[full ^ (1 << b) ^ (1 << y)] - e[full ^ (1 << a) ^ (1 << y)]
                           for y in mc if (A >> y) & 1)
                # with the Cp term isolated: 3(sum_{Min&A}e(a,c,y) + sum_{Cp}e(a,c,y)) = ...
                cpac = sum(e[full ^ (1 << a) ^ (1 << c) ^ (1 << y)] for y in cp)
                # exact kappa form
                kap_ok = (Aa - 2 * Ebc == Ab - 2 * Eac)
                kface_ok += kap_ok
                kface_bad += not kap_ok
                if kap_ok and cp:
                    ks.append((n, rws, tri, cc, Eac, Ebc, cpac,
                               [e[full ^ (1 << a) ^ (1 << c) ^ (1 << y)] for y in cp],
                               lhs3, rhs3))
    print("   ac-twin windows scanned %d ; pair-shell identity E_ac = c + sum_{Min&Wb}e(a,c,y):"
          " %d/%d" % (tot, id_ok, tot))
    print("   windows with Min(C)&Cp <> empty: %d ;  kappa_a=kappa_b face: %d ok / %d not"
          % (cp_in, kface_ok, kface_bad))
    print("   C1b-satisfying Cp windows (the hard class): %d ; first: %s" % (len(ks), ks[:4]))
    return ks


FACES["F9"] = F9


# ---------------------------------------------------------------- F10
def F10(bins_maxn=8):
    r"""THE CLOSING INEQUALITY.  At an a,c-twin window, exact (PROVED, legs+pair shells):
      legs   A_a = E_ab+E_ac+sum_{Min&A}e(a,y);  A_b = E_ab+E_bc+sum_{Min&Wa}e(b,y)
             (exact minima walk: Min(P\a)&C = Min&A at the twin; Min(P\b)&C = Min&Wa)
      pair   E_ac = c + sum_{Min&Wb}e(a,c,y);   E_bc = c + sum_{Min&Wa}e(b,c,y)
      C1b (kappa_a=kappa_b)  <=>  3(E_ac-E_bc) = sum_{Min&Wa}e(b,y) - sum_{Min&A}e(a,y)
      giving the EXACT identity
      (*)  3 sum_{y in Min&Cp} e(a,c,y) = sum_{Min&Wa}e(b,y) - sum_{Min&A}e(a,y)
                                         - 3 sum_{Min&A}e(a,c,y) + 3 sum_{Min&Wa}e(b,c,y)
      Bounds (front placement lower on the left; insertion-count upper on the right):
        y in Min&Cp: P\(a,c,y) has minima b and m (m in Min&A, incomparable to b)
                     => e(a,c,y) >= 2q(y)
        y in Min&A:  e(a,y) >= 2q(y); e(a,c,y) >= q(y)
        y in Min&Wa: e(b,y) <= nC(nC+1)q(y); e(b,c,y) <= nC q(y)
      Hence at a C1+C1b window:
      (**)  6 S_Cp <= nC(nC+4)(S_A+S_B) - 2 S_A =: BOUND(nC,S).
      Windows with S_Cp > BOUND/6 cannot be C1 (they violate C1b); census + survivors."""
    print("F10 the closing inequality (*) exact + (**) closure census, ac-twin windows |P|<=%d" % bins_maxn)
    tot = 0
    star_ok = 0
    kb_tot = 0
    star_kb = 0
    cp_tot = 0
    excl = 0
    surv = []
    kbal = 0
    kbal_excl = 0
    for n in range(4, bins_maxn + 1):
        for rws in w18.read_bin(n):
            if not rws:
                continue
            e, idl, up = w18.dp_all(rws)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rws[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                Wa, Wb = C ^ ua, C ^ ub
                A, Bm = Wa & Wb, Wa & ~Wb
                Cp = Wb & ~Wa
                nC = bin(C).count("1")
                mc = [y for y in range(n) if (C >> y & 1) and (rws[y] & C) == 0]
                q = lambda y: e[C ^ (1 << y)]
                EA = lambda y: e[full ^ (1 << a) ^ (1 << y)]
                EB = lambda y: e[full ^ (1 << b) ^ (1 << y)]
                EAC = lambda y: e[full ^ (1 << a) ^ (1 << c) ^ (1 << y)]
                EBC = lambda y: e[full ^ (1 << b) ^ (1 << c) ^ (1 << y)]
                lhs = 3 * sum(EAC(y) for y in mc if (Cp >> y) & 1)
                rhs = (sum(EB(y) for y in mc if (Wa >> y) & 1)
                       - sum(EA(y) for y in mc if (A >> y) & 1)
                       - 3 * sum(EAC(y) for y in mc if (A >> y) & 1)
                       + 3 * sum(EBC(y) for y in mc if (Wa >> y) & 1))
                tot += 1
                star_ok += (lhs == rhs)
                kbw = (e[full ^ (1 << a)] - 2 * e[full ^ (1 << b) ^ (1 << c)]
                       == e[full ^ (1 << b)] - 2 * e[full ^ (1 << a) ^ (1 << c)])
                kb_tot += kbw
                star_kb += (kbw and lhs == rhs)
                Scp = sum(q(y) for y in mc if (Cp >> y) & 1)
                if Scp == 0:
                    continue
                cp_tot += 1
                SA = sum(q(y) for y in mc if (A >> y) & 1)
                SB = sum(q(y) for y in mc if (Bm >> y) & 1)
                bound = nC * (nC + 4) * (SA + SB) - 2 * SA
                fe = 6 * Scp > bound
                excl += fe
                Aa, Ab = e[full ^ (1 << a)], e[full ^ (1 << b)]
                Eab, Ebc, Eac = (e[full ^ (1 << a) ^ (1 << b)],
                                 e[full ^ (1 << b) ^ (1 << c)],
                                 e[full ^ (1 << a) ^ (1 << c)])
                kb = (Aa - 2 * Ebc == Ab - 2 * Eac)
                kbal += kb
                kbal_excl += (kb and fe)
                if not fe:
                    surv.append((n, rws, tri, nC, SA, SB, Scp, 6 * Scp, bound))
    print("   ac-twin windows %d ;  identity (*) exact: %d/%d ;  among kappa_a=kappa_b "
          "windows: %d/%d (C1b is the hypothesis of (*))" % (tot, star_ok, tot, star_kb, kb_tot))
    print("   windows with S_Cp>0: %d ;  excluded from C1+C1b by (**): %d (%.1f%%)"
          % (cp_tot, excl, 100.0 * excl / max(cp_tot, 1)))
    print("   kappa_a=kappa_b among them: %d ;  of those excluded by (**): %d" % (kbal, kbal_excl))
    print("   survivors (Cp present, (**) does NOT exclude): %d  first: %s" % (len(surv), surv[:5]))
    return surv


FACES["F10"] = F10


# ---------------------------------------------------------------- F11
def F11(R):
    r"""TWIN SIDE of the closing identity: at every a,c-twin C1 window,
       3*sum_{Min&Cp}e(a,c,y) = sum_{Min&A}[e(b,y)-e(a,y)] - 3 sum_{Min&A}e(a,c,y)
                               + 3 sum_{Min&Wa}e(b,c,y)   (= 3(E_ac-E_bc), exact F9).
       GAP-Q1 face: the Cp sum is 0; the right side measures the FORCED cancellation,
       and the six show its size -- the mass a Cp element must fight."""
    print("F11 closing identity at all 1839 a,c-twin C1 windows (census over the 1907 corpus)")
    tot = ok = 0
    six = []
    slacks = []
    for r in R:
        if not twin_ac(r):
            continue
        earr = ear(r)
        s = sums_of(r)
        mc = s["mc"]
        nC = r["nC"]

        def q(y):
            return r["eC"][r["full"] ^ (1 << y)]

        def E(pos, ys):
            return eP_del(r, earr, ys, pos)

        lhs = 3 * sum(E([0, 2], [y]) for y in mc if (s["Cp"] >> y) & 1)
        rhs = (sum(E([1], [y]) for y in mc if (r["W"][0] >> y) & 1)
               - sum(E([0], [y]) for y in mc if (s["A"] >> y) & 1)
               - 3 * sum(E([0, 2], [y]) for y in mc if (s["A"] >> y) & 1)
               + 3 * sum(E([1, 2], [y]) for y in mc if (r["W"][0] >> y) & 1))
        tot += 1
        ok += (lhs == rhs)
        slack = (12 * r["cc"] - 12 * s["Sa"] - 2 * s["Sb"])
        slacks.append((slack, r["C"], W.cls_of(r["Us"]), nC, s["Sa"], s["Sb"], s["Sc"],
                       lhs, rhs, sum(q(y) for y in mc if (s["A"] >> y) & 1)))
        if W.cls_of(r["Us"]) in ("xyx", "yzz"):
            six.append((r["C"], nC, r["cc"], s["Sa"], s["Sb"], s["Sc"], s["So"], slack, lhs, rhs))
    print("   (*) exact at twins: %d/%d" % (ok, tot))
    print("   --- the six: C nC c Sa Sb Sc So | 12c-12Sa-2Sb | 3(E_ac-E_bc) lhs rhs")
    for t in six:
        print("      C=%-5d nC=%d c=%-5d Sa=%-4d Sb=%-2d Sc=%-2d So=%-3d | %d | %d = %d"
              % (t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8], t[9]))
    slacks.sort()
    print("   --- tightest front slacks 12c-(12Sa+2Sb): %s" % slacks[:6])
    print("   min slack over twins: %d ; windows with slack<12 (a Cp element of mass>=12 "
          "is impossible): %d" % (slacks[0][0], sum(1 for t in slacks if t[0] < 12)))


FACES["F11"] = F11


# ---------------------------------------------------------------- F12
def F12(bins_maxn=8):
    r"""THE HARD CORE: real Cp windows (ac-twin, Min(C)&Cp<>empty) that satisfy
       kappa_a=kappa_b (the C1b half) -- these are NOT excluded by the kappa route.
       For each, print the C1a residual e-2E-12c = S(M')-12c and the closing numbers:
       Sa, Sb, Scp, T, the Q(y) values, and the front bound 12Sa+2Sb vs 12c."""
    print("F12 hard core: kappa-balanced real Cp windows, C1a residual + closing numbers")
    out = []
    star_bad = []
    for n in range(4, bins_maxn + 1):
        for rws in w18.read_bin(n):
            if not rws:
                continue
            e, idl, up = w18.dp_all(rws)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rws[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                Wa, Wb = C ^ ua, C ^ ub
                A, Bm, Cp = Wa & Wb, Wa & ~Wb, Wb & ~Wa
                mc = [y for y in range(n) if (C >> y & 1) and (rws[y] & C) == 0]
                if not [y for y in mc if (Cp >> y) & 1]:
                    continue
                Eab, Eac, Ebc = (e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c)],
                                 e[full ^ (1 << b) ^ (1 << c)])
                Aa, Ab, Ac = (e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)])
                cc = e[C]
                eP = e[full]
                nC = bin(C).count("1")
                q = lambda y: e[C ^ (1 << y)]
                SA = sum(q(y) for y in mc if (A >> y) & 1)
                SB = sum(q(y) for y in mc if (Bm >> y) & 1)
                SC = sum(q(y) for y in mc if (Cp >> y) & 1)
                T = sum(e[C ^ (1 << y) ^ (1 << m)] for y in mc if (Cp >> y) & 1
                        for m in mc if (A >> m) & 1)
                Sm = 0
                Qs = []
                for y in mc:
                    ea = e[full ^ (1 << a) ^ (1 << y)]
                    ec = e[full ^ (1 << c) ^ (1 << y)]
                    eb = e[full ^ (1 << b) ^ (1 << y)]
                    ey = e[full ^ (1 << y)]
                    if (Wb >> y) & 1:
                        Sm += ea + ec
                    if (Wa >> y) & 1:
                        Sm += eb
                    if (A >> y) & 1:
                        Sm += ey
                    if (Cp >> y) & 1:
                        qq = q(y)
                        Qs.append((y, ea // qq if ea % qq == 0 else -1,
                                   (2 * qq + sum(4 * e[C ^ (1 << y) ^ (1 << m)]
                                                 for m in mc if (A >> m) & 1))))
                kb = (Aa - 2 * Ebc == Ab - 2 * Eac)
                lhs = 3 * sum(e[full ^ (1 << a) ^ (1 << c) ^ (1 << y)]
                              for y in mc if (Cp >> y) & 1)
                rhs = (sum(e[full ^ (1 << b) ^ (1 << y)] for y in mc if (Wa >> y) & 1)
                       - sum(e[full ^ (1 << a) ^ (1 << y)] for y in mc if (A >> y) & 1)
                       - 3 * sum(e[full ^ (1 << a) ^ (1 << c) ^ (1 << y)]
                                 for y in mc if (A >> y) & 1)
                       + 3 * sum(e[full ^ (1 << b) ^ (1 << c) ^ (1 << y)]
                                 for y in mc if (Wa >> y) & 1))
                if kb and lhs != rhs:
                    star_bad.append((n, rws, tri, lhs, rhs))
                if not kb:
                    continue
                bound = nC * (nC + 4) * (SA + SB) - 2 * SA
                out.append((n, rws, tri, nC, cc, SA, SB, SC, T, Sm, eP - 2 * (Eab + Eac + Ebc),
                            12 * cc, 12 * SA + 2 * SB, bound, 6 * SC, Qs))
    print("   kappa-balanced real Cp windows: %d" % len(out))
    print("   (*) failures among kappa-balanced windows: %d %s" % (len(star_bad), star_bad[:4]))
    for t in out:
        print("   n=%-2d rows=%-28s tri=%s nC=%d c=%-4d | Sa=%-4d Sb=%-2d Sc=%-2d T=%-3d | "
              "S(M)=%-6d 12c=%-5d C1a-resid=%-6d | 12Sa+2Sb=%-5d bound6Sc=%-5d 6Sc=%d"
              % (t[0], str(t[1]), t[2], t[3], t[4], t[5], t[6], t[7], t[8], t[9], t[10],
                 t[10] - t[11], t[12], t[13], t[14]))
        print("        Cp (y, Q_measured, L-R3 floor): %s" % t[15])
    return out


FACES["F12"] = F12


# ---------------------------------------------------------------- F13
def F13(R, bins_maxn=8):
    r"""THE RESIDUAL (R-mass) SQUEEZE.  Sum the exact walk over x:
         sum_x P_x = mu - e  (mu = sum_S |S|! E_S)  =>  sum_x R_x = 4e - mu
                     = 3e - sumA - 2E - 6c = (at C1) 2E + 30c - 3 kappa.
       Coefficients of a minimum y of C inside sum_x R_x (shells T subset D\x,
       weight |T|!, value e(P\T\y) >= (2-|T|)! q(y) by front placement):
         y in Min&A  (down(y)&D = {}):   3 legs x sum_T |T|!(2-|T|)! = 3*6  = 18 q(y)
         y in Min&B  (={b}):             leg a: 3q, leg b: 6q, leg c: 3q    = 12 q(y)
         y in Min&Cp (={a,c}):           leg a: 3q, leg b: 2q, leg c: 3q    =  8 q(y)
         y in Min&OUT(={a,b,c}):         3 legs x 2q                          =  6 q(y)
       So   sum_x R_x >= 18 Sa + 12 Sb + 8 Sc + 6 So       (S-r3, the sharp budget)
       CLOSURE: 2E + 30c - 3kappa < 18Sa + 12Sb + 6So  =>  Sc = 0 (GAP-Q1)."""
    print("F13 residual (R-mass) squeeze: sum R_x = 3e-sumA-2E-6c and the sharp budget")
    tot = id_ok = closed = 0
    bync = Counter()
    rows = []
    for r in R:
        if not twin_ac(r):
            continue
        tot += 1
        earr = ear(r)
        s = sums_of(r)
        mc = s["mc"]
        eP = earr[(1 << len(r["rows"])) - 1]
        E = sum(r["E"])
        Aa, Ab, Ac = r["A"]
        kappa = Aa - 2 * r["E"][2]
        Rsum = sum(walk_R(r, earr, x, mc) for x in range(3))
        pred = 3 * eP - (Aa + Ab + Ac) - 2 * E - 6 * r["cc"]
        id_ok += (Rsum == pred == 2 * E + 30 * r["cc"] - 3 * kappa)
        rhs0 = 18 * s["Sa"] + 12 * s["Sb"] + 6 * s["So"]
        cl = Rsum < rhs0 + 8 * max(s["Sc"], 1)
        closed += cl
        bync[(r["nC"], cl)] += 1
        rows.append((Rsum - rhs0, r["C"], W.cls_of(r["Us"]), r["nC"], r["cc"], kappa,
                     s["Sa"], s["Sb"], s["So"], s["Sc"], Rsum, rhs0))
    print("   twins %d ;  identity sum R_x = 3e-sumA-2E-6c = 2E+30c-3kappa: %d/%d" % (tot, id_ok, tot))
    print("   CLOSURE by S-r3 (sum R < 18Sa+12Sb+6So+8*minCp mass): %d/%d twins" % (closed, tot))
    print("   closure by (|C|, closed): %s" % dict(sorted(bync.items())))
    rows.sort()
    print("   --- tightest headroom  sumR - (18Sa+12Sb+6So)  (needs < 8*Sc to close):")
    for t in rows[:8]:
        print("      C=%-5d cls=%-4s nC=%d c=%-5d kap=%-5d | sumR=%-7d rhs=%-7d headroom=%-6d Sc=%d"
              % (t[1], t[2], t[3], t[4], t[5], t[10], t[11], t[0], t[9]))
    six = [t for t in rows if t[2] in ("xyx", "yzz")]
    print("   the six (headroom ascending): %s" % [(t[1], t[0], t[10], t[11]) for t in six])


FACES["F13"] = F13


# ---------------------------------------------------------------- F14
def F14(bins_maxn=8):
    print("F14 the sharp budget S-r3  sum R_x >= 18Sa + 12Sb + 8Sc + 6So  at REAL Cp windows")
    tot = ok = 0
    viol = []
    tight = []
    for n in range(4, bins_maxn + 1):
        for rws in w18.read_bin(n):
            if not rws:
                continue
            e, idl, up = w18.dp_all(rws)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rws[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                Wa, Wb = C ^ ua, C ^ ub
                A, Bm, Cp = Wa & Wb, Wa & ~Wb, Wb & ~Wa
                OUT = C & ~(Wa | Wb)
                mc = [y for y in range(n) if (C >> y & 1) and (rws[y] & C) == 0]
                if not [y for y in mc if (Cp >> y) & 1]:
                    continue
                tot += 1
                earr = e
                def E(pos, ys):
                    m = 0
                    for p in pos:
                        m |= 1 << tri[p]
                    for y in ys:
                        m |= 1 << y
                    return earr[full ^ m]
                Sa = sum(E([], [y]) and e[C ^ (1 << y)] for y in mc if (A >> y) & 1)
                Sb = sum(e[C ^ (1 << y)] for y in mc if (Bm >> y) & 1)
                Sc = sum(e[C ^ (1 << y)] for y in mc if (Cp >> y) & 1)
                So = sum(e[C ^ (1 << y)] for y in mc if (OUT >> y) & 1)
                Rsum = 0
                for x in range(3):
                    others = [t for t in range(3) if t != x]
                    for k in range(0, 3):
                        for sub in combinations(others, k):
                            shell = 1 << tri[x]
                            for t in sub:
                                shell |= 1 << tri[t]
                            inner = 0
                            for y in mc:
                                if rws[y] & (full ^ shell) == 0:
                                    inner += e[full ^ shell ^ (1 << y)]
                            Rsum += factorial(k) * inner
                rhs = 18 * Sa + 12 * Sb + 8 * Sc + 6 * So
                ok += (Rsum >= rhs)
                if Rsum < rhs:
                    viol.append((n, rws, tri, Rsum, rhs))
                tight.append((Rsum - rhs, n, rws, tri, Sa, Sb, Sc, So, Rsum, rhs))
    print("   real Cp windows %d ;  S-r3 face: %d ok / %d violations %s" % (tot, ok, len(viol), viol[:3]))
    tight.sort()
    print("   --- tightest headroom sumR - (18Sa+12Sb+8Sc+6So):")
    for t in tight[:8]:
        print("      n=%d rows=%-30s tri=%-10s Sa=%-3d Sb=%-3d Sc=%-3d So=%-3d sumR=%-8d rhs=%-8d gap=%d"
              % (t[1], str(t[2]), str(t[3]), t[4], t[5], t[6], t[7], t[8], t[9], t[0]))


FACES["F14"] = F14


# ---------------------------------------------------------------- F15
def F15(bins_maxn=8):
    r"""EXACT R-mass coefficients per region.  sum_x R_x = sum_{y in Min(C)} contrib(y)
       with contrib(y) = sum_{x} sum_{T subset D\x, y minimal in P\T} |T|! e(P\(T+y)).
       Measure K(region) = min_y contrib(y)/q(y) over real Cp windows, region by region.
       Closure: at C1, sum R_x = 2E+30c-3kappa (F13, 1839/1839) and
       sum R_x >= (non-Cp mass) + K_Cp * S_Cp, so a C1 window with
       2E+30c-3kappa < (non-Cp measured mass) + K_Cp*S_Cp cannot host Min(C)&Cp."""
    print("F15 exact R-mass coefficient census by region at REAL Cp windows")
    Kc = {}
    tot = 0
    closed = 0
    surv = []
    for n in range(4, bins_maxn + 1):
        for rws in w18.read_bin(n):
            if not rws:
                continue
            e, idl, up = w18.dp_all(rws)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rws[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                a, b, c = tri
                C = full ^ (1 << a | 1 << b | 1 << c)
                ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
                if ua != uc:
                    continue
                Wa, Wb = C ^ ua, C ^ ub
                A, Bm, Cp = Wa & Wb, Wa & ~Wb, Wb & ~Wa
                OUT = C & ~(Wa | Wb)
                mc = [y for y in range(n) if (C >> y & 1) and (rws[y] & C) == 0]
                mcp = [y for y in mc if (Cp >> y) & 1]
                if not mcp:
                    continue
                tot += 1
                contrib = {}
                for y in mc:
                    t = 0
                    for x in range(3):
                        others = [i for i in range(3) if i != x]
                        for k in range(0, 3):
                            for sub in combinations(others, k):
                                shell = 1 << tri[x]
                                for i2 in sub:
                                    shell |= 1 << tri[i2]
                                if rws[y] & (full ^ shell) == 0:
                                    t += factorial(k) * e[full ^ shell ^ (1 << y)]
                    contrib[y] = t
                def reg(y):
                    if (A >> y) & 1:
                        return "A"
                    if (Bm >> y) & 1:
                        return "B"
                    if (Cp >> y) & 1:
                        return "Cp"
                    return "OUT"
                for y in mc:
                    qy = e[C ^ (1 << y)]
                    if qy == 0:
                        continue
                    K = contrib[y] // qy if contrib[y] % qy == 0 else contrib[y] / qy
                    key = reg(y)
                    prev = Kc.get(key)
                    if prev is None or K < prev:
                        Kc[key] = K
                Kcp = Kc.get("Cp", 2)
                if not isinstance(Kcp, int):
                    Kcp = 2
                noncp = sum(contrib[y] for y in mc if reg(y) != "Cp")
                Scp = sum(e[C ^ (1 << y)] for y in mcp)
                Eabc = e[C]
                Eab, Eac, Ebc = (e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c)],
                                 e[full ^ (1 << b) ^ (1 << c)])
                Aa = e[full ^ (1 << a)]
                kap = Aa - 2 * Ebc
                budget = 2 * (Eab + Eac + Ebc) + 30 * Eabc - 3 * kap
                cl = budget < noncp + Kcp * Scp
                closed += cl
                if not cl:
                    surv.append((n, rws, tri, budget - noncp, Kcp * Scp, Scp))
    print("   real Cp windows %d" % tot)
    print("   measured min K per region (contrib(y)/q(y)): %s" % dict(sorted(Kc.items())))
    print("   closure with the measured K_Cp (budget < nonCp mass + K_Cp*S_Cp): %d/%d" % (closed, tot))
    surv.sort(key=lambda t: t[4] - t[3])
    print("   survivors (mass route does NOT close): %d ; tightest: %s" % (len(surv), surv[:6]))


FACES["F15"] = F15


# ---------------------------------------------------------------- F16
def F16(R):
    r"""TRIPLE-CLOSURE CENSUS at the 1,839 a,c-twin C1 windows.  A hypothetical
       y in Min(C)&Cp must be paid in THREE independent budgets:
        B1 (12c front):     12c >= 12Sa + 2Sb + 4 q(y)      -> closed if slack1 = 12c-12Sa-2Sb < 4*minq
        B2 (residual R):    2E+30c-3kappa >= 18Sa+12Sb+6So + 8 q(y)  -> slack3 < 8*minq
        B3 (C1b pair (**)): 6 S_Cp <= nC(nC+4)(Sa+Sb) - 2Sa          -> closed if 6*minq > capacity
       Report the census by |C| and the survivor list (the windows needing shape, not mass)."""
    print("F16 triple-closure census at a,c-twin C1 windows")
    tot = 0
    b1 = b2 = b3 = anyc = 0
    bync = Counter()
    surv = []
    six = []
    for r in R:
        if not twin_ac(r):
            continue
        tot += 1
        earr = ear(r)
        s = sums_of(r)
        mc = s["mc"]
        E = sum(r["E"])
        Aa, Ab, Ac = r["A"]
        kappa = Aa - 2 * r["E"][2]
        nC, c = r["nC"], r["cc"]
        minq = min(s["q"][y] for y in mc) if mc else 1
        slack1 = 12 * c - 12 * s["Sa"] - 2 * s["Sb"]
        eP = earr[(1 << len(r["rows"])) - 1]
        Rsum = sum(walk_R(r, earr, x, mc) for x in range(3))
        slack3 = Rsum - (18 * s["Sa"] + 12 * s["Sb"] + 6 * s["So"])
        cap2 = nC * (nC + 4) * (s["Sa"] + s["Sb"]) - 2 * s["Sa"]
        c1 = slack1 < 4 * minq
        c3 = slack3 < 8 * minq
        c2 = 6 * minq > cap2
        b1 += c1
        b2 += c2
        b3 += c3
        anyc += (c1 or c2 or c3)
        bync[(nC, c1 or c2 or c3)] += 1
        cls = W.cls_of(r["Us"])
        if cls in ("xyx", "yzz"):
            six.append((r["C"], nC, c, s["Sa"], s["Sb"], s["So"], minq, slack1, slack3, cap2,
                        c1, c2, c3))
        if not (c1 or c2 or c3):
            surv.append((r["C"], cls, nC, c, s["Sa"], s["Sb"], s["So"], minq, slack1, slack3, cap2))
    print("   twins %d   closed by B1(12c front): %d   by B2(C1b pair): %d   by B3(residual): %d   "
          "by ANY: %d (%.1f%%)" % (tot, b1, b2, b3, anyc, 100.0 * anyc / tot))
    print("   census (|C|, closed-by-any): %s" % dict(sorted(bync.items())))
    print("   --- the six: C nC c Sa Sb So minq | slack1 slack3 cap2 | B1 B2 B3")
    for t in six:
        print("      C=%-5d nC=%d c=%-5d Sa=%-4d Sb=%-2d So=%-3d q*=%-3d | %-6d %-7d %-6d | %s %s %s"
              % (t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8], t[9], t[10], t[11], t[12]))
    print("   survivors (no budget closes): %d ; sample: %s" % (len(surv), surv[:6]))


FACES["F16"] = F16


def main():
    face = sys.argv[1] if len(sys.argv) > 1 else "all"
    maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    t0 = time.time()
    if face == "F5":
        F5(maxn)
        print("done %.1fs" % (time.time() - t0))
        return
    KbyNC = F7(8) if face in ("F7", "all") else {}
    R = W.recs()
    print("windows %d loaded %.1fs" % (len(R), time.time() - t0))
    for k in sorted(FACES):
        if k in ("F5", "F7"):
            continue
        if face in (k, "all"):
            if k == "F4":
                FACES[k](R, KbyNC)
            elif k in ("F6", "F9", "F10", "F12", "F14", "F15"):
                FACES[k]()
            else:
                FACES[k](R)
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
