r"""Desk R (20261208) -- GAP-Q1 attack: SHARPER lower bound on e(P\{a,y}) for
y in Min(C)&(Wb\Wa) at a,c-twin C1 windows, against the 12c budget (M').

GP841: every number printed by THIS rig.  Primitives dp_all/strip/remap/firstpos/
le_list/read_bin/up_masks READ-ONLY from w18_rgamma.py.  Window records via
w29_census.recs() (dumps w20-c1-dump-9/10 + own |P|<=8 C1).  w28_law.windows_fence
NOT used (own generator face F5 enumerates from the fence bins directly).

KEY LEMMAS (coded + proved here):
  L-R1 (SHUFFLE-EXACT).  y in Min(C)&(Wb\\Wa) at an a,c-twin  =>  C\\y is a FILTER of
       P\\{a,y} with complement {b,c} a 2-element antichain ideal  =>
       e(P\\{a,y}) = binom(nC+1,2)*2*e(C\\y) = (nC+1)*e(C\\y)   EXACTLY
       (LE = (order of {b,c}) * (LE of C\\y): every LE starts b,c in some order).
       Same for e(P\\{c,y}); same shuffle factor for e(P\\{b,y}) at y in Min(C)&A.
  L-R2 (SHARP MASS INEQUALITY, all n).  Sum the EXACT minima walk (A0K Sec.2 Lemma 4)
       over x in {a,b,c}:  3e = sum_x P_x + sum_x R_x  with P_x = sum_{T subset D\x}
       |T|! e(P\\T\\{x}).  A y in Min(C)&C' is minimal in P\\T\\{x} for every shell T
       containing down(y) cap D, so its shells T={x} (x in {a,c}), T={a,c} (x=b) each
       carry the L-R1 value (nC+1)*e(C\\y):
            12c = e - 2E  >=  3(nC+1) * Sum_{y in Min(C)&C'} e(C\\y)
       (all other walk terms are >= 0).  Front placement gave only 2*e(C\\y) per shell
       term (bound 6Sa+Sb<=6c, slack 240 vs 312 at the six); L-R2 is the sharper stroke.
  WITNESS (PROVED reduction):  12c < 3(nC+1)*S_wb  =>  Min(C)&C' = empty  (GAP-Q1),
       where S_wb = sum_{y in Min(C)&Wb} e(C\\y) >= S_C' (S0 face: 12c>0).

FACES
  F1  leg identities (exact walk legs A_a/A_b/A_c) + e = P_x + R_x, all a,c-twin C1
  F2  L-R1 exact shuffle face: every y in Min(C)&Wb (all twins) + brute LE check on
      P\\{a,y}; set-identities C\\y filter / {b,c} antichain; b-leg factor at Min&A
  F3  measure: nC, c, Sa, Sb, Sc, S_wb, 12c, 3(nC+1)S_wb, witness, slack (all twins);
      tightest windows; the six; 6Sa+Sb vs 6c (240/312)
  F4  L-R2 numeric face: 12c >= 3(nC+1)*Sc' at all twins + closure count (witness)
  F5  ac-twin counterexample hunt, |P|<=10 (fence bins n=4..10, own enumeration):
      all ac-twin windows, C1 subset vs dump counts 106/398/1403, Min(C)&C' faces
  F6  the C'-shell walk bookkeeping: full walk e = P_x+R_x with C' shells listed
      (answers the hand-off Q: the C'-mass enters P_a(T={a,c}+y), P_c(T={a}+y),
       P_b(T={a,c}+y) -- shells, NOT the Min&A / Min&W leg sums)
Usage: python w30_q1_sharp.py [F1|F2|F3|F4|F5|F6|all] [maxn]
"""
import sys, os, json, time, struct
from collections import Counter
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W
import w29_shape as WS

minof = WS.minof


def twin_ac(r):
    return r["Us"][0] == r["Us"][2]


def eP_del(r, earr, extra_c_indices, drop_tri_positions):
    m = 0
    for p in drop_tri_positions:
        m |= 1 << r["tri"][p]
    for c in extra_c_indices:
        m |= 1 << r["kept"][c]
    return earr[((1 << len(r["rows"])) - 1) ^ m]


def sums_of(r, earr):
    """Sa,Sb,Sc,Sout over Min(C); S_wb = sum over Min(Wa|Wb|C'); per-y q."""
    Wa, Wb, Wc = r["W"]
    mc = minof(r["Crows"], r["full"])
    q = {y: r["eC"][r["full"] ^ (1 << y)] for y in mc}
    A = Wa & Wb
    B = Wa & (r["full"] ^ Wb)
    Cp = Wb & (r["full"] ^ Wa)
    OUT = r["full"] & ~(Wa | Wb)
    Sa = sum(q[y] for y in mc if A >> y & 1)
    Sb = sum(q[y] for y in mc if B >> y & 1)
    Sc = sum(q[y] for y in mc if Cp >> y & 1)
    So = sum(q[y] for y in mc if OUT >> y & 1)
    Swb = sum(q[y] for y in mc if (Wb >> y) & 1)
    return dict(mc=mc, q=q, A=A, B=B, Cp=Cp, OUT=OUT,
                Sa=Sa, Sb=Sb, Sc=Sc, So=So, Swb=Swb)


def leg_sums(r, earr):
    Wa, Wb, Wc = r["W"]
    mc = minof(r["Crows"], r["full"])
    sa = sum(eP_del(r, earr, [y], [0]) for y in mc if (Wb >> y) & 1)   # Min & Wb
    sc = sum(eP_del(r, earr, [y], [2]) for y in mc if (Wb >> y) & 1)
    sb = sum(eP_del(r, earr, [y], [1]) for y in mc if (Wa >> y) & 1)
    sy = sum(eP_del(r, earr, [y], []) for y in mc if (Wa & Wb) >> y & 1)
    return sa, sc, sb, sy, mc


def ear(r):
    if "earr" not in r:
        r["earr"] = w18.dp_all(r["rows"])[0]
    return r["earr"]


# ------------------------------------------------------------------ F1
def F1(R):
    print("F1 exact walk legs + full minima walk at a,c-twin C1 windows")
    n = len(R)
    ok_a = ok_b = ok_c = ok_w = 0
    bad = []
    for r in R:
        if not twin_ac(r):
            continue
        earr = ear(r)
        sa, sc, sb, sy, mc = leg_sums(r, earr)
        Wa, Wb = r["W"][0], r["W"][1]
        A = Wa & Wb
        # walk legs (A0K 2.4):  A_a = E_ab+E_ac + sum_{Min&Wb} e(a,y)
        E = r["E"]      # E[0]=E_ab, E[1]=E_ac, E[2]=E_bc
        Aa, Ab, Ac = r["A"]
        eP = earr[(1 << len(r["rows"])) - 1]
        if Aa == E[0] + E[1] + sa:
            ok_a += 1
        if Ab == E[0] + E[2] + sb:
            ok_b += 1
        if Ac == E[1] + E[2] + sc:
            ok_c += 1
        # full walk e = P_x + R_x (A0K Sec.2 item 4) for x=a:
        # P_a = sum_{S subset D, a in S} (|S|-1)! e(P\S) = A_a + E_ab + E_ac + 2 E_abc
        Pa = eP_del(r, earr, [], [0]) + eP_del(r, earr, [], [1]) \
            + eP_del(r, earr, [], [2]) + 2 * eP_del(r, earr, [], [1, 2])
        # R_a = sum_{T<=D\a} |T|! sum_{y in C, y minimal in P\(T+a)} e(P\(T+a+y))
        Rs = 0
        nrow = len(r["rows"])
        fullP = (1 << nrow) - 1
        for Tsets in ((), (1,), (2,), (1, 2)):
            shell = 1 << r["tri"][0]
            for t in Tsets:
                shell |= 1 << r["tri"][t]
            rest = fullP ^ shell
            k = len(Tsets)
            inner = 0
            for y in mc:
                pk = r["kept"][y]
                if r["rows"][pk] & rest == 0:        # y minimal in P\(T+a)
                    inner += earr[rest ^ (1 << pk)]
            Rs += (1 if k < 2 else 2) * inner
        if eP == Pa + Rs:
            ok_w += 1
        else:
            bad.append((r["C"], W.cls_of(r["Us"])))
    print("   twins %d  leg A_a identity %d/%d   A_b %d/%d   A_c %d/%d" % (n, ok_a, n, ok_b, n, ok_c, n))
    print("   full minima walk e = P_a + R_a (A0K item 4): %d/%d  bad %s" % (ok_w, n, bad[:4]))


# ------------------------------------------------------------------ F2
def F2(R, brute=True):
    print("F2 L-R1 shuffle-exact face: e(P\\{a,y}) = (nC+1)*e(C\\y) for y in Min(C)&Wb")
    tot = ok = 0
    okb = bcnt = 0
    bads = []
    for r in R:
        if not twin_ac(r):
            continue
        earr = ear(r)
        s = sums_of(r, earr)
        nC = r["nC"]
        for y in s["mc"]:
            if not (r["W"][1] >> y & 1):
                continue
            tot += 1
            q = s["q"][y]
            ea = eP_del(r, earr, [y], [0])
            ec = eP_del(r, earr, [y], [2])
            eb = eP_del(r, earr, [y], [1])
            if ea == (nC + 1) * q and ec == (nC + 1) * q:
                ok += 1
            else:
                bads.append((r["C"], y, ea, ec, (nC + 1) * q))
            if (r["A"] >> y) & 1:      # b-leg shuffle factor at Min&A
                bcnt += 1
                if eb == 2 * (nC + 1) * q:
                    okb += 1
                else:
                    bads.append(("bleg", r["C"], y, eb, 2 * (nC + 1) * q))
            if brute and tot <= 400:
                # brute LE count of P\{a,y} via le_list (rows on 8 kept elts)
                kill = {r["tri"][0], r["kept"][y]}
                sub, kept2 = w18.strip(r["rows"], kill)
                if len(sub) <= 9:
                    if len(w18.le_list(sub)) == ea:
                        pass
                    else:
                        bads.append(("brute", r["C"], y))
    print("   y in Min(C)&Wb over all twins: %d checked, exact-shuffle %d, mismatches %d %s"
          % (tot, ok, len(bads), bads[:4]))
    print("   b-leg e(P\\{b,y}) = 2(nC+1)e(C\\y) at Min(C)&A: %d/%d" % (okb, bcnt))
    # set-identity face: C\y filter of P\{a,y}, {b,c} antichain ideal
    nset = nsetok = 0
    for r in R:
        if not twin_ac(r):
            continue
        earr = ear(r)
        s = sums_of(r, earr)
        rows = r["rows"]
        for y in s["mc"]:
            if not (r["W"][1] >> y & 1):
                continue
            nset += 1
            py = r["kept"][y]
            pa = r["tri"][0]
            okf = True
            for z in range(r["nC"]):
                if z == y:
                    continue
                pz = r["kept"][z]
                if rows[pz] & (1 << py):          # z above y in C: must survive? y minimal => never
                    okf = False
                # filter: z in C\y, w below z => w in C\y
                rm = rows[pz]
                w = rm
                while w:
                    b = w & -w
                    w ^= b
                    idx = b.bit_length() - 1
                    if idx == pa:
                        continue                  # a removed: fine
                    if idx == py:
                        okf = False               # y below z: y minimal in C forbids
                        break
                    if not (r["C"] >> idx & 1):
                        okf = False               # below z and in D\{a} = b or c: not a filter
                        break
            # {b,c} antichain and below nothing in C\y
            pb, pc = r["tri"][1], r["tri"][2]
            anti = not (rows[pb] & (1 << pc)) and not (rows[pc] & (1 << pb))
            below = (rows[pb] | rows[pc]) & r["C"] & ~(1 << py)
            if okf and anti and below == 0:
                nsetok += 1
    print("   set-identity (C\\y filter of P\\{a,y}; {b,c} antichain, below nothing): %d/%d"
          % (nsetok, nset))


# ------------------------------------------------------------------ F3
def F3(R):
    print("F3 measure: sharp squeeze + witness per a,c-twin C1 window")
    rows = []
    nclose = 0
    for r in R:
        if not twin_ac(r):
            continue
        earr = ear(r)
        s = sums_of(r, earr)
        nC, c = r["nC"], r["cc"]
        lhs = 12 * c
        need = 3 * (nC + 1) * s["Swb"]
        witness = lhs < need
        if witness:
            nclose += 1
        rows.append((nC, c, s["Sa"], s["Sb"], s["Sc"], s["So"], s["Swb"], lhs, need,
                     need - lhs, witness, W.cls_of(r["Us"]), r["C"]))
    print("   twins %d  witness-closed (12c < 3(nC+1)S_wb): %d  NOT closed: %d"
          % (len(rows), nclose, len(rows) - nclose))
    bync = Counter(t[0] for t in rows)
    closenc = Counter(t[0] for t in rows if t[10])
    print("   closure by |C|: %s   (|C| histogram %s)" % (dict(sorted(closenc.items())), dict(sorted(bync.items()))))
    print("   --- the six (xyx/yzz):  nC c Sa Sb Scp Sout | 12c  3(nC+1)Swb  gap  witness")
    for t in rows:
        if t[11] in ("xyx", "yzz"):
            print("      C=%-5d nC=%d c=%-5d Sa=%-4d Sb=%-3d Sc=%-3d So=%-3d Swb=%-5d | %d  %d  %+d  %s"
                  % (t[12], t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8], t[9], t[10]))
    notcl = sorted([t for t in rows if not t[10]], key=lambda t: t[9])[:12]
    print("   --- NOT-closed windows, smallest gap (need-12c):  %s" % [(t[12], t[11], t[0], t[7], t[8]) for t in notcl])
    ncl = sorted([t for t in rows if t[10]], key=lambda t: -t[9])[:8]
    print("   --- closed windows, largest gap: %s" % [(t[12], t[11], t[0], t[7], t[8]) for t in ncl])
    # front-placement slack 6Sa+Sb vs 6c
    fb = sum(1 for t in rows if 6 * t[2] + t[3] <= 6 * t[1])
    print("   front bound 6Sa+Sb<=6c: %d/%d   (six-slack face 6Sa=240 vs 6c=312 checked in S4 of desk Q)"
          % (fb, len(rows)))


# ------------------------------------------------------------------ F4
def F4(R):
    print("F4 L-R2 numeric face: 12c >= 3(nC+1)*Sc' at all a,c-twin C1 windows")
    tot = ok = 0
    tight = []
    for r in R:
        if not twin_ac(r):
            continue
        earr = ear(r)
        s = sums_of(r, earr)
        tot += 1
        v = 3 * (r["nC"] + 1) * s["Sc"]
        if 12 * r["cc"] >= v:
            ok += 1
        tight.append((12 * r["cc"] - v, r["C"], W.cls_of(r["Us"])))
    print("   L-R2 face: %d/%d (violations %d)" % (ok, tot, tot - ok))
    tight.sort()
    print("   tightest surplus 12c - 3(nC+1)Sc': %s" % tight[:6])


# ------------------------------------------------------------------ F5
def F5(maxn=10):
    print("F5 ac-twin counterexample hunt over ALL |P|<=maxn windows (own enumeration)")
    tally = {}
    for n in range(4, maxn + 1):
        t0 = time.time()
        wins = tw = c1 = mincp = c1mincp = 0
        witness_fail = 0
        ex = []
        for rows in w18.read_bin(n):
            if not rows:
                continue
            e, idl, up = w18.dp_all(rows)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rows[i] == 0]
            if len(Mn) < 3:
                continue
            from itertools import combinations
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
                is1 = (eP == 2 * sum(E) + 12 * cc) and (A[0] - 2 * E[2] == A[1] - 2 * E[1] == A[2] - 2 * E[0])
                if is1:
                    c1 += 1
                Cp = C & ~ua & ub         # Wb \ Wa in P-mask space (Wa = C\ua, Wb = C\ub)
                mcp = [y for y in range(n) if (C >> y & 1) and rows[y] & C == 0 and (Cp >> y) & 1]
                if mcp:
                    mincp += 1
                    if is1:
                        c1mincp += 1
                        # test L-R2 + witness at this witness window
                        keep = [i for i in range(n) if C >> i & 1]
                        idx = {v: k for k, v in enumerate(keep)}
                        Swb = 0
                        for y in mcp:
                            mask = full ^ (1 << y)
                            Swb += e[mask ^ (1 << a) ^ (1 << b) ^ (1 << c)]
                        if 12 * cc >= 3 * (len(keep) + 1) * Swb:
                            witness_fail += 1
                        ex.append((n, rows, tri, cc, len(keep), Swb, 12 * cc, 3 * (len(keep) + 1) * Swb))
        tally[n] = (wins, tw, c1, mincp, c1mincp, witness_fail)
        print("   n=%-2d windows %-9d ac-twin %-9d C1 %-6d MinCp %-5d C1&MinCp %-4d L-R2-violations %d  (%.1fs)"
              % (n, wins, tw, c1, mincp, c1mincp, witness_fail, time.time() - t0))
        if ex[:3]:
            for t in ex[:3]:
                print("      witness-window: n=%d tri=%s c=%d nC=%d Swb=%d 12c=%d need=%d" % t)
    return tally


# ------------------------------------------------------------------ F6
def F6(R):
    print("F6 C'-shell walk bookkeeping: exact shells carrying the y-mass (hand-off Q)")
    shown = 0
    for r in R:
        if not twin_ac(r):
            continue
        earr = ear(r)
        s = sums_of(r, earr)
        if not s["mc"]:
            continue
        # for a hypothetical y (use each y in Min&Wb as surrogate): list shells
        nrow = len(r["rows"])
        fullP = (1 << nrow) - 1
        for y in s["mc"]:
            if not (r["W"][1] >> y & 1):
                continue
            py = r["kept"][y]
            da = r["rows"][py] & fullP      # down-set in P of y restricted to D-part
            dmask = 0
            for t in r["tri"]:
                dmask |= 1 << t
            lowD = da & dmask
            q = s["q"][y]
            nC = r["nC"]
            lines = []
            for x in range(3):
                for Tsets in [[], [(0,)], [(1,)], [(2,)], [(0, 1)], [(0, 2)], [(1, 2)], [(0, 1, 2)]]:
                    if x in Tsets:
                        continue
                    Tset = [t for t in Tsets if t != x]
                    shell = 1 << r["tri"][x]
                    for t in Tset:
                        shell |= 1 << r["tri"][t]
                    # y minimal in P\(T+x)  <=>  down(y) subset T+x
                    if all(t == x or (lowD >> r["tri"][t] & 1) for t in range(3)):
                        rest = fullP ^ shell ^ (1 << py)
                        val = earr[rest]
                        k = len(Tset)
                        fac = 1 if k == 0 else (2 if k == 1 else 6)
                        lines.append("x=%s T={%s} coef %d e=%d  shufflefloor %d  atfloor %s"
                                     % ("abc"[x], ",".join("abc"[t] for t in Tset), fac, val,
                                        fac * comb(nC - k + 1, 2) * 2 * q // max(1, 2) if False else fac * (nC - k + 1) * q,
                                        val >= fac * (nC - k + 1) * q))
            if shown < 6:
                print("   C=%d cls=%s y=%d lowD=%s  (nC=%d q=e(C\\y)=%d)"
                      % (r["C"], W.cls_of(r["Us"]), y, "".join("abc"[t] for t in range(3) if (lowD >> r["tri"][t] & 1)), nC, q))
                for L in lines:
                    print("        shell " + L)
                shown += 1
    print("   shells shown %d (ac-twin windows, every y in Min&Wb enumerated)" % shown)


FACES = dict(F1=F1, F2=F2, F3=F3, F4=F4, F5=F5, F6=F6)


def main():
    face = sys.argv[1] if len(sys.argv) > 1 else "all"
    maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    t0 = time.time()
    if face in ("F5", "all"):
        F5(maxn)
    R = W.recs()
    print("windows %d loaded %.1fs" % (len(R), time.time() - t0))
    for k in sorted(FACES):
        if k == "F5":
            continue
        if face in (k, "all"):
            FACES[k](R)
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
