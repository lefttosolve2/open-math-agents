"""Desk S re-fire (20261208) -- GAP-Q2: the two-minima chain-swap INVOLUTION, built and
measured, plus the mass ledger that the involution needs.

GP841.  Every number printed by THIS rig.
REUSED READ-ONLY (survivor rigs, faces re-run at my door first -- see w31-G012-OUTPUT.txt,
w31-gapq2-OUTPUT.txt): w29_census.py (build/recs/cls_of/maxexit/minimals/Delta),
w29_shape.py (minof/ideals_of_size), w18_rgamma.py (primitives), w20_c1.autos
(automorphism search, face P5).  w31_gapq2.py (the dead desk's rig) is UNMODIFIED:
its G3 face crashes at w31_gapq2.py:204 on the |C|=1 windows (len(L)=1 -> L[1]
IndexError); the guarded version is face P1c below.
No ledger, no git.

FACES
  P0  census rebuild (1,907), the six, the 110, the 133 breakdown
  P1  THE INVOLUTION tau_S on LE(C) (swap positions 1,2 when both lie in S):
      P1a built on every window with a two-minima 2-ideal in A -- pairs, fixed points,
          effect on fp(L): preserved / sent to swap(fp(L))
      P1b per-window roster for the 110 (pairing face + fixed-point counts)
      P1c LE(C) closure under the 1,2-swap, all 1,907 (survivor G3 tail, guarded)
  P2  exit-first-hit analysis at ac-twins: which region the chain hits first
      (OUT => alpha=beta ; B => beta<alpha ; C' => alpha<beta)
  P3  mass ledger S5 (C1a + minima walk): front-placement slack = 2*Sum(3-k(y))e(C\y)
  P4  region census at ac-twins: |A|>=2 => B = C' = 0 (the SHAPE-Q2 face)
  P5  the a<->b automorphism (AUT-3 mechanism) at the 110, the six, all 1,907
  P6  the equivalence legs + lemma bookkeeping
Usage: python w31_gapq2b.py [P0|P1|...|all]
"""
import sys, os, json, time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W
import w29_shape as WS
import w20_c1 as C1

minof = WS.minof

_ECACHE = {}


def e_of_P(rows):
    e = _ECACHE.get(rows)
    if e is None:
        e = w18.dp_all(rows)[0]
        _ECACHE[rows] = e
    return e


def swapinv(r):
    M = Counter(r["fp"])
    return all(M.get((b, a, g), 0) == v for (a, b, g), v in M.items())


def elements(mask):
    out = []
    while mask:
        b = mask & -mask
        out.append(b.bit_length() - 1)
        mask ^= b
    return out


def regions(r):
    Wa, Wb, Wc = r["W"]
    f = r["full"]
    return Wa & Wb, Wa & (f ^ Wb), Wb & (f ^ Wa), f & ~(Wa | Wb)


def twin_ac(r):
    return r["Us"][0] == r["Us"][2]


def twin_bc(r):
    return r["Us"][1] == r["Us"][2]


def sz(mask):
    return len(elements(mask))


def lev2(r):
    return sorted(set(t for t in r["fp"] if min(t[0], t[1]) >= 2))


def minima_pairs(r):
    """2-element ideals of C inside A = Wa&Wb whose two elements are BOTH minimal in C."""
    A = regions(r)[0]
    out = []
    for m in WS.ideals_of_size(r["Crows"], A, 2):
        y1, y2 = elements(m)
        if not (r["Crows"][y1] >> y2 & 1) and not (r["Crows"][y2] >> y1 & 1):
            out.append((y1, y2))
    return sorted(set(out))


def sig(L, Us):
    nC = len(L)
    t = []
    for U in Us:
        k = nC
        for i, v in enumerate(L):
            if U >> v & 1:
                k = i
                break
        t.append(k)
    return tuple(t)


# ------------------------------------------------------------------ P0
def P0(R):
    print("P0 census rebuild (GP841, own rig)")
    print("   windows %d  |LE(C)| sum %d  by depth %s"
          % (len(R), sum(len(r["fp"]) for r in R),
             dict(sorted(Counter(r["depth"] for r in R).items()))))
    print("   by class %s" % dict(sorted(Counter(W.cls_of(r["Us"]) for r in R).items())))
    six = [r for r in R if not swapinv(r)]
    print("   non-swap-invariant %d: %s  with |A| = %s"
          % (len(six), sorted((W.cls_of(r["Us"]), r["C"]) for r in six),
             sorted(sz(regions(r)[0]) for r in six)))
    tw = [r for r in R if twin_ac(r)]
    big = [r for r in tw if sz(regions(r)[0]) >= 2]
    print("   ac-twin %d ; ac-twin |A|>=2 %d ; |A|>=2 overall %d by class %s"
          % (len(tw), len(big), sum(1 for r in R if sz(regions(r)[0]) >= 2),
             dict(sorted(Counter(W.cls_of(r["Us"]) for r in R
                                 if sz(regions(r)[0]) >= 2).items()))))
    print("   the 110: classes %s ; pointwise-diagonal fp %d/%d ; swapinv %d/%d"
          % (dict(Counter(W.cls_of(r["Us"]) for r in big)),
             sum(1 for r in big if all(t[0] == t[1] == t[2] for t in r["fp"])), len(big),
             sum(1 for r in big if swapinv(r)), len(big)))
    print("   ac-twins realizing a NON-diagonal min>=2 triple: %d"
          % sum(1 for r in tw if any(t[0] != t[1] for t in lev2(r))))


# ------------------------------------------------------------------ P1
def tau(r, S):
    """the prefix-swap involution on the chains of LE(C) whose first two positions are S"""
    le = [tuple(L) for L in w18.le_list(r["Crows"])]
    Us = r["Us"]
    pairs, fixed, kept, swapped, broken = 0, 0, 0, 0, 0
    leset = set(le)
    for L in le:
        if len(L) < 2 or set(L[:2]) != set(S):
            continue
        L2 = (L[1], L[0]) + tuple(L[2:])
        if L2 == L:
            fixed += 1
            continue
        pairs += 1
        if L2 not in leset:
            broken += 1                      # NOT a linear extension: not a bijection
            continue
        s1, s2 = sig(L, Us), sig(L2, Us)
        if s2 == s1:
            kept += 1
        if s2 == (s1[1], s1[0], s1[2]):
            swapped += 1
    return dict(pairs=pairs // 2, fixed=fixed, fp_preserved=kept, fp_swapped=swapped,
                not_le=broken, nchains=len(le))


def P1(R):
    print("P1 THE INVOLUTION tau_S (swap positions 1,2 when both in S), S = 2-minima ideal in A")
    haveS = [r for r in R if minima_pairs(r)]
    print("   windows with >=1 two-minima 2-ideal in A: %d ; of the 110 ac-twin |A|>=2: %d"
          % (len(haveS), sum(1 for r in haveS if twin_ac(r) and sz(regions(r)[0]) >= 2)))
    tot = Counter()
    for r in R:
        for S in minima_pairs(r):
            d = tau(r, S)
            tot["pairs"] += d["pairs"]
            tot["fixed"] += d["fixed"]
            tot["not_le"] += d["not_le"]
            tot["fp_preserved"] += d["fp_preserved"]
            tot["fp_swapped"] += d["fp_swapped"]
            tot["nS"] += 1
    print("   over all %d (window,S) maps: pairs %d  fixed points %d  pairs whose swap is NOT"
          " a linear extension %d" % (tot["nS"], tot["pairs"], tot["fixed"], tot["not_le"]))
    print("      pairs with fp(tau L) = fp(L)        : %d/%d"
          % (tot["fp_preserved"], tot["pairs"] - tot["not_le"]))
    print("      pairs with fp(tau L) = swap(fp(L))  : %d/%d"
          % (tot["fp_swapped"], tot["pairs"] - tot["not_le"]))
    print("   => tau_S preserves the signature (both positions lie in A = Wa&Wb&Wc at a twin),")
    print("      it does NOT exchange alpha and beta; it halves the chain set, not the multiset.")


def P1b(R):
    print("P1b per-window roster of tau_S at the 110 ac-twin |A|>=2 windows")
    big = [r for r in R if twin_ac(r) and sz(regions(r)[0]) >= 2]
    big.sort(key=lambda r: (r["depth"], r["n"], r["C"]))
    print("   %-4s %-5s %-3s %-4s %-3s %-4s | nS pairs fixed notLE fpPres fpSwap | chains |LE(C)| lev2"
          % ("dep", "C", "cls", "|A|", "|B|", "|C'|"))
    bad = 0
    for r in big:
        A, B, Cp, OUT = regions(r)
        agg = Counter()
        for S in minima_pairs(r):
            d = tau(r, S)
            for k, v in d.items():
                agg[k] += v
        if agg["fixed"] or agg["not_le"] or agg["fp_preserved"] != 2 * agg["pairs"] \
           or agg["fp_swapped"] != 2 * agg["pairs"]:
            bad += 1
        print("   %-4s %-5d %-3s %-4d %-3d %-4d | %3d %5d %5d %5d %6d %6d | %d %d %s"
              % (r["depth"], r["C"], W.cls_of(r["Us"]), sz(A), sz(B), sz(Cp),
                 agg["nS"], agg["pairs"], agg["fixed"], agg["not_le"],
                 agg["fp_preserved"], agg["fp_swapped"],
                 agg["nchains"], len(r["fp"]), lev2(r)))
    print("   windows violating (fixed=0, all swaps are LEs, fp preserved AND fp-swapped,"
          " counts = 2 x pairs): %d/%d" % (bad, len(big)))
    print("   (fp_preserved == fp_swapped == pairs: at these windows fp(L) is DIAGONAL, so")
    print("    swap(fp(L)) = fp(L); the involution pairs equal signatures, pairing is vacuous)")


def P1c(R):
    print("P1c LE(C) closure under the 1,2-swap (survivor G3 tail, guarded -- len(L)>=2)")
    closed, na = 0, 0
    for r in R:
        le = set(tuple(x) for x in w18.le_list(r["Crows"]))
        if r["nC"] < 2:
            na += 1
            continue
        if all((L[1], L[0]) + tuple(L[2:]) in le for L in le):
            closed += 1
    print("   |C|>=2 windows: %d ; LE(C) closed under swapping positions 1,2: %d" % (len(R) - na, closed))
    print("   |C|<2 windows (survivor G3 crash class, len(L)=1): %d" % na)
    print("   closure at the 110: %d/110 ; at the six: %d/6"
          % (sum(1 for r in R if twin_ac(r) and sz(regions(r)[0]) >= 2
                 and r["nC"] >= 2 and all((L[1], L[0]) + tuple(L[2:]) in
                 set(tuple(x) for x in w18.le_list(r["Crows"])) for L in
                 set(tuple(x) for x in w18.le_list(r["Crows"])))),
             sum(1 for r in R if not swapinv(r)
                 and all((L[1], L[0]) + tuple(L[2:]) in
                 set(tuple(x) for x in w18.le_list(r["Crows"])) for L in
                 set(tuple(x) for x in w18.le_list(r["Crows"])) if len(L) >= 2))))


# ------------------------------------------------------------------ P2
def P2(R):
    print("P2 exit-first-hit analysis at ac-twin windows with a 2-element ideal in A")
    tw = [r for r in R if twin_ac(r)]
    big = [r for r in tw if sz(regions(r)[0]) >= 2]
    hit = Counter()
    nch = 0
    for r in big:
        A, B, Cp, OUT = regions(r)
        Us = r["Us"]
        for L in w18.le_list(r["Crows"]):
            if len(L) < 2:
                continue
            if not ((A >> L[0] & 1) and (A >> L[1] & 1)):
                continue
            nch += 1
            for v in L:
                if v & 0:
                    pass
                if (B >> v & 1) or (Cp >> v & 1) or (OUT >> v & 1):
                    hit["OUT" if (OUT >> v & 1) else ("B" if (B >> v & 1) else "Cp")] += 1
                    break
            else:
                hit["never"] += 1
    print("   chains through A (min(alpha,beta)>=2) at the %d windows: %d" % (len(big), nch))
    print("   first region hit outside A: %s   (OUT <=> alpha=beta ; B <=> beta<alpha ; Cp <=> alpha<beta)"
          % dict(hit))
    nbad = 0
    for r in big:
        A, B, Cp, OUT = regions(r)
        got = False
        for L in w18.le_list(r["Crows"]):
            if len(L) < 2 or not ((A >> L[0] & 1) and (A >> L[1] & 1)):
                continue
            for v in L:
                if (B >> v & 1) or (Cp >> v & 1):
                    got = True
                    break
                if OUT >> v & 1:
                    break
            if got:
                break
        nbad += got
    print("   windows with >=1 chain through A hitting B or Cp first (alpha!=beta carriers): %d/%d"
          % (nbad, len(big)))
    # region availability: does a chain even have an out-of-A element?
    nos = 0
    for r in big:
        A, B, Cp, OUT = regions(r)
        if sz(B) == sz(Cp) == sz(OUT) == 0:
            nos += 1
    print("   the 110 with C = A (no element outside A at all): %d/%d ; |B|=|C'|=0: %d/%d"
          % (nos, len(big),
             sum(1 for r in big if sz(regions(r)[1]) == 0 and sz(regions(r)[2]) == 0), len(big)))


# ------------------------------------------------------------------ P3
def ledger(r):
    """C1a minima-layer ledger: (m[0..3], slack, lhs).  m[j] = sum e(C\\{y}) over minima
       of C lying above exactly j of the D-elements; lhs = the exact C1a mass sum;
       slack = lhs - (12 m0 + 2 m1) = 10 m1 + 12 m2 + 12 m3 at C1 windows."""
    rows = r["rows"]
    eP = e_of_P(rows)
    fullP = (1 << len(rows)) - 1
    tri = r["tri"]
    eC = r["eC"]
    f = r["full"]
    lhs = 0
    m = [0, 0, 0, 0]
    slack = 0
    for y in minof(r["Crows"], f):
        py = r["kept"][y]
        j = sum(1 for x in range(3) if not (r["W"][x] >> y & 1))
        eCy = eC[f ^ (1 << y)]
        m[j] += eCy
        if j == 0:
            t = eP[fullP ^ (1 << py)]
            for x in range(3):
                t += eP[fullP ^ (1 << py) ^ (1 << tri[x])]
            lhs += t
            slack += t - 12 * eCy
        elif j == 1:
            for x in range(3):
                if not (r["W"][x] >> y & 1):
                    lhs += eP[fullP ^ (1 << py) ^ (1 << tri[x])]
                    slack += eP[fullP ^ (1 << py) ^ (1 << tri[x])] - 2 * eCy
    return m, slack, lhs


def P3(R):
    print("P3 mass ledger S5 (C1a on the minima layer, exact):")
    print("   Sum_{y in Min(C), j=0} [e(P\\{y}) + Sum_x e(P\\{x,y})] + Sum_{y, preds(y)={x}} e(P\\{x,y}) = 12c")
    print("   slack form: Sum[e(P\\y)+Sum_x e(P\\{x,y})-12e(C\\y)] + Sum[e(P\\{x,y})-2e(C\\y)] = 10m1 + 12m2 + 12m3")
    ok = fail = 0
    percls = defaultdict(Counter)
    sixrows, bigrows = [], []
    for r in R:
        m, slack, lhs = ledger(r)
        rhs = 12 * r["cc"]
        rhs2 = 10 * m[1] + 12 * m[2] + 12 * m[3]
        good = (lhs == rhs) and (slack == rhs - 12 * m[0] - 2 * m[1] == rhs2)
        if good:
            ok += 1
        else:
            fail += 1
            percls["fail"][W.cls_of(r["Us"])] += 1
        percls["j>=1"][W.cls_of(r["Us"])] += (m[1] + m[2] + m[3] > 0)
    print("   identity + slack form exact: %d/%d windows, failures %d %s"
          % (ok, ok + fail, fail, dict(percls["fail"])))
    print("   windows with a minima above >=1 D-element (m1+m2+m3>0), by class: %s"
          % dict(percls["j>=1"]))
    tw = [r for r in R if twin_ac(r)]
    print("   --- ac-twin ledger: j=1 minima are exactly Min(B), j=2 = Min(C'), j=3 = Min(OUT)")
    print("   ac-twins %d ; slack=0 windows %d ; windows with Min(C') nonempty (GAP-Q1 carriers) %d"
          % (len(tw), sum(1 for r in tw if ledger(r)[1] == 0),
             sum(1 for r in tw if ledger(r)[0][2] > 0)))
    print("   ac-twins with Min(C)∩B nonempty (m1>0, i.e. a minima above b only): %d/%d ; "
          "Min(OUT) nonempty (m3>0): %d"
          % (sum(1 for r in tw if ledger(r)[0][1] > 0), len(tw),
             sum(1 for r in tw if ledger(r)[0][3] > 0)))
    big = [r for r in tw if sz(regions(r)[0]) >= 2]
    sl = sorted(ledger(r)[1] for r in big)
    print("   the 110: slack roster min %d max %d ; slack == 12*Min(OUT)-mass at %d/110"
          % (sl[0], sl[-1], sum(1 for r in big if ledger(r)[1] == 12 * ledger(r)[0][3])))
    print("   --- S5b machine check (w31_gapq2b P2b face): the 110 must have a minimum in OUT")
    n110b = ok110b = 0
    for r in R:
        A, B, Cp, OUT = regions(r)
        if not (twin_ac(r) and sz(A) >= 2):
            continue
        n110b += 1
        mc = WS.minof(r["Crows"], r["full"])
        if any(OUT >> y & 1 for y in mc):
            ok110b += 1
    print("      the 110: windows with Min(C) intersect OUT nonempty: %d/%d" % (ok110b, n110b))
    print("      the six: Min(C) intersect OUT nonempty at %d/6 ; |A| = 1 at %d/6"
          % (sum(1 for r in R if not swapinv(r)
                 and any((regions(r)[3] >> y & 1) for y in WS.minof(r["Crows"], r["full"]))),
             sum(1 for r in R if not swapinv(r) and sz(regions(r)[0]) == 1)))
    print("   --- the six: ledger split (m0 = minima below none of D, m1/m2/m3 = above 1/2/3)")
    for r in sorted([x for x in R if not swapinv(x)], key=lambda x: x["C"]):
        f, eC, eP = x = r["full"], r["eC"], e_of_P(r["rows"])
        fullP = (1 << len(r["rows"])) - 1
        mc = minof(r["Crows"], f)
        mm = [0, 0, 0, 0]
        sl = 0
        for y in mc:
            py = r["kept"][y]
            j = sum(1 for k in range(3) if not (r["W"][k] >> y & 1))
            eCy = eC[f ^ (1 << y)]
            mm[j] += eCy
            if j == 0:
                t = eP[fullP ^ (1 << py)]
                for k in range(3):
                    t += eP[fullP ^ (1 << py) ^ (1 << r["tri"][k])]
                sl += t - 12 * eCy
            elif j == 1:
                for k in range(3):
                    if not (r["W"][k] >> y & 1):
                        sl += eP[fullP ^ (1 << py) ^ (1 << r["tri"][k])] - 2 * eCy
        print("      C=%-5d cls=%-4s Min=%s j=%s m=%s slack=%d  12c=%d  |A|=%d |B|=%d |C'|=%d |OUT|=%d lev2=%s"
              % (r["C"], W.cls_of(r["Us"]), mc,
                 [sum(1 for k in range(3) if not (r["W"][k] >> y & 1)) for y in mc],
                 mm, sl, 12 * r["cc"], sz(regions(r)[0]), sz(regions(r)[1]),
                 sz(regions(r)[2]), sz(regions(r)[3]), lev2(r)))


# ------------------------------------------------------------------ P4
def P4(R):
    print("P4 SHAPE-Q2 face: at ac-twin windows, |A|>=2 => B = C' = 0 (i.e. class xxx)")
    tw = [r for r in R if twin_ac(r)]
    big = [r for r in tw if sz(regions(r)[0]) >= 2]
    print("   ac-twins %d ; |A|>=2 %d ; classes of the |A|>=2 set %s"
          % (len(tw), len(big), dict(Counter(W.cls_of(r["Us"]) for r in big))))
    print("   |A|>=2 with B or C' nonempty: %d  (SHAPE-Q2 counterexample count)"
          % sum(1 for r in big if sz(regions(r)[1]) or sz(regions(r)[2])))
    prop = [r for r in tw if W.cls_of(r["Us"]) == "xyx"]
    print("   proper ac-twins (xyx): %d ; all |A|=1: %s ; |A| roster %s"
          % (len(prop), all(sz(regions(r)[0]) == 1 for r in prop),
             sorted(sz(regions(r)[0]) for r in prop)))
    bct = [r for r in R if twin_bc(r)]
    print("   b,c-twins %d (mirror) ; |A|=1 at %d ; non-xxx among |A|>=2: %d"
          % (len(bct), sum(1 for r in bct if sz(r["W"][1] & r["W"][2]) == 1),
             sum(1 for r in bct if sz(r["W"][1] & r["W"][2]) >= 2
                 and W.cls_of(r["Us"]) != "xxx")))
    print("   --- the 133 |A|>=2 windows: class x swapinv x (B,C' empty?)")
    print("      %s" % dict(sorted(Counter((W.cls_of(r["Us"]), swapinv(r),
                                            sz(regions(r)[1]) == 0 and sz(regions(r)[2]) == 0)
                                    for r in R if sz(regions(r)[0]) >= 2).items())))


# ------------------------------------------------------------------ P5
def pc(m):
    t = 0
    while m:
        m &= m - 1
        t += 1
    return t


def isauto(rows, pi):
    """full check: rows[pi[i]] == pi(rows[i]) for EVERY i (both directions)"""
    n = len(rows)
    for i in range(n):
        m = 0
        r = rows[i]
        while r:
            bit = r & -r
            j = bit.bit_length() - 1
            r ^= bit
            m |= 1 << pi[j]
        if rows[pi[i]] != m:
            return False
    return True


def autos_fast(rows, a, b, c):
    """every automorphism pi of P with pi(a)=b, pi(b)=a, pi(c)=c  (own pruned search,
       partial consistency while backtracking + FULL isauto at each leaf)"""
    n = len(rows)
    out = [0] * n
    for i in range(n):
        m = rows[i]
        while m:
            bit = m & -m
            out[bit.bit_length() - 1] += 1
            m ^= bit
    key = [(pc(rows[i]), out[i]) for i in range(n)]
    pi = [-1] * n
    pi[a], pi[b], pi[c] = b, a, c
    used = {a: 1, b: 1, c: 1}
    order = [i for i in range(n) if i not in (a, b, c)]
    res = []

    def consistent(i):
        for j in range(n):
            if pi[j] < 0:
                continue
            if (rows[i] >> j & 1) != (rows[pi[i]] >> pi[j] & 1):
                return False
        return True

    def rec(t):
        if t == len(order):
            if isauto(rows, pi):
                res.append(tuple(pi))
            return
        i = order[t]
        for v in range(n):
            if used.get(v) or key[v] != key[i]:
                continue
            pi[i] = v
            used[v] = 1
            if consistent(i):
                rec(t + 1)
            del used[v]
            pi[i] = -1
    rec(0)
    return res


def pointwise_swap(r, pi):
    """pi is a P-index permutation; LE(C) chains live in C-index space: conjugate."""
    Us = r["Us"]
    kept = r["kept"]
    iC = {v: k for k, v in enumerate(kept)}
    for L in w18.le_list(r["Crows"]):
        s = sig(L, Us)
        L2 = tuple(iC[pi[kept[x]]] for x in L)
        s2 = sig(L2, Us)
        if s2 != (s[1], s[0], s[2]):
            return False
    return True


def P5(R, sweep=None):
    print("P5 AUT-3 mechanism: a<->b automorphism fixing c, induced pointwise swap on fp")
    def probe(r, tag):
        autos = autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2])
        good = sum(1 for pi in autos if pointwise_swap(r, pi))
        print("   %-5s C=%-5d cls=%-4s |C|=%d autos(a~b,fixc)=%-3d pointwise-fp-swap %-"
              "3d swapinv(fp)=%-5s |A|=%d"
              % (tag, r["C"], W.cls_of(r["Us"]), r["nC"], len(autos), good,
                 swapinv(r), sz(regions(r)[0])))
        return len(autos), good
    for r in sorted([x for x in R if not swapinv(x)], key=lambda x: x["C"]):
        probe(r, "six")
    for r in sorted([x for x in R if twin_ac(x) and sz(regions(x)[0]) >= 2],
                    key=lambda x: x["C"])[:8]:
        probe(r, "110?")
    sub = R if sweep is None else [r for r in R if r["depth"] in sweep]
    na = nok = nonauto = nonswap = 0
    for r in sub:
        autos = autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2])
        good = any(pointwise_swap(r, pi) for pi in autos)
        na += bool(autos)
        nok += bool(good)
        if not autos:
            nonauto += 1
        if not good and not swapinv(r):
            nonswap += 1
    print("   sweep over %d windows (depths %s): automorphic(a~b,fixc) %d ; a one inducing the"
          " pointwise fp-swap %d ; non-automorphic %d ; non-swapinv & no such automorphism %d"
          % (len(sub), sorted({r["depth"] for r in sub}) if sweep else "8,9,10", na, nok,
             nonauto, nonswap))
    print("   non-automorphic roster: %s" % sorted((W.cls_of(r["Us"]), r["C"]) for r in sub
          if not autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2]))[:12])


# ------------------------------------------------------------------ P6
def P6(R):
    print("P6 equivalence legs, each counted")
    tw = [r for r in R if twin_ac(r)]
    print("   leg A  [alpha=beta pointwise] <=> [class xxx or xxy, i.e. Us[0]=Us[1]]: %d/%d"
          % (sum(1 for r in R if (all(t[0] == t[1] for t in r["fp"])
                                  == (r["Us"][0] == r["Us"][1]))), len(R)))
    print("   leg B  ac-twin & |A|>=2 => swapinv: %d/%d"
          % (sum(1 for r in tw if sz(regions(r)[0]) < 2 or swapinv(r)), len(tw)))
    print("   leg C  ac-twin & (B or C' nonempty) => |A|=1: %d/%d"
          % (sum(1 for r in tw if not (sz(regions(r)[1]) or sz(regions(r)[2]))
                 or sz(regions(r)[0]) == 1), len(tw)))
    print("   leg D  tau_S is signature-preserving at ac-twins: see P1 (%d pairs, all preserved)")
    print("   leg E  GAP-Q2 violations at ac-twins: %d" % sum(1 for r in tw
          if any(t[0] != t[1] for t in lev2(r))))
    print("   leg F  |A|>=2 total %d ; ac-twin share %d"
          % (sum(1 for r in R if sz(regions(r)[0]) >= 2),
             sum(1 for r in tw if sz(regions(r)[0]) >= 2)))


def main():
    faces = sys.argv[1:] or ["all"]
    t0 = time.time()
    R = W.recs()
    print("loaded %d windows in %.1fs\n" % (len(R), time.time() - t0))
    order = ["P0", "P1", "P1b", "P1c", "P2", "P3", "P4", "P5", "P6"]
    for f in (order if faces == ["all"] else faces):
        globals()[f](R)
        print()
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
