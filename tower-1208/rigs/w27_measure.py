"""Desk EXIT (20261208) -- the 3:2 G-carrier law measured as an EXIT-TIMES statement.

Own rig (GP841).  Primitives (mask DP, strip/remap/firstpos, win_iter) reused
read-only from w18_rgamma.py; every functional (d3, d2, T, G) coded HERE.

Setting: Q = P + z, D = {a,b,c} a 3-element antichain ideal, C = P\\D a nonempty
filter.  U_x = upward closure of x inside C (a filter of C), W_x = C\\U_x (an
ideal of C).  For L in LE(C) the firstpos triple (alpha,beta,gamma)(L) is exactly
the TRIPLE OF EXIT TIMES: alpha(L) = min{ i : L_i notin W_a }.
M(alpha,beta,gamma) = #{ L in LE(C) : fp(L) = (alpha,beta,gamma) }.

G(alpha,beta,gamma) = d3 + (min(alpha,beta)-gamma-2)(beta-alpha) + min(alpha,gamma)
                      - min(beta,gamma)
R-corr  <=>  sum_L G(fp(L)) = 0   (desk M L5/L6).
Carriers: G(1,2,g) = 2(g+1) so G(1,2,1)=+4, G(2,1,2)=-6, G(1,2,2)=+6, G(2,1,1)=-4.

FACES
  X0  validation: own Us/fp vs the 1,403 and 398 dumps; |P|<=8 C1 census
  X1  U-pattern classification (xxx/xxy/xyx/yzz/xyz) at 106 / 398 / 1403
  X2  per-window G-carrier multiset: sum(G), sign counts, ratio face
  X3  SHARP LAW by class:
        xyx  M(1,2,1) : M(2,1,2)   (expect 3:2)
        yzz  M(1,2,2) : M(2,1,1)   (expect 2:3)
        xyz  swap-pair ratios M(t) : M(swap t) for every carrier type (expect 1:1)
        xxy, xxx: carrier-free check (G = 0 pointwise)  -> 1:1 at window level
  X4  every window whose ratio is not in {3:2, 2:3, 1:1}, printed fully by class
  X5  the six: exit-time structure face (Min(C), W_a, W_b, the carrier-generating
        elements, and the e-sums of the exit-times formula)
  X6  twin-box algebra: is the law functional 2x_(1,2,1)-3x_(2,1,2) in the span of
        the C1 rows RESTRICTED to alpha=gamma multisets?  witnesses if not.
Usage: python w27_measure.py [X0|X1|X2|X3|X4|X5|X6|all]
"""
import sys, os, json, time
from collections import Counter
from fractions import Fraction
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18                                        # read-only prims

DUMP10 = os.path.join(HERE, "w20-c1-dump-10.jsonl")
DUMP9 = os.path.join(HERE, "w20-c1-dump-9.jsonl")

# ------------------------------------------------------------- own functionals
_P = {}


def P(u, v, g):
    key = (u, v, g)
    t = _P.get(key)
    if t is None:
        s = 0
        for i in range(u + 1):
            for j in range(i + 1, v + 1):
                s += (g + 1) + (1 if i <= g else 0) + (1 if j <= g else 0)
        t = s
        _P[key] = t
    return t


def d3(a, b, g):
    return P(a, b, g) - P(b, a, g)


def d2(a, b, g):
    return (min(a, b) + 1) * (b - a)


def T(a, b, g):
    return d3(a, b, g) + d2(a, b, g)


def G(a, b, g):
    return d3(a, b, g) + (min(a, b) - g - 2) * (b - a) + min(a, g) - min(b, g)


def cls_of(Us):
    a, b, c = Us
    if a == b == c:
        return "xxx"
    if a == b:
        return "xxy"
    if a == c:
        return "xyx"
    if b == c:
        return "yzz"
    return "xyz"


def rat(m, n):
    if m == 0 and n == 0:
        return "0:0"
    if n == 0:
        return "%d:0" % m
    if m == 0:
        return "0:%d" % n
    g = gcd(m, n)
    return "%d:%d" % (m // g, n // g)


# ------------------------------------------------------------- own exit times
def exit_times(rows, C, tri):
    """(Us in C-space, fp triples over LE(C), Crows, kept, up-in-P)"""
    Dmask = 0
    for t in tri:
        Dmask |= 1 << t
    e, idl, up = w18.dp_all(rows)
    Crows, kept = w18.strip(rows, Dmask)
    iC = {v: k for k, v in enumerate(kept)}
    Us = [w18.remap(up[t] & C, iC) for t in tri]
    return Us, w18.firstpos(Crows, Us), Crows, kept, up, e, idl


def win8():
    """all C1 |D|=3 antichain windows at |P| <= 8 (own C1 test)."""
    out = []
    for n in range(4, 9):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in w18.win_iter(n):
            kap = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
            if eP != 2 * sum(E) + 12 * cc:
                continue
            if not (kap[0] == kap[1] == kap[2]):
                continue
            Us, fp, Crows, kept, upP, e2, idl2 = exit_times(rows, C, x)
            out.append(dict(n=n, rows=rows, C=C, tri=tuple(x), A=A, E=E, cc=cc,
                            e=eP, mu=mu, Us=Us, fp=fp, Crows=Crows, kept=kept))
    return out


def load(p):
    return [json.loads(l) for l in open(p)]


def recs_all():
    """uniform view of the three depths: |P|<=8 census + dump9 + dump10"""
    R = []
    for w in win8():
        R.append(dict(depth="8", **w))
    for p, lab in ((DUMP9, "9"), (DUMP10, "10")):
        for r in load(p):
            rows = tuple(r["rows"])
            tri = tuple(r["tri"])
            Us, fp, Crows, kept, upP, e, idl = exit_times(rows, r["C"], tri)
            R.append(dict(depth=lab, rows=rows, C=r["C"], tri=tri, A=r["A"],
                          E=r["E"], cc=r["cc"], e=r["e"], mu=r["mu"], Us=Us,
                          fp=fp, Crows=Crows, kept=kept, dump_us=r["Us"],
                          dump_fp=[tuple(t) for t in r["fp"]],
                          swap=r["swap"], cmin=r["cmin"], minP=r["minP"]))
    return R


def carriers(fp):
    c = Counter(G(*t) for t in fp)
    return Counter({k: v for k, v in c.items() if k})


def mult(fp):
    return Counter(fp)


# ----------------------------------------------------------------- faces
def X0(R):
    print("X0  validation: own Us/fp vs dumps; |P|<=8 C1 census")
    bad = Counter()
    for r in R:
        if r["depth"] == "8":
            continue
        if list(r["Us"]) != list(r["dump_us"]):
            bad["Us"] += 1
        if Counter(r["fp"]) != Counter(r["dump_fp"]):
            bad["fp-multiset"] += 1
        if sum(G(*t) for t in r["fp"]) != 0:
            bad["sumG!=0"] += 1
        if sum(T(*t) for t in r["fp"]) != 0:
            bad["sumT!=0"] += 1
    print("   dump records %d  mismatches %s  (expect {})"
          % (sum(1 for r in R if r["depth"] != "8"), dict(bad)))
    print("   |P|<=8 C1 windows (own test): %d  (expect 106)"
          % sum(1 for r in R if r["depth"] == "8"))
    print("   |LE(C)| ranges: 8:%d  9:%d  10:%d windows"
          % tuple(sum(1 for r in R if r["depth"] == d) for d in ("8", "9", "10")))


def X1(R):
    print("X1  U-pattern classification (exit-time ideals W_x = C\\U_x)")
    for d in ("8", "9", "10"):
        c = Counter(cls_of(r["Us"]) for r in R if r["depth"] == d)
        print("   |P|<=%s : %s" % (d, dict(sorted(c.items()))))
    c = Counter((cls_of(r["Us"]), r.get("swap")) for r in R if r["depth"] == "10")
    print("   depth-10 class x swap-field: %s" % sorted((str(k), v) for k, v in c.items()))


def X2(R):
    print("X2  per-window G-carrier face: sign counts, mass balance, ratio")
    stat = Counter()
    tab = Counter()
    for r in R:
        car = carriers(r["fp"])
        s = sum(k * v for k, v in car.items())
        m = sum(k * v for k, v in car.items() if k > 0)
        n = sum(-k * v for k, v in car.items() if k < 0)
        mp = sum(v for k, v in car.items() if k > 0)
        mn = sum(v for k, v in car.items() if k < 0)
        stat[(r["depth"], cls_of(r["Us"]), s == 0)] += 1
        if s != 0:
            print("   UNBALANCED  depth %s cls %s rows=%s C=%s sum(G)=%d car=%s"
                  % (r["depth"], cls_of(r["Us"]), r["rows"], r["C"], s,
                     dict(car)))
        if not car:
            tab[(r["depth"], cls_of(r["Us"]), "carrier-free")] += 1
        else:
            tab[(r["depth"], cls_of(r["Us"]),
                 "counts %s mass %s" % (rat(mp, mn), "balance"))] += 1
            if m != n:
                print("   MASS IMBALANCE depth %s cls %s C=%s mass+ %d mass- %d"
                      % (r["depth"], cls_of(r["Us"]), r["C"], m, n))
    for k in sorted(stat):
        print("   depth %s cls %-4s sum(G)==0: %s" % (k[0], k[1], k[2]))
    print("   carrier-ratio tally by (depth, class):")
    for k in sorted(tab, key=str):
        print("      %-4s %-4s %-30s : %d" % (k[0], k[1], k[2], tab[k]))


def X3(R):
    print("X3  SHARP LAW per class")
    agg = Counter()
    for d in ("8", "9", "10"):
        for klass in ("xyx", "yzz", "xyz", "xxy", "xxx"):
            ws = [r for r in R if r["depth"] == d and cls_of(r["Us"]) == klass]
            if not ws:
                continue
            print("   depth %s  class %s : %d windows" % (d, klass, len(ws)))
            for r in ws:
                M = mult(r["fp"])
                car = carriers(r["fp"])
                if klass == "xyx":
                    a, b = M[(1, 2, 1)], M[(2, 1, 2)]
                    extra = {t: v for t, v in M.items()
                             if G(*t) and t not in ((1, 2, 1), (2, 1, 2))}
                    print("      C=%-5d k=%-3s M(1,2,1)=%-4d M(2,1,2)=%-4d  ratio %s  |LE C|=%-4d %s"
                          % (r["C"], rat(a, b) if b else "-", a, b, rat(a, b),
                             len(r["fp"]),
                             ("extra carriers %s" % extra) if extra else ""))
                elif klass == "yzz":
                    a, b = M[(1, 2, 2)], M[(2, 1, 1)]
                    extra = {t: v for t, v in M.items()
                             if G(*t) and t not in ((1, 2, 2), (2, 1, 1))}
                    print("      C=%-5d M(1,2,2)=%-4d M(2,1,1)=%-4d  ratio %s  |LE C|=%-4d %s"
                          % (r["C"], a, b, rat(a, b), len(r["fp"]),
                             ("extra carriers %s" % extra) if extra else ""))
                elif klass == "xyz":
                    # every carrier type pairs with its (a,b)-swap
                    types = sorted({t for t in M if G(*t)})
                    bads = []
                    for t in types:
                        sw = (t[1], t[0], t[2])
                        if G(*sw) != -G(*t):
                            bads.append("antisym-fail %s" % (t,))
                        if M[t] != M.get(sw, 0):
                            bads.append("ratio %s(%d):%s(%d)"
                                        % (t, M[t], sw, M.get(sw, 0)))
                    print("      C=%-5d |LE C|=%-4d carriers %s  %s"
                          % (r["C"], len(r["fp"]),
                             {t: M[t] for t in types},
                             "ALL 1:1" if not bads else "VIOLATIONS %s" % bads))
                else:
                    agg[(d, klass)] += 1
                    if any(G(*t) for t in M):
                        agg[(d, klass, "HAS CARRIERS")] += 1
    for k in sorted(agg, key=str):
        if isinstance(k, tuple) and len(k) == 2:
            print("   twin-class aggregate %s: %d windows" % (str(k), agg[k]))
        else:
            print("      !! %s : %d" % (str(k), agg[k]))


def X4(R):
    print("X4  windows whose carrier ratio is NOT 3:2 / 2:3 / 1:1")
    bad = Counter()
    roster = []
    for r in R:
        car = carriers(r["fp"])
        if not car:
            continue
        # group by |G| magnitude: pair counts of + and - sides per magnitude-class
        pos = [(k, v) for k, v in car.items() if k > 0]
        neg = [(-k, v) for k, v in car.items() if k < 0]
        mp = sum(v for _, v in pos)
        mn = sum(v for _, v in neg)
        ok = rat(mp, mn) in ("3:2", "2:3", "1:1")
        if not ok:
            bad[r["depth"], cls_of(r["Us"])] += 1
            roster.append((r["depth"], cls_of(r["Us"]), r["C"], dict(car),
                           mp, mn, rat(mp, mn)))
    print("   violating windows: %d  (by depth/class: %s)"
          % (len(roster), dict(map(lambda kv: (str(kv[0]), kv[1]), bad.items()))))
    for x in roster:
        print("      depth %s cls %s C=%s carriers=%s counts +%d/-%d ratio %s" % x)
    # per-class ratio histogram (count-side ratio of carriers)
    hist = Counter()
    for r in R:
        car = carriers(r["fp"])
        if not car:
            continue
        mp = sum(v for k, v in car.items() if k > 0)
        mn = sum(v for k, v in car.items() if k < 0)
        hist[(r["depth"], cls_of(r["Us"]), rat(mp, mn),
              tuple(sorted({abs(k) for k in car})))] += 1
    print("   carrier count-ratio histogram by (depth, class, ratio, |G| mags):")
    for k in sorted(hist, key=str):
        print("      %-4s %-4s ratio %-5s mags %-14s : %d"
              % (k[0], k[1], k[2], str(k[3]), hist[k]))


def X5(R):
    print("X5  the six swap-false windows: exit-time structure")
    six = [r for r in R if r["depth"] == "10" and not r.get("swap", True)]
    print("   swap==false records: %d (expect 6)" % len(six))
    for r in sorted(six, key=lambda z: z["C"]):
        rows = r["rows"]
        n = len(rows)
        C = r["C"]
        a, b, c3 = r["tri"]
        Cel = [i for i in range(n) if C >> i & 1]
        minC = [i for i in Cel if rows[i] & C == 0]
        # W masks in P-space
        up = w18.up_masks(rows)
        Wa = C & ~up[a]
        Wb = C & ~up[b]
        Wc = C & ~up[c3]
        A_ = Wa & Wb
        B_ = Wa & ~Wb
        Cc = Wb & ~Wa
        Dd = C & ~(Wa | Wb)
        def mask2set(m):
            return [i for i in range(n) if m >> i & 1]
        M = mult(r["fp"])
        print("   C=%d rows=%s tri=%s cls=%s  |LE(C)|=%d  Min(C)=%s"
              % (r["C"], rows, r["tri"], cls_of(r["Us"]), len(r["fp"]), minC))
        print("      W_a=%s W_b=%s W_c=%s  |  A=Wa&Wb=%s  B=Wa-Wb=%s  C'=Wb-Wa=%s  D=%s"
              % (mask2set(Wa), mask2set(Wb), mask2set(Wc),
                 mask2set(A_), mask2set(B_), mask2set(Cc), mask2set(Dd)))
        print("      M: %s" % dict(sorted(M.items())))
        print("      carriers: %s  (G-values, count)" % dict(sorted(carriers(r["fp"]).items())))
        print("      masses e=%s A=%s E=%s c=%s mu=%s kappa=%s"
              % (r["e"], r["A"], r["E"], r["cc"], r["mu"],
                 [r["A"][0] - 2 * r["E"][2], r["A"][1] - 2 * r["E"][1],
                  r["A"][2] - 2 * r["E"][0]]))
        # the x-cut: Min(C) intersect A ; carrier generators
        minC_A = [i for i in minC if A_ >> i & 1]
        print("      Min(C) cap A = %s ;  Min(C\\x) cap B / cap C' generator sets:"
              % minC_A)
        for x in minC_A:
            rem = C & ~(1 << x)
            mins = [i for i in Cel if i != x and rows[i] & rem == rows[i] & C & ~(1 << x)]
            mins = [i for i in Cel if i != x and (rows[i] & (rem)) == 0]
            print("         x=%s: Min(C\\x)=%s  B-part=%s  C'-part=%s"
                  % (x, mins, [i for i in mins if B_ >> i & 1],
                     [i for i in mins if Cc >> i & 1]))


def X6(K=8):
    print("X6  twin-box algebra: law functional vs C1 rows restricted to alpha=gamma")
    types = [(a, b, a) for a in range(K + 1) for b in range(K + 1)]
    N = len(types)

    def Eab(t):
        return t[2] + 1

    def Eac(t):
        return t[1] + 1

    def Ebc(t):
        return t[0] + 1

    def Aa(t):
        return (t[1] + 1) * (t[2] + 1) + min(t[1], t[2]) + 1

    def Ab(t):
        return (t[0] + 1) * (t[2] + 1) + min(t[0], t[2]) + 1

    def Ac(t):
        return (t[0] + 1) * (t[1] + 1) + min(t[0], t[1]) + 1

    def Ff(t):
        tot = 0
        for i in range(t[0] + 1):
            for j in range(t[1] + 1):
                for k in range(t[2] + 1):
                    tot += 6 if i == j == k else (2 if i == j or i == k or j == k else 1)
        return tot

    rows_ = []
    names = []

    def add(nm, f):
        rows_.append([Fraction(f(t)) for t in types])
        names.append(nm)

    add("C1a e-2E-12c", lambda t: Ff(t) - 2 * (Eab(t) + Eac(t) + Ebc(t)) - 12)
    add("C1b ka-kb", lambda t: (Aa(t) - 2 * Ebc(t)) - (Ab(t) - 2 * Eac(t)))
    add("C1c kb-kc", lambda t: (Ab(t) - 2 * Eac(t)) - (Ac(t) - 2 * Eab(t)))
    add("const |LE(C)|", lambda t: 1)

    def rank(ms):
        M = [list(r) for r in ms]
        r_ = 0
        for col in range(N):
            piv = None
            for i in range(r_, len(M)):
                if M[i][col] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[r_], M[piv] = M[piv], M[r_]
            pv = M[r_][col]
            M[r_] = [x / pv for x in M[r_]]
            for i in range(len(M)):
                if i != r_ and M[i][col] != 0:
                    f = M[i][col]
                    M[i] = [x - f * y for x, y in zip(M[i], M[r_])]
            r_ += 1
            if r_ == len(M):
                break
        return r_

    def law(t):
        return 2 if t == (1, 2, 1) else (-3 if t == (2, 1, 2) else 0)

    def sumG(t):
        return G(*t)

    r_sys = rank(rows_)
    print("   twin box 0..%d: %d types; rank(C1 rows + const) = %d"
          % (K, N, r_sys))
    for nm, f in (("law 2x(1,2,1)-3x(2,1,2)", law), ("sum G", sumG)):
        rr = rank(rows_ + [[Fraction(f(t)) for t in types]])
        print("   rank(C1 + %s) = %d  =>  in span: %s" % (nm, rr, rr == r_sys))
    # witnesses: integer multisets in the twin box, C1 true, law violated
    print("   twin-box C1 witnesses with sum(G) != 0 (desk M L7 family):")
    for ms in ([(0, 2, 0), (2, 1, 2)], [(1, 2, 2), (2, 0, 0)],
               [(0, 2, 0), (1, 1, 1), (2, 1, 2)], [(0, 3, 0), (1, 4, 1), (3, 0, 3)]):
        e = sum(Ff(t) for t in ms)
        c = len(ms)
        E = [sum(Eab(t) for t in ms), sum(Eac(t) for t in ms), sum(Ebc(t) for t in ms)]
        A = [sum(Aa(t) for t in ms), sum(Ab(t) for t in ms), sum(Ac(t) for t in ms)]
        kap = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
        mu = sum(Ff(t) + Aa(t) + Ab(t) + Ac(t) + 2 * (Eab(t) + Eac(t) + Ebc(t)) + 6
                 for t in ms)
        sg = [Fraction(e + A[1] + A[2] + 2 * E[2], mu),
              Fraction(e + A[0] + A[2] + 2 * E[1], mu),
              Fraction(e + A[0] + A[1] + 2 * E[0], mu)]
        print("      %s : e=%d A=%s E=%s c=%d kap=%s sigma=%s  sum(G)=%d  M(1,2,1)=%d M(2,1,2)=%d"
              % (ms, e, A, E, c, kap, [str(s) for s in sg], sum(G(*t) for t in ms),
                 ms.count((1, 2, 1)), ms.count((2, 1, 2))))


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    R = None
    if which in ("X0", "X1", "X2", "X3", "X4", "X5", "all"):
        R = recs_all()
    if which in ("X0", "all"):
        X0(R)
    if which in ("X1", "all"):
        X1(R)
    if which in ("X2", "all"):
        X2(R)
    if which in ("X3", "all"):
        X3(R)
    if which in ("X4", "all"):
        X4(R)
    if which in ("X5", "all"):
        X5(R)
    if which in ("X6", "all"):
        X6()
    print("(%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
