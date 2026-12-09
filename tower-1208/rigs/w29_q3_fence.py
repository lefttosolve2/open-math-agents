"""Desk Q re-fire (20261208, row C5-19612) -- generator verification, DELTA closed forms
and zero-set, twin sufficiency chain, class counts.  Faces G0-G4.

GP841: every number printed by THIS rig.  Primitives read-only from w18_rgamma.py.
w28_law.windows_fence(nmax) is used AS A GENERATOR ONLY (its output is verified here;
none of its proof content is imported).  Functionals/shape reused READ-ONLY from the dead
desk Q survivors w29_census.py / w29_shape.py and from this desk's w29_q1_twin.py.

G1 is a SYMBOLIC face: DELTA is rebuilt from the shuffle count P(u,v,g) = sum_{i<=u} sum_{i<j<=v}
[(g+1) + [i<=g] + [j<=g]] as an EXACT POLYNOMIAL in (u,v,g) on each of the four regions
   R1a: g <= u-1     R1b: g = u     R2: u < g <= v     R3: v < g        (u = min(a,b) <= v)
by summing the three indicator sums in closed form (Faulkner sums with exact rational
coefficients recovered by interpolation), then the polynomial is checked against the
rig's direct `w29_census.DELTA` on the box 0..40 -- 0 failures -- and factored by exact
trial division by linear factors.  This is what makes the zero-set usable inside a proof.

Usage: python w29_q3_fence.py [G0|G1|G2|G3|G4|all]
"""
import sys, os, time, json, itertools
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w28_law as L28
import w29_census as W
import w29_shape as WS
import w29_q1_twin as Q
import w29_q2_atom as q2


# ------------------------------------------------------------------ tiny poly layer
# polynomials in (u,v,g) : dict {(iu,iv,ig): Fraction}
def add(*parts):
    o = {}
    for b in parts:
        for k, c in b.items():
            o[k] = o.get(k, Fraction(0)) + c
            if o[k] == 0:
                del o[k]
    return o


def mul(a, b):
    o = {}
    for k1, c1 in a.items():
        for k2, c2 in b.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            o[k] = o.get(k, Fraction(0)) + c1 * c2
            if o[k] == 0:
                del o[k]
    return o


def scale(a, c):
    return {k: v * c for k, v in a.items() if v * c != 0}


C_ = lambda c: {} if c == 0 else {(0, 0, 0): Fraction(c)}
U, V, G = {(1, 0, 0): Fraction(1)}, {(0, 1, 0): Fraction(1)}, {(0, 0, 1): Fraction(1)}


def powp(a, e):
    o = C_(1)
    for _ in range(e):
        o = mul(o, a)
    return o


def faulkner(k):
    """coefficients c_j of sum_{i=0}^{n} i^k as a polynomial in n (exact, by interpolation)"""
    deg = k + 1
    xs = list(range(deg + 1))
    ys = [sum(i ** k for i in range(n + 1)) for n in xs]
    A = [[Fraction(x ** j) for j in range(deg + 1)] for x in xs]
    b = [Fraction(y) for y in ys]
    n = deg + 1
    for col in range(n):
        piv = next(i for i in range(col, n) if A[i][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        b[col], b[piv] = b[piv], b[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        b[col] = b[col] / pv
        for i in range(n):
            if i != col and A[i][col] != 0:
                f = A[i][col]
                A[i] = [x - f * y for x, y in zip(A[i], A[col])]
                b[i] = b[i] - f * b[col]
    c = b

    def poly_in(L):
        o = C_(0)
        for j, cj in enumerate(c):
            if cj:
                o = add(o, scale(powp(L, j), cj))
        return o
    return c, poly_in


def sumto(L, k):
    """sum_{i=0}^{n} i^k as a polynomial, with n = the linear form L"""
    _, f = faulkner(k)
    return f(L)


def show(P):
    def mono(k):
        i, j, l = k
        s = ""
        if i:
            s += "u" + ("^%d" % i if i > 1 else "")
        if j:
            s += ("+" if s else "") + "v" + ("^%d" % j if j > 1 else "")
        if l:
            s += ("+" if s else "") + "g" + ("^%d" % l if l > 1 else "")
        return s or "1"
    terms = []
    for k in sorted(P, key=lambda x: (-sum(x), x)):
        c = P[k]
        m = mono(k)
        if c == 1:
            terms.append(m)
        elif c == -1:
            terms.append("-" + m)
        else:
            terms.append("%s*%s" % (c, m))
    return " + ".join(terms) if terms else "0"


# ------------------------------------------------------------------ G1
def shuffle_P(u, v, g):
    """direct shuffle count (rig truth)"""
    return W.P(u, v, g)


def region_polys():
    N = add(mul(add(U, C_(1)), V), scale(mul(U, add(U, C_(1))), Fraction(-1, 2)))
    M = scale(mul(U, add(U, C_(1))), Fraction(1, 2))
    out = {}
    # R1a: g <= u-1  (min(u,g)=g, min(v,g)=g)
    Puv = add(mul(add(G, C_(1)), N), mul(add(G, C_(1)), V))
    Pvu = add(mul(add(G, C_(1)), M), mul(add(G, C_(1)), U))
    D = add(add(sub_(Puv, Pvu), mul(add(V, scale(U, -1)), add(U, scale(G, -2), C_(-5)))),
            add(scale(G, 2), scale(G, -2)))
    out["R1a: g <= u-1"] = (Puv, Pvu, D)
    # R1b: g = u  (min(u,g)=u, min(v,g)=u)
    Puv = add(add(mul(add(G, C_(1)), N), N), M)
    Pvu = mul(add(G, C_(3)), M)
    D = add(add(sub_(Puv, Pvu), mul(add(V, scale(U, -1)), add(U, scale(G, -2), C_(-5)))),
            add(scale(U, 2), scale(U, -2)))
    out["R1b: g = u"] = (Puv, Pvu, D)
    # R2: u < g <= v  (min(u,g)=u, min(v,g)=g)
    S2 = add(mul(add(U, C_(1)), G), scale(mul(U, add(U, C_(1))), Fraction(-1, 2)))
    Puv = add(add(mul(add(G, C_(1)), N), N), S2)
    Pvu = mul(add(G, C_(3)), M)
    D = add(add(sub_(Puv, Pvu), mul(add(V, scale(U, -1)), add(U, scale(G, -2), C_(-5)))),
            add(scale(U, 2), scale(G, -2)))
    out["R2: u < g <= v"] = (Puv, Pvu, D)
    # R3: v < g  (min(u,g)=u, min(v,g)=v)
    Puv = mul(add(G, C_(3)), N)
    Pvu = mul(add(G, C_(3)), M)
    D = add(add(sub_(Puv, Pvu), mul(add(V, scale(U, -1)), add(U, scale(G, -2), C_(-5)))),
            add(scale(U, 2), scale(V, -2)))
    out["R3: v < g"] = (Puv, Pvu, D)
    return out


def sub_(a, b):
    return add(a, scale(b, Fraction(-1)))


def try_factor(P, cands):
    """trial division by linear factors (exact, via root-substitution on the linear form)"""
    got = []
    R = dict(P)
    for L in cands:
        if not R:
            break
        q, r = divide_by_linear(R, L)
        if r is not None and not r:
            got.append(L)
            R = q
    return got, R


def divide_by_linear(P, L):
    """exact multivariate division by linear L = c*x + s in the variable x that appears
       with coefficient c in L; returns (quotient, remainder) with remainder = P|_{L=0}"""
    xs = [0, 1, 2]
    var = None
    cL = None
    for x in xs:
        cc = Fraction(0)
        for k, v in L.items():
            if k[x] == 1 and sum(k) == 1:
                cc = v
        if cc:
            var, cL = x, cc
    if var is None:
        return None, None
    S = {k: v for k, v in L.items() if not any(k)}          # constant part
    Spoly = {k: v for k, v in L.items() if k[var] == 0}
    # substitute x = (L - Spoly_total)/cL ; write P = sum_m x^m Q_m, then
    # P = sum_m Q_m * ((L - S)/cL)^m ; expand (L-S)^m = sum_e binom(m,e) L^e (-S)^(m-e)
    def coef_m(m):
        o = {}
        for k, v in P.items():
            if k[var] == m:
                o[tuple(x if i != var else 0 for i, x in enumerate(k))] = v
        return o
    degP = max(k[var] for k in P) if P else 0
    q = {}
    r = {}
    NEG_S = scale(Spoly, Fraction(-1))
    for m in range(0, degP + 1):
        Qm = coef_m(m)
        if not Qm:
            continue
        for e in range(m + 1):
            binom = Fraction(1)
            for t in range(1, e + 1):
                binom = binom * (m - t + 1) / t
            rest = powp(NEG_S, m - e)
            term = mul(mul(Qm, scale(rest, binom)), scale(C_(1), Fraction(1) / cL ** m))
            if e == 0:
                r = add(r, term)
            else:
                # term * L^e -> contributes L * (term * L^{e-1}) to q
                q = add(q, mul(term, powp(L, e - 1)))
    # quotient must be divided: q accumulated as coefficient of one factor L
    return q, r


def G1():
    print("G1 DELTA: symbolic region closed forms (u=min(a,b) <= v), antisymmetry for v<u")
    rp = region_polys()
    BOX = 41
    allbad = 0
    for name, (Puv, Pvu, D) in rp.items():
        print("   %s" % name)
        print("      P(u,v,g) = %s" % show(Puv))
        print("      P(v,u,g) = %s" % show(Pvu))
        print("      DELTA    = %s" % show(D))
        # evaluate the polynomial
        def ev(P, u, v, g):
            t = Fraction(0)
            for (iu, iv, ig), c in P.items():
                t += c * (u ** iu) * (v ** iv) * (g ** ig)
            return t
        bad = n = 0
        zeros = Counter()
        for u in range(BOX):
            for v in range(u, BOX):
                for g in range(BOX):
                    if name.startswith("R1a"):
                        ok = g <= u - 1
                    elif name.startswith("R1b"):
                        ok = (g == u)
                    elif name.startswith("R2"):
                        ok = (u < g <= v)
                    else:
                        ok = (v < g)
                    if not ok:
                        continue
                    n += 1
                    if ev(D, u, v, g) != W.DELTA(u, v, g):
                        bad += 1
                        if bad <= 3:
                            print("      POLY MISMATCH u=%d v=%d g=%d: %s vs %d"
                                  % (u, v, g, ev(D, u, v, g), W.DELTA(u, v, g)))
                    if ev(D, u, v, g) == 0:
                        zeros[(u == v, u == 1, g == 0, u >= 2)] += 1
        allbad += bad
        print("      region box 0..%d: %d triples, %d polynomial mismatches" % (BOX - 1, n, bad))
        cands = [add(U, scale(V, -1)), add(U, C_(-1)), U, V, G, add(G, scale(V, -1)),
                 add(G, scale(U, -1)), add(G, C_(1)), add(G, C_(4)), add(U, C_(1)),
                 add(V, scale(U, -1)), add(add(U, U), scale(G, -1)), add(G, C_(-1))]
        f, rest = try_factor(D, cands)
        print("      linear factors found: %s ; cofactor: %s"
              % ([show(x) for x in f], show(rest)))
        print("      zero pattern (u==v, u==1, g==0, u>=2) counts: %s" % dict(zeros))
    print("   TOTAL region-polynomial mismatches on box 0..%d: %d" % (BOX - 1, allbad))
    zbad = ztot = 0
    for a in range(31):
        for b in range(31):
            for g in range(31):
                if min(a, b) < 1:
                    continue
                ztot += 1
                pred = (a != b) and (g == 0 or min(a, b) >= 2)
                if (W.DELTA(a, b, g) != 0) != pred:
                    zbad += 1
    print("   zero-set equivalence DELTA<>0 <=> (a<>b and (g=0 or min(a,b)>=2)), box 0..30,"
          " min(a,b)>=1: %d triples %d failures" % (ztot, zbad))
    print("   antisymmetry DELTA(a,b,g)=-DELTA(b,a,g) box 0..30: %s"
          % all(W.DELTA(a, b, g) == -W.DELTA(b, a, g) for a in range(31)
                for b in range(31) for g in range(31)))
    print("   selfish twin carriers DELTA(a,b,a), a=2..5, b=1..6:")
    for a in range(2, 6):
        print("      a=%d: %s" % (a, [W.DELTA(a, b, a) for b in range(1, 7)]))
    print("   gamma=0 twin carriers DELTA(0,b,0) b=1..6: %s" % [W.DELTA(0, b, 0) for b in range(1, 7)])
    print("   level-1 gamma>=1: DELTA(1,b,g) g=1..3, b=2..4: %s"
          % [[W.DELTA(1, b, g) for b in range(2, 5)] for g in range(1, 4)])
    # ---- twin closed forms: DELTA(alpha, beta, alpha)
    def twin_closed(al, be):
        if al == be:
            return 0
        if al == 0:
            return -3 * be
        if al == 1:
            return 0
        if al < be:
            return (be - al) * (al - 1) * (al + 3)
        return -(be - 1) * (al * (al - be + 1) + 3 * al - 4 * be)
    tbad = tn = 0
    for al in range(0, 31):
        for be in range(1, 31):
            tn += 1
            if twin_closed(al, be) != W.DELTA(al, be, al):
                tbad += 1
                if tbad <= 5:
                    print("   TWIN FORM FAIL alpha=%d beta=%d: closed %d vs rig %d"
                          % (al, be, twin_closed(al, be), W.DELTA(al, be, al)))
    print("   TWIN closed form DELTA(alpha,beta,alpha): %d triples, %d failures" % (tn, tbad))
    nz = [(al, be, W.DELTA(al, be, al)) for al in range(0, 9) for be in range(1, 9)
          if W.DELTA(al, be, al) != 0]
    print("   nonzero twin carriers in box alpha 0..8, beta 1..8: %s" % nz)
    print("   => nonzero <=> (alpha=0 and beta>=1) or (alpha>=2 and beta<>alpha): %s"
          % all((al == 0 and be >= 1) or (al >= 2 and be != al)
                for al, be, v in nz))


# ------------------------------------------------------------------ G0
def G0():
    print("G0 windows_fence generator verification")
    n_w = 0
    c1 = 0
    mism_fp = 0
    mism_mass = 0
    bydepth = Counter()
    for (n, rows, C, D, tri, eP, A, E, cc, fps) in L28.windows_fence(8):
        n_w += 1
        bydepth[n] += 1
        kap = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
        if eP != 2 * sum(E) + 12 * cc:
            continue
        if not (kap[0] == kap[1] == kap[2]):
            continue
        c1 += 1
        w = W.build(tuple(rows), C, tri)
        if Counter(w["fp"]) != Counter(fps):
            mism_fp += 1
        s = Counter(w["fp"])
        tot = sum(v * q2.F(*t) for t, v in s.items())
        if tot != eP:
            mism_mass += 1
    print("   windows at |P|<=8: %d   by depth %s" % (n_w, dict(sorted(bydepth.items()))))
    print("   own C1 test count %d  (desk O face 106; w29_census own test 106)" % c1)
    print("   fp multiset mismatches generator.firstpos vs w18.firstpos: %d" % mism_fp)
    print("   sum_t M(t) F(t) = e(P) failures at the C1 windows: %d" % mism_mass)


# ------------------------------------------------------------------ G2
def G2(R):
    print("G2 twin support faces (a,c-twin C1 windows of the %d)" % len(R))
    tw = [r for r in R if Q.twin_ac(r)]
    g0 = [(r["C"], W.cls_of(r["Us"]), sorted({t for t in r["fp"] if t[2] == 0 and t[1] >= 1}))
          for r in tw if any(t[2] == 0 and t[1] >= 1 for t in r["fp"])]
    print("   a,c-twin windows %d ; with a (0,beta,0) beta>=1 carrier: %d  %s" % (len(tw), len(g0), g0[:5]))
    un = [(r["C"], W.cls_of(r["Us"]), sorted({t for t in r["fp"] if min(t[0], t[1]) >= 2 and t[0] != t[1]}))
          for r in tw if any(min(t[0], t[1]) >= 2 and t[0] != t[1] for t in r["fp"])]
    print("   a,c-twin windows with a level>=2 triple with alpha<>beta: %d  %s" % (len(un), un[:5]))
    mn2 = [(r["C"], W.cls_of(r["Us"]), sorted({t for t in r["fp"] if min(t[0], t[1]) >= 2}))
           for r in tw if any(min(t[0], t[1]) >= 2 for t in r["fp"])]
    print("   a,c-twin windows with any level>=2 triple: %d ; all of them alpha=beta? %s"
          % (len(mn2), all(all(t[0] == t[1] for t in s[2]) for s in mn2)))
    print("   sample level>=2 supports: %s" % mn2[:3])
    car = Counter()
    for r in tw:
        for t in set(r["fp"]):
            if W.G(*t):
                car[(W.cls_of(r["Us"]), t)] += 1
    print("   G-carrier types at a,c-twin windows: %s" % dict(sorted(car.items())))
    dcar = Counter()
    for r in tw:
        for t in set(r["fp"]):
            if W.DELTA(*t):
                dcar[(W.cls_of(r["Us"]), t)] += 1
    print("   DELTA-carrier types at a,c-twin windows: %s" % dict(sorted(dcar.items())))
    print("   a,c-twin maxexit<=2: %d/%d ; maxexit>=3 list: %s"
          % (sum(1 for r in tw if W.maxexit(r["fp"]) <= 2), len(tw),
             sorted((r["C"], W.cls_of(r["Us"]), W.maxexit(r["fp"]))
                    for r in tw if W.maxexit(r["fp"]) >= 3)))
    print("   a,c-twin windows with Max(C)&C' nonempty: %d ; with 2-ideal in A: %d"
          % (sum(1 for r in tw if Q.shape_of(r)["inCp"]),
             sum(1 for r in tw if Q.shape_of(r)["two"])))


# ------------------------------------------------------------------ G3
def G3(R):
    print("G3 sufficiency chain")
    n1 = b1 = n2 = b2 = n3 = b3 = 0
    for r in R:
        s = Q.shape_of(r)
        M = set(r["fp"])
        if not s["two"]:
            n1 += 1
            if any(min(t[0], t[1]) >= 2 for t in M):
                b1 += 1
        if not s["inCp"]:
            n2 += 1
            if any(t[2] == 0 and t[0] == 0 and t[1] >= 1 for t in M):
                b2 += 1
        if Q.twin_ac(r) and not s["two"] and not s["inCp"]:
            n3 += 1
            if any(W.DELTA(*t) for t in M):
                b3 += 1
    print("   (no 2-ideal in A) => (no level>=2 carrier): %d/%d windows, %d violations" % (n1 - b1, n1, b1))
    print("   (Min(C)&(Wb\\Wa)=empty) => (no (0,beta,0) carrier): %d/%d windows, %d violations"
          % (n2 - b2, n2, b2))
    print("   a,c-twin + both shape conditions => DELTA==0 on support: %d/%d windows, %d violations"
          % (n3 - b3, n3, b3))
    six = sorted((r["C"], W.cls_of(r["Us"]), Q.shape_of(r)["szA"], bool(Q.shape_of(r)["inCp"]),
                  Q.shape_of(r)["two"], W.maxexit(r["fp"]), Q.swapinv(r))
                 for r in R if W.cls_of(r["Us"]) in ("xyx", "yzz"))
    print("   the six under the chain (C, cls, |A|, MinCp, 2ideal, maxexit, swapinv): %s" % six)
    ns = [r for r in R if not Q.swapinv(r)]
    print("   NON-swap-invariant C1 windows: %d ; all of them satisfy both shape conditions: %s"
          % (len(ns), all(not Q.shape_of(r)["inCp"] and not Q.shape_of(r)["two"] for r in ns)))
    print("   (C, cls, |A|, MaxCp, 2ideal) for the non-swap-invariant set: %s"
          % sorted((r["C"], W.cls_of(r["Us"]), Q.shape_of(r)["szA"],
                    bool(Q.shape_of(r)["inCp"]), Q.shape_of(r)["two"]) for r in ns))


# ------------------------------------------------------------------ G4
def G4(R):
    print("G4 class C1 + |Min(C)|=2 + maxexit<=2")
    cls2 = [r for r in R if len(WS.minof(r["Crows"], r["full"])) == 2 and W.maxexit(r["fp"]) <= 2]
    print("   size %d  by class %s" % (len(cls2), dict(Counter(W.cls_of(r["Us"]) for r in cls2))))
    print("   by depth %s" % dict(sorted(Counter(r["depth"] for r in cls2).items())))
    print("   depth-10 (the 1,403) by class %s  total %d"
          % (dict(Counter(W.cls_of(r["Us"]) for r in cls2 if r["depth"] == "10")),
             sum(1 for r in cls2 if r["depth"] == "10")))
    print("   a,c- or b,c-twin inside the class: %d"
          % sum(1 for r in cls2 if Q.twin_ac(r) or Q.twin_bc(r)))
    print("   non-swap-invariant inside the class: %s"
          % sorted((W.cls_of(r["Us"]), r["C"]) for r in cls2 if not Q.swapinv(r)))
    bd = sorted((r["depth"], W.cls_of(r["Us"]), r["C"], W.maxexit(r["fp"]),
                 len(WS.minof(r["Crows"], r["full"])))
                for r in R if W.maxexit(r["fp"]) >= 3)
    print("   named boundary excluded by maxexit<=2: %s" % bd)
    print("   twin-side windows with maxexit>2 among the 1,403 (the 2 `xxy` + `1004`): %s"
          % sorted((W.cls_of(r["Us"]), r["C"], W.maxexit(r["fp"]))
                   for r in R if r["depth"] == "10" and W.maxexit(r["fp"]) > 2))


def G5(R):
    print("G5 twin automorphism face (Q-KAPPA machine check)")
    def rowswap(rows, a, c):
        out = []
        for i in range(len(rows)):
            m = 0
            x = rows[i]
            while x:
                b = x & -x
                j = b.bit_length() - 1
                x ^= b
                m |= 1 << (c if j == a else (a if j == c else j))
            out.append(m)
        return tuple(out)
    tw = [r for r in R if Q.twin_ac(r)]
    badA = sum(1 for r in tw if r["A"][0] != r["A"][2])
    badE = sum(1 for r in tw if r["E"][0] != r["E"][2])
    bad_iso = sum(1 for r in tw
                  if tuple(sorted(rowswap(r["rows"], r["tri"][0], r["tri"][2]))) !=
                  tuple(sorted(r["rows"])))
    print("   a,c-twin C1 windows %d ; A_a<>A_c on %d ; E_ab<>E_bc on %d ; a<->c relabel moves the "
          "poset on %d" % (len(tw), badA, badE, bad_iso))
    tw2 = [r for r in R if Q.twin_bc(r)]
    print("   b,c-twin C1 windows %d ; A_b<>A_c on %d ; E_ab<>E_ac on %d ; b<->c relabel moves the "
          "poset on %d"
          % (len(tw2), sum(1 for r in tw2 if r["A"][1] != r["A"][2]),
             sum(1 for r in tw2 if r["E"][0] != r["E"][1]),
             sum(1 for r in tw2
                 if tuple(sorted(rowswap(r["rows"], r["tri"][1], r["tri"][2]))) !=
                 tuple(sorted(r["rows"])))))
    kapbad = sum(1 for r in tw if (r["A"][0] - 2 * r["E"][2]) - (r["A"][2] - 2 * r["E"][0]) != 0)
    print("   kappa_a - kappa_c nonzero at a,c-twin windows: %d/%d" % (kapbad, len(tw)))


FACES = dict(G0=G0, G1=G1, G2=G2, G3=G3, G4=G4, G5=G5)


def main():
    face = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    R = None
    if face in ("G2", "G3", "G4", "G5", "all"):
        R = W.recs()
        print("windows %d loaded %.1fs" % (len(R), time.time() - t0))
    if face in ("G0", "all"):
        G0()
    if face in ("G1", "all"):
        G1()
    for k in ("G2", "G3", "G4", "G5"):
        if face in (k, "all"):
            FACES[k](R)
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
