"""Desk 32LAW (20261207/08) -- the 3:2 law: T-multiset taxonomy on all 1,403 C1
windows at |P|<=10, closed forms of p,q from the mass table, and the symbolic
closure attack on R-corr under C1.

FACES (own code w25_*, GP841):
  Q0  dump inventory (1,403 records, n-distribution, swap tally)
  Q1  TAXONOMY of the T-multisets of all 1,403:
        form '1:1'        : T-multiset sign-symmetric (m(+v) == m(-v) for every v)
        form '+8x3k'      : exactly {+8 x 3k, -12 x 2k}
        form '+12x2k'     : exactly {+12 x 2k, -8 x 3k}
        form 'OTHER'      : anything else -- printed fully
      + cross-tab with the dump's swap field, + sum(T)==0 count
  Q2  CLOSED FORMS p = 1/2 + Delta3/2e, q = 1/2 + Delta2/2A_c verified against
      DIRECT subset-DP pair counts on P and on P\\c for all 1,403 (0 mismatches);
      per-triple masses u_<(t)=(F+d3)/2, v_<(t)=((b+1)(g+1)+min(b,g)+1+d2)/2
      integrality + sum identity (= N_P(a<b), N_{P-c}(a<b)).
  Q3  CLOSURE ALGEBRA: is the functional T(alpha,beta,gamma) in the linear span of
      the C1 equation-functionals (e=2E+12c, kappa_a=kappa_b=kappa_c, sigma_x=2/3)
      over the free multiset box 0..K? exact rational rank test + explicit
      witnesses with C1 satisfied and sum(T) != 0.
  Q4  CENSUS rerun |P|<=8 with w18 machinery (win_iter): 23,880 windows;
      Lemma Z3 sums, Delta3/Delta2 vs DP, R1 identity, two-route equality
      (E3-sum route vs p,q mass route), C1 census, sum(T)==0 on C1 windows,
      taxonomy of the C1 windows at depth.
  Q5  same two-route + taxonomy face on the |P|<=9 C1 dump (398 records)
  Q6  the six swap-false windows: full face table (e, A_c, Delta3, Delta2, p, q,
      e(p-1/2)+A_c(q-1/2)) + the 3:2 mass ratios.

d3 = desk I Lemma Z3 (TOWER-RGAMMA lines 37-38) re-coded HERE (own):
   P(u,v,g) = sum_{0<=i<j, i<=u, j<=v} [(g+1) + [i<=g] + [j<=g]]
   d3(a,b,g) = P(a,b,g) - P(b,a,g)
d2 = desk F/desk K Lemma E3 term (min(a,b)+1)(b-a);  T = d3 + d2.
Fraction throughout; no floats in any claim.
Usage: python w25_32law.py [Q1|Q2|Q3|Q4|Q5|Q6|all]
"""
import sys, os, json, time
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18                              # read-only reuse of primitives

DUMP10 = os.path.join(HERE, "w20-c1-dump-10.jsonl")
DUMP9 = os.path.join(HERE, "w20-c1-dump-9.jsonl")

# ------------------------------------------------ own firstpos functionals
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

_F = {}
def F(alpha, beta, gamma):
    """shuffle count of {a,b,c} into gaps 0..alpha/beta/gamma (own code)."""
    key = (alpha, beta, gamma)
    v = _F.get(key)
    if v is None:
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
        v = tot
        _F[key] = v
    return v

def Aa_of(t):   # (b+1)(g+1)+min(b,g)+1
    a, b, g = t
    return (b + 1) * (g + 1) + min(b, g) + 1
def Ab_of(t):
    a, b, g = t
    return (a + 1) * (g + 1) + min(a, g) + 1
def Ac_of(t):
    a, b, g = t
    return (a + 1) * (b + 1) + min(a, b) + 1

# ------------------------------------------------ taxonomy
def classify(nz):
    """nz = Counter of NONZERO T-values of one window."""
    if not nz:
        return ("1:1", "trivial", 0)
    if Counter({-k: c for k, c in nz.items()}) == Counter(nz):
        mag = sorted({abs(v) for v in nz})
        return ("1:1", "mags=%s" % (mag,), 0)
    pos = sorted(v for v in nz if v > 0)
    neg = sorted(-v for v in nz if v < 0)
    if len(pos) == 1 and len(neg) == 1:
        pv, nv = pos[0], neg[0]
        mp, mn = nz[pv], nz[-nv]
        if (pv, nv) == (8, 12) and mp % 3 == 0 and 3 * mn == 2 * mp:
            return ("+8x3k", "k=%d (+8 x %d, -12 x %d)" % (mp // 3, mp, mn), mp // 3)
        if (pv, nv) == (12, 8) and mp % 2 == 0 and 2 * mn == 3 * mp:
            return ("+12x2k", "k=%d (+12 x %d, -8 x %d)" % (mp // 2, mp, mn), mp // 2)
    return ("OTHER", sorted(nz.items()), None)

def tmultiset(fp):
    c = Counter(T(*t) for t in fp)
    return Counter({k: v for k, v in c.items() if v})

# ------------------------------------------------ dp caches
DP = {}
def dp(rows):
    key = tuple(rows)
    v = DP.get(key)
    if v is None:
        e, idl, up = w18.dp_all(rows)
        eP, NP = w18.pair_counts(rows, e, idl, up)
        v = (e, idl, up, eP, NP)
        DP[key] = v
    return v

PEEL = {}
def peel(rows, c):
    key = (tuple(rows), c)
    v = PEEL.get(key)
    if v is None:
        rc, kept = w18.strip(rows, {c})
        i2 = {x: k for k, x in enumerate(kept)}
        Ec, Nc = w18.pair_counts(rc)
        v = (Ec, Nc, i2)
        PEEL[key] = v
    return v

# ------------------------------------------------ faces
def load(path):
    return [json.loads(l) for l in open(path)]

def face_Q0():
    print("Q0  dump inventory")
    recs = load(DUMP10)
    print("   records %d   n-distribution %s   swap True %d / False %d"
          % (len(recs), dict(Counter(r["n"] for r in recs)),
             sum(1 for r in recs if r["swap"]), sum(1 for r in recs if not r["swap"])))
    print("   posets: distinct rows %d ; distinct (rows,C) %d ; bal True %d ; twin %d ; auto %d"
          % (len({tuple(r["rows"]) for r in recs}), len({(tuple(r["rows"]), r["C"]) for r in recs}),
             sum(1 for r in recs if r["bal"]), sum(1 for r in recs if r["twin"]),
             sum(1 for r in recs if r["auto"])))
    print("   U-class tally: %s" % dict(Counter(w24cls(r["Us"]) for r in recs)))

def face_Q16():
    print("Q16  magnitude-class cross-tab on the 1,403 (T-carriers vs twin/swap)")
    recs = load(DUMP10)
    xt = Counter()
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        mags = tuple(sorted({abs(v) for v in tmultiset(fp)}))
        xt[(mags, r["swap"], r["twin"], w24cls(r["Us"]))] += 1
    for k in sorted(xt):
        print("   mags=%-14s swap=%-5s twin=%-5s us=%-4s : %d"
              % (str(k[0]), k[1], k[2], k[3], xt[k]))

def face_Q17():
    print("Q17  Theorem R1 on the 1,403: mu*lam_Q(a,b) - mu/2 = e(p-1/2)+A_c(q-1/2)+(ka-kb)/2")
    recs = load(DUMP10)
    bad = 0; z = 0
    for r in recs:
        rows = tuple(r["rows"]); a, b, c3 = r["tri"]
        e, idl, up, eP, NP = dp(rows)
        full = (1 << len(rows)) - 1
        Ac = e[full ^ (1 << c3)]
        Ec, Nc, i2 = peel(rows, c3)
        Q = w18.insert_below(rows, r["C"])
        EQ, NQ = w18.pair_counts(Q)
        if EQ != r["mu"]: bad += 1
        p = Fraction(NP[a][b], eP); q = Fraction(Nc[i2[a]][i2[b]], Ec)
        A, E = r["A"], r["E"]
        k1 = A[0] - 2 * E[2]; k2 = A[1] - 2 * E[1]
        lhs = r["mu"] * Fraction(NQ[a][b], EQ) - Fraction(r["mu"], 2)
        rhs = eP * (p - Fraction(1, 2)) + Ac * (q - Fraction(1, 2)) + Fraction(k1 - k2, 2)
        if lhs != rhs: bad += 1
        if NQ[a][b] * 2 == EQ: z += 1
    print("   records %d: R1/nu mismatches %d ; lam_Q(a,b)==1/2 on %d/%d (expect 1403)"
          % (len(recs), bad, z, len(recs)))

def face_Q1():
    print("Q1  T-multiset taxonomy over the 1,403 C1 windows at |P|<=10")
    recs = load(DUMP10)
    forms = Counter(); form_ex = {}
    zero = 0; ktab = Counter()
    xt = Counter()
    others = []
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        nz = tmultiset(fp)
        tot = sum(T(*t) for t in fp)
        if tot == 0:
            zero += 1
        f, det, k = classify(nz)
        forms[f] += 1
        form_ex.setdefault(f, []).append((r["C"], det, r["swap"], tot))
        ktab[(f, k)] += 1
        xt[(f, r["swap"])] += 1
        if f == "OTHER":
            others.append((r["rows"], r["C"], tuple(r["tri"]), dict(nz), tot))
    print("   records %d   sum(T)==0 : %d" % (len(recs), zero))
    for f in sorted(forms):
        print("   form %-8s : %d" % (f, forms[f]))
    print("   cross-tab (form, dump swap field):")
    for k in sorted(xt):
        print("      form=%-8s swap=%-5s : %d" % (k[0], k[1], xt[k]))
    print("   k-distribution of the 3:2 forms: %s"
          % sorted([kk for kk in ktab if kk[0] in ("+8x3k", "+12x2k")]))
    for f in ("+8x3k", "+12x2k"):
        print("   full roster %s:" % f)
        for (C, det, sw, tot) in form_ex.get(f, []):
            print("      C=%-5d swap=%-5s sum(T)=%d   %s" % (C, sw, tot, det))
    print("   OTHER roster (%d):" % len(others))
    for o in others:
        print("      rows=%s C=%d tri=%s  T-multiset=%s  sum=%d" % o)
    return forms, zero

def face_Q2(dump=DUMP10, label="1,403"):
    print("Q2  closed forms p=1/2+Delta3/2e, q=1/2+Delta2/2A_c  vs direct DP  [%s]" % label)
    recs = load(dump)
    bad = Counter(); k = 0
    for r in recs:
        rows = tuple(r["rows"]); a, b, c3 = r["tri"]
        fp = [tuple(t) for t in r["fp"]]
        e, idl, up, eP, NP = dp(rows)
        full = (1 << len(rows)) - 1
        Ac_dp = e[full ^ (1 << c3)]
        Ec, Nc, i2 = peel(rows, c3)
        d3s = sum(d3(*t) for t in fp)
        d2s = sum(d2(*t) for t in fp)
        p_dir = Fraction(NP[a][b], eP)
        q_dir = Fraction(Nc[i2[a]][i2[b]], Ec)
        p_cf = Fraction(1, 2) + Fraction(d3s, 2 * eP)
        q_cf = Fraction(1, 2) + Fraction(d2s, 2 * Ac_dp)
        k += 1
        if p_dir != p_cf: bad["p"] += 1
        if q_dir != q_cf: bad["q"] += 1
        if Ac_dp != r["A"][2]: bad["A_c==dump"] += 1
        if Ec != Ac_dp: bad["e(P-c)==A_c"] += 1
        if sum(F(*t) for t in fp) != eP: bad["e-sum"] += 1
        if sum(Ac_of(t) for t in fp) != Ac_dp: bad["Ac-sum"] += 1
        if sum(t[2] + 1 for t in fp) != r["E"][0]: bad["Eab-sum"] += 1
        u = [(F(*t) + d3(*t)) for t in fp]
        if any(x % 2 for x in u): bad["u-half-int"] += 1
        if sum(x // 2 for x in u) != NP[a][b]: bad["u-sum==N_P(a<b)"] += 1
        v = [(Ac_of(t) + d2(*t)) for t in fp]
        if any(x % 2 for x in v): bad["v-half-int"] += 1
        if sum(x // 2 for x in v) != Nc[i2[a]][i2[b]]: bad["v-sum==N_P-c(a<b)"] += 1
        # R-corr two-route equality: e(p-1/2)+A_c(q-1/2)  ==  (Delta3+Delta2)/2 == sum(T)/2
        lhs = eP * (p_dir - Fraction(1, 2)) + Ac_dp * (q_dir - Fraction(1, 2))
        if lhs != Fraction(d3s + d2s, 2): bad["two-route"] += 1
        if lhs != Fraction(sum(T(*t) for t in fp), 2): bad["two-route-T"] += 1
    print("   records %d   mismatches: %s  (expect {})" % (k, dict(bad)))
    return bad

def face_Q3(K=10):
    print("Q3  closure algebra: is T in the span of the C1 equation-functionals (box 0..%d)?" % K)
    types = [(a, b, g) for a in range(K + 1) for b in range(K + 1) for g in range(K + 1)]
    idx = {t: i for i, t in enumerate(types)}
    N = len(types)
    def vec(f):
        return [Fraction(f(t)) for t in types]
    def Eab(t): return t[2] + 1
    def Eac(t): return t[1] + 1
    def Ebc(t): return t[0] + 1
    def MU(t): return F(*t) + Aa_of(t) + Ab_of(t) + Ac_of(t) + 2 * (Eab(t) + Eac(t) + Ebc(t)) + 6
    rows = []
    names = []
    def add(nm, f):
        rows.append(vec(f)); names.append(nm)
    add("C1a e-2E-12c", lambda t: F(*t) - 2 * (Eab(t) + Eac(t) + Ebc(t)) - 12)
    add("C1b ka-kb", lambda t: (Aa_of(t) - 2 * Ebc(t)) - (Ab_of(t) - 2 * Eac(t)))
    add("C1c kb-kc", lambda t: (Ab_of(t) - 2 * Eac(t)) - (Ac_of(t) - 2 * Eab(t)))
    add("C1d sig_a-2/3", lambda t: 3 * (F(*t) + Ab_of(t) + Ac_of(t) + 2 * Ebc(t)) - 2 * MU(t))
    add("C1e sig_b-2/3", lambda t: 3 * (F(*t) + Aa_of(t) + Ac_of(t) + 2 * Eac(t)) - 2 * MU(t))
    add("C1f sig_c-2/3", lambda t: 3 * (F(*t) + Aa_of(t) + Ab_of(t) + 2 * Eab(t)) - 2 * MU(t))
    add("C1g |LE(C)|>0", lambda t: 1)
    def rank(ms):
        # exact Gaussian elimination over Q
        M = [list(r) for r in ms]
        r_ = 0
        for col in range(N):
            piv = None
            for i in range(r_, len(M)):
                if M[i][col] != 0:
                    piv = i; break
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
    r_sys = rank(rows)
    r_with = rank(rows + [vec(lambda t: T(*t))])
    print("   box size %d types;  rank(C1 functionals) = %d ;  rank(C1 + T) = %d" % (N, r_sys, r_with))
    inspan = (r_sys == r_with)
    print("   T in span of C1 functionals  =>  %s" % inspan)
    # explicit witnesses: C1 holds, sum(T) != 0
    def audit(ms):
        e = sum(F(*t) for t in ms); c = len(ms)
        E = [sum(Eab(t) for t in ms), sum(Eac(t) for t in ms), sum(Ebc(t) for t in ms)]
        A = [sum(Aa_of(t) for t in ms), sum(Ab_of(t) for t in ms), sum(Ac_of(t) for t in ms)]
        kap = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
        mu = sum(MU(t) for t in ms)
        sg = [Fraction(e + A[1] + A[2] + 2 * E[2], mu), Fraction(e + A[0] + A[2] + 2 * E[1], mu),
              Fraction(e + A[0] + A[1] + 2 * E[0], mu)]
        sT = sum(T(*t) for t in ms)
        return e, A, E, c, kap, mu, sg, sT
    WIT = [((0, 2, 0), (2, 1, 2)), ((1, 2, 2), (2, 0, 0)),
          ((0, 2, 0), (1, 1, 1), (2, 1, 2)), ((0, 3, 0), (1, 4, 1), (3, 0, 3))]
    for ms in WIT:
        e, A, E, c, kap, mu, sg, sT = audit(ms)
        print("   witness ms=%s\n      e=%d A=%s E=%s c=%d kappa=%s mu=%d sigma=%s  C1: %s  sum(T)=%d  (R-corr LHS = %s)"
              % (ms, e, A, E, c, kap, mu, [str(s) for s in sg],
                 (e == 2 * sum(E) + 12 * c) and kap[0] == kap[1] == kap[2] and all(s == w18.TWO3 for s in sg),
                 sT, Fraction(sT, 2)))
    return inspan

def face_Q4(NMAX=8):
    print("Q4  census rerun |P|<=%d (w18 machinery): Z3 sums, R1, two routes, taxonomy" % NMAX)
    t0 = time.time()
    tot = 0; bad = Counter(); c1 = 0; c1_bal = 0; c1_T0 = 0
    forms = Counter(); allT0 = 0
    sigma_c1_agree = 0
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in w18.win_iter(n):
            a, b, c3 = x
            tot += 1
            Crows, kept = w18.strip(rows, D)
            iC = {v: k2 for k2, v in enumerate(kept)}
            Us = [w18.remap(up[a] & C, iC), w18.remap(up[b] & C, iC), w18.remap(up[c3] & C, iC)]
            fp = w18.firstpos(Crows, Us)
            if len(fp) != cc: bad["cc"] += 1
            if [sum(t[2] + 1 for t in fp), sum(t[1] + 1 for t in fp), sum(t[0] + 1 for t in fp)] != E:
                bad["E-sums"] += 1
            if [sum(Aa_of(t) for t in fp), sum(Ab_of(t) for t in fp), sum(Ac_of(t) for t in fp)] != A:
                bad["A-sums"] += 1
            if sum(F(*t) for t in fp) != eP: bad["e-sum"] += 1
            d3s = sum(d3(*t) for t in fp); d2s = sum(d2(*t) for t in fp)
            NP = dp(rows)[4]
            if d3s != NP[a][b] - NP[b][a]: bad["Delta3"] += 1
            Ec, Nc, i2 = peel(rows, c3)
            if d2s != Nc[i2[a]][i2[b]] - Nc[i2[b]][i2[a]]: bad["Delta2"] += 1
            Q = w18.insert_below(rows, C)
            EQ, NQ = w18.pair_counts(Q)
            p = Fraction(NP[a][b], eP); q = Fraction(Nc[i2[a]][i2[b]], Ec)
            k1 = A[0] - 2 * E[2]; k2 = A[1] - 2 * E[1]
            lhs = mu * Fraction(NQ[a][b], EQ) - Fraction(mu, 2)
            rhs = eP * (p - Fraction(1, 2)) + A[2] * (q - Fraction(1, 2)) + Fraction(k1 - k2, 2)
            if lhs != rhs: bad["R1"] += 1
            sT = d3s + d2s
            if sT != 2 * (eP * (p - Fraction(1, 2)) + A[2] * (q - Fraction(1, 2))):
                bad["two-route"] += 1
            if sT == 0: allT0 += 1
            sg = w18.sigmas(eP, A, E, mu)
            isc1 = (eP == 2 * sum(E) + 12 * cc) and k1 == A[2] - 2 * E[0] == k2
            if (all(s == w18.TWO3 for s in sg)) != isc1:
                bad["C1-defs-agree"] += 1
            if isc1:
                c1 += 1
                if lhs == 0: c1_bal += 1
                if sT == 0: c1_T0 += 1
                forms[classify(tmultiset(fp))[0]] += 1
    print("   windows %d   C1 windows %d   (%.1f s)" % (tot, c1, time.time() - t0))
    print("   mismatches: %s   (expect {})" % dict(bad))
    print("   C1 balanced (lam_Q(a,b)==1/2) : %d / %d" % (c1_bal, c1))
    print("   C1 with sum(T)==0             : %d / %d" % (c1_T0, c1))
    print("   C1 taxonomy                   : %s" % dict(forms))
    print("   ALL windows with sum(T)==0    : %d / %d (non-C1 balanced-by-accident: %d)"
          % (allT0, tot, allT0 - c1_T0))

def face_Q5():
    print("Q5  |P|<=9 C1 dump (w20-c1-dump-9.jsonl): taxonomy + two-route")
    if not os.path.exists(DUMP9):
        print("   dump-9 absent"); return
    recs = load(DUMP9)
    forms = Counter(); bad = Counter(); zero = 0
    for r in recs:
        rows = tuple(r["rows"]); a, b, c3 = r["tri"]
        fp = [tuple(t) for t in r["fp"]]
        sT = sum(T(*t) for t in fp)
        if sT == 0: zero += 1
        forms[classify(tmultiset(fp))[0]] += 1
        e, idl, up, eP, NP = dp(rows)
        full = (1 << len(rows)) - 1
        Ac_dp = e[full ^ (1 << c3)]
        Ec, Nc, i2 = peel(rows, c3)
        p = Fraction(NP[a][b], eP); q = Fraction(Nc[i2[a]][i2[b]], Ec)
        if eP * (p - Fraction(1, 2)) + Ac_dp * (q - Fraction(1, 2)) != Fraction(sT, 2):
            bad["two-route"] += 1
    print("   records %d  sum(T)==0: %d  forms: %s  mismatches: %s"
          % (len(recs), zero, dict(forms), dict(bad)))

def face_Q6():
    print("Q6  the six swap-false windows: full face + 3:2 mass ratios")
    recs = load(DUMP10)
    six = [r for r in recs if not r["swap"]]
    print("   swap==false: %d" % len(six))
    for r in six:
        rows = tuple(r["rows"]); a, b, c3 = r["tri"]
        fp = [tuple(t) for t in r["fp"]]
        e, idl, up, eP, NP = dp(rows)
        full = (1 << len(rows)) - 1
        Ac_dp = e[full ^ (1 << c3)]
        Ec, Nc, i2 = peel(rows, c3)
        d3s = sum(d3(*t) for t in fp); d2s = sum(d2(*t) for t in fp)
        p = Fraction(NP[a][b], eP); q = Fraction(Nc[i2[a]][i2[b]], Ec)
        nz = tmultiset(fp)
        print("   C=%-5d tri=%-9s e=%-5d A_c=%-5d |LE(C)|=%-4d D3=%-5d D2=%-5d p=%-8s q=%-8s  "
              "e(p-1/2)+A_c(q-1/2)=%s  T=%s  class=%s  us=%s"
              % (r["C"], str(tuple(r["tri"])), eP, Ac_dp, len(fp), d3s, d2s, p, q,
                 eP * (p - Fraction(1, 2)) + Ac_dp * (q - Fraction(1, 2)),
                 sorted(nz.items()), w24cls(r["Us"]), tuple(r["Us"])))

def w24cls(Us):
    x, y, z = Us
    if x == y == z: return "xxx"
    if x == z: return "xyx"
    if x == y: return "xxy"
    if y == z: return "yzz"
    return "xyz"

def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    if which in ("all", "Q0"): face_Q0()
    if which in ("all", "Q1"): face_Q1()
    if which in ("all", "Q16"): face_Q16()
    if which in ("all", "Q17"): face_Q17()
    if which in ("all", "Q2"): face_Q2()
    if which in ("all", "Q3"): face_Q3(10)
    if which in ("all", "Q4"): face_Q4(8)
    if which in ("all", "Q5"): face_Q5()
    if which in ("all", "Q6"): face_Q6()
    print("door: date -u +%%s = %d  (%.1f s total)" % (int(time.time()), time.time() - t0))

if __name__ == "__main__":
    main()
