"""w28_law.py -- ADVERSARIAL AUDIT of desk N's TOWER-32LAW chain (L1-L9).

Independence rules obeyed:
  * every number is computed by code written here; no w25_* import, no w25_* read.
  * from w18_rgamma only read_bin (file format) and pair_counts (a DP engine used
    as an INDEPENDENT cross-check) are imported; insert_below likewise for Q.
  * d3 is NOT taken from the memo's closed form: it is derived here by direct
    enumeration of gap placements and within-gap orderings (see d3_direct), and
    the memo's P-formula is only compared against it.
  * Fraction everywhere.

Stages: q1 (T=dk+G identity + sum dk = kappa_a-kappa_b), q2 (sum G, sum T two
engines), q3 (rank 3 vs 4), q4 (witnesses), q5 (realization scans 8/9/10),
q6 (sum G != 0 hunt on every C1 window at |P| <= 10).
"""
import sys, os, json, time
from fractions import Fraction
from math import factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w18_rgamma import read_bin, pair_counts, insert_below   # format + DP engine only

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = r"C:\Users\user\shop4\data\fence-1206\lvl%d.bin"
D10 = os.path.join(HERE, "w20-c1-dump-10.jsonl")
D9 = os.path.join(HERE, "w20-c1-dump-9.jsonl")
OUT = os.path.join(HERE, "w28-AUDIT-OUTPUT.txt")
_LOG = []


def log(s=""):
    print(s)
    _LOG.append(str(s))


# ---------------------------------------------------------------- own DP (engine A)
def my_ups(rows):
    n = len(rows)
    up = [0] * n
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            up[b.bit_length() - 1] |= 1 << i
            r ^= b
    return up


def my_dp(rows):
    """e[S] by the recurrence e[S] = sum over minimal i in S of e[S\\i]."""
    n = len(rows)
    full = (1 << n) - 1
    e = [0] * (1 << n)
    e[0] = 1
    for S in range(1, 1 << n):
        t = 0
        m = S
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & S == 0:
                t += e[S ^ b]
        e[S] = t
    return e, full


def my_ideal_upsets(rows, up):
    """all up-sets of P (bitmask), by direct check against the up-masks."""
    n = len(rows)
    full = (1 << n) - 1
    out = []
    for S in range(1 << n):
        ok = True
        m = S
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if up[i] & ~S & full:
                ok = False
                break
        if ok:
            out.append(S)
    return out


def is_antichain(rows, S):
    el = [i for i in range(len(rows)) if S >> i & 1]
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                return False
    return True


def my_pair_dp(e, rows, idl, up, n):
    """N[x][y] = #LE with x before y, by summing over the ideal J with y maximal."""
    full = (1 << n) - 1
    N = [[0] * n for _ in range(n)]
    for J in idl:
        g = e[full ^ J]
        if not g:
            continue
        m = J
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if up[i] & J:
                continue                     # i not maximal in J
            w = e[J ^ b] * g
            t = J ^ b
            while t:
                bb = t & -t
                x = bb.bit_length() - 1
                t ^= bb
                N[x][i] += w
    return N


def my_ideals(rows):
    n = len(rows)
    full = (1 << n) - 1
    out = []
    for S in range(1 << n):
        ok = True
        m = S
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & ~S & full:
                ok = False
                break
        if ok:
            out.append(S)
    return out


# ------------------------------------------------------- triple functionals (own)
def _mult(i, j, k):
    c = {}
    for v in (i, j, k):
        c[v] = c.get(v, 0) + 1
    r = 1
    for v in c.values():
        r *= factorial(v)
    return r


def F3(a, b, g):
    """shuffle count: placements i<=a, j<=b, k<=g of a,b,c into the gaps,
       weighted by the within-gap orderings (product of multinomials)."""
    return sum(_mult(i, j, k)
               for i in range(a + 1) for j in range(b + 1) for k in range(g + 1))


def d3_direct(a, b, g):
    """N(a<b) - N(b<a) over ONE extension L, by direct enumeration of the gap
       placements and of the within-gap orderings.  No closed form used."""
    tot = 0
    for i in range(a + 1):
        for j in range(b + 1):
            if i == j:
                # same gap: the 2 (or 3) elements of that gap are ordered
                # uniformly, so a<b and b<a cancel exactly.
                continue
            for k in range(g + 1):
                m = _mult(i, j, k)
                tot += m if i < j else -m
    return tot


def P_formula(u, v, g):
    """the memo's P(u,v,g) = sum_{0<=i<j, i<=u, j<=v} [(g+1)+[i<=g]+[j<=g]]."""
    t = 0
    for i in range(u + 1):
        for j in range(i + 1, v + 1):
            t += (g + 1) + (1 if i <= g else 0) + (1 if j <= g else 0)
    return t


def d3_formula(a, b, g):
    return P_formula(a, b, g) - P_formula(b, a, g)


def T_of(a, b, g):
    return d3_direct(a, b, g) + (min(a, b) + 1) * (b - a)


def dk_of(a, b, g):
    return (g + 3) * (b - a) + min(b, g) - min(a, g)


def G_of(a, b, g):
    return d3_direct(a, b, g) + (min(a, b) - g - 2) * (b - a) + min(a, g) - min(b, g)


# ------------------------------------------------------------ Z3 sums from fp list
def z3_sums(fp):
    """(c, Eab,Eac,Ebc, Aa,Ab,Ac, e, mu) from the multiset of firstpos triples."""
    c = len(fp)
    Eab = sum(g + 1 for (a, b, g) in fp)
    Eac = sum(b + 1 for (a, b, g) in fp)
    Ebc = sum(a + 1 for (a, b, g) in fp)
    Aa = sum((b + 1) * (g + 1) + min(b, g) + 1 for (a, b, g) in fp)
    Ab = sum((a + 1) * (g + 1) + min(a, g) + 1 for (a, b, g) in fp)
    Ac = sum((a + 1) * (b + 1) + min(a, b) + 1 for (a, b, g) in fp)
    e = sum(F3(a, b, g) for (a, b, g) in fp)
    mu = e + Aa + Ab + Ac + 2 * (Eab + Eac + Ebc) + 6 * c
    return dict(c=c, Eab=Eab, Eac=Eac, Ebc=Ebc, Aa=Aa, Ab=Ab, Ac=Ac, e=e, mu=mu)


def sigmas_of(s):
    e, A, E, mu = s["e"], (s["Aa"], s["Ab"], s["Ac"]), (s["Eab"], s["Eac"], s["Ebc"]), s["mu"]
    return [Fraction(e + A[1] + A[2] + 2 * E[2], mu),
            Fraction(e + A[0] + A[2] + 2 * E[1], mu),
            Fraction(e + A[0] + A[1] + 2 * E[0], mu)]


def kappas_of(s):
    A = (s["Aa"], s["Ab"], s["Ac"])
    E = (s["Eab"], s["Eac"], s["Ebc"])
    return (A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0])


def sumT(fp):
    return sum(T_of(*t) for t in fp)


def sumG(fp):
    return sum(G_of(*t) for t in fp)


def sumdk(fp):
    return sum(dk_of(*t) for t in fp)


def is_c1(s):
    return (s["e"] == 2 * (s["Eab"] + s["Eac"] + s["Ebc"]) + 12 * s["c"]
            and len(set(kappas_of(s))) == 1)


# ------------------------------------------------------------- window enumeration
def le_list(Crows):
    n = len(Crows)
    full = (1 << n) - 1
    out = []
    L = []

    def rec(used):
        if used == full:
            out.append(tuple(L))
            return
        for i in range(n):
            b = 1 << i
            if used & b:
                continue
            if Crows[i] & ~used & full:
                continue
            L.append(i)
            rec(used | b)
            L.pop()

    rec(0)
    return out


def firstpos_mine(Csub_rows, Ulist_sub):
    """first positions, per extension of C, of the (remapped) up-sets U_x."""
    nC = len(Csub_rows)
    out = []
    for L in le_list(Csub_rows):
        pos = {v: i for i, v in enumerate(L)}
        t = []
        for U in Ulist_sub:
            k = nC
            for v in range(nC):
                if U >> v & 1:
                    k = min(k, pos[v])
            t.append(k)
        out.append(tuple(t))
    return out


def windows_fence(nmax=8):
    """yield (n, rows, C, D, tri(a,b,c), e, A, E, cc, fp) for every |D|=3 antichain
       window at |P| <= nmax -- own enumeration."""
    for n in range(1, nmax + 1):
        for rows in read_bin(n):
            if not rows:
                continue
            e, full = my_dp(rows)
            up = my_ups(rows)
            for C in my_ideal_upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3 or not is_antichain(rows, D):
                    continue
                xs = [i for i in range(n) if D >> i & 1]
                a, b, c = xs
                A = (e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)])
                E = (e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c)],
                     e[full ^ (1 << b) ^ (1 << c)])
                cc = e[C]
                keep = [i for i in range(n) if C >> i & 1]
                idx = {v: k for k, v in enumerate(keep)}
                sub = []
                for i in keep:
                    m = 0
                    r = rows[i]
                    while r:
                        bb = r & -r
                        j = bb.bit_length() - 1
                        r ^= bb
                        if j in idx:
                            m |= 1 << idx[j]
                    sub.append(m)
                subs = []
                for x in xs:
                    m = 0
                    r = up[x] & C
                    while r:
                        bb = r & -r
                        j = bb.bit_length() - 1
                        r ^= bb
                        m |= 1 << idx[j]
                    subs.append(m)
                fps = firstpos_mine(sub, subs)
                yield n, rows, C, D, (a, b, c), e[full], A, E, cc, fps


def dump_recs(path):
    return [json.loads(l) for l in open(path)]


def c1_dump_check(path, label):
    """q1 part: on every fp triple of every record, sum dk vs kappa_a-kappa_b,
       using BOTH my Z3 sums from fp and the dump's own stored A/E."""
    recs = dump_recs(path)
    bad_id = bad_dk = bad_dk_dump = bad_e = bad_mu = 0
    nG = 0
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        s = z3_sums(fp)
        if (s["e"], s["Aa"], s["Ab"], s["Ac"], s["Eab"], s["Eac"], s["Ebc"], s["c"]) != (
                r["e"], r["A"][0], r["A"][1], r["A"][2], r["E"][0], r["E"][1], r["E"][2], r["cc"]):
            bad_e += 1
        if s["mu"] != r["mu"]:
            bad_mu += 1
        k_mine = kappas_of(s)
        if sumdk(fp) != k_mine[0] - k_mine[1]:
            bad_dk += 1
        A, E = tuple(r["A"]), tuple(r["E"])
        if sumdk(fp) != (A[0] - 2 * E[2]) - (A[1] - 2 * E[1]):
            bad_dk_dump += 1
        if sumG(fp) != 0:
            nG += 1
    log("[%s] recs %d | Z3-vs-dump (e,A,E,c) mismatches %d | mu %d | "
        "sum dk = kappa_a-kappa_b (my Z3) %d bad | (dump A,E) %d bad | sumG!=0 on %d"
        % (label, len(recs), bad_e, bad_mu, bad_dk, bad_dk_dump, nG))
    return dict(n=len(recs), bad_dk=bad_dk, bad_dk_dump=bad_dk_dump, nG=nG,
                bad_e=bad_e, bad_mu=bad_mu)


def stage_q1():
    log("== Q1  d3 / T / dk / G definition audit (own derivation) ==")
    bad_form = bad_id = bad_antisym = bad_zero = 0
    for a in range(13):
        for b in range(13):
            for g in range(13):
                if d3_direct(a, b, g) != d3_formula(a, b, g):
                    bad_form += 1
                if T_of(a, b, g) != dk_of(a, b, g) + G_of(a, b, g):
                    bad_id += 1
                if G_of(a, b, g) != -G_of(b, a, g):
                    bad_antisym += 1
                if min(a, b) == 0 and G_of(a, b, g) != 0:
                    bad_zero += 1
    n = 13 ** 3
    log("box 0..12: %d triples | d3(direct) vs memo P-formula mismatches %d" % (n, bad_form))
    log("           T = dk + G failures %d | G antisymmetry failures %d | "
        "G!=0 at min(a,b)=0 %d" % (bad_id, bad_antisym, bad_zero))
    log("           values: G(1,2,1)=%d G(2,1,2)=%d G(1,2,2)=%d G(2,1,1)=%d G(1,3,1)=%d G(2,3,2)=%d"
        % (G_of(1, 2, 1), G_of(2, 1, 2), G_of(1, 2, 2), G_of(2, 1, 1), G_of(1, 3, 1), G_of(2, 3, 2)))
    log("           NOTE the identity T=dk+G is an algebraic tautology of the two formulas "
        "(coefficients of (beta-alpha) sum to min(a,b)+1); the audit weight rests on the SUM "
        "identities below, not on the pointwise rearrangement.")
    c1_dump_check(D10, "n=10 dump")
    c1_dump_check(D9, "|P|<=9 dump")


def windows_fence_grouped(nmax=8):
    """yield (n, rows, e, full, [(C, tri, A, E, cc, fps), ...]) -- own enumeration,
       e computed once per poset."""
    for n in range(1, nmax + 1):
        for rows in read_bin(n):
            if not rows:
                continue
            e, full = my_dp(rows)
            up = my_ups(rows)
            wins = []
            for C in my_ideal_upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3 or not is_antichain(rows, D):
                    continue
                xs = [i for i in range(n) if D >> i & 1]
                a, b, c = xs
                A = (e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)])
                E = (e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c)],
                     e[full ^ (1 << b) ^ (1 << c)])
                keep = [i for i in range(n) if C >> i & 1]
                idx = {v: k for k, v in enumerate(keep)}
                sub = []
                for i in keep:
                    m = 0
                    r = rows[i]
                    while r:
                        bb = r & -r
                        j = bb.bit_length() - 1
                        r ^= bb
                        if j in idx:
                            m |= 1 << idx[j]
                    sub.append(m)
                subs = []
                for x in xs:
                    m = 0
                    r = up[x] & C
                    while r:
                        bb = r & -r
                        j = bb.bit_length() - 1
                        r ^= bb
                        m |= 1 << idx[j]
                    subs.append(m)
                wins.append((C, (a, b, c), A, E, e[C], firstpos_mine(sub, subs)))
            if wins:
                yield n, rows, e, full, wins


def stage_fence(nmax=8):
    t0 = time.time()
    log("== Q2/Q6  fence sweep |P| <= %d (all |D|=3 antichain windows) ==" % nmax)
    cnt = dict(win=0, bad_z3=0, bad_mu=0, bad_dk=0, bad_Tpair=0, bad_Tpair18=0,
               c1=0, c1_bad_bal=0, c1_bad_G=0, c1_bad_R1=0, nonc1_sumGzero=0, c1_tax=0,
               bad_p=0, bad_q=0, bad_u=0, bad_v=0, quant=0, quant23=0, quant_xor=0,
               sumT0=0)
    wit_sets = witness_multisets()
    wit_prof = witness_profiles()
    hits_ms = hits_pr = 0
    for (n, rows, e, full, wins) in windows_fence_grouped(nmax):
        idl, up = my_ideals(rows), my_ups(rows)
        N = my_pair_dp(e, rows, idl, up, n)
        e18, N18 = pair_counts(rows)
        subcache = {}
        for (C, tri, A, E, cc, fps) in wins:
            cnt["win"] += 1
            a, b, c = tri
            fp = list(fps)
            s = z3_sums(fp)
            if (s["e"], s["Aa"], s["Ab"], s["Ac"], s["Eab"], s["Eac"], s["Ebc"], s["c"]) != (
                    e[full], A[0], A[1], A[2], E[0], E[1], E[2], cc):
                cnt["bad_z3"] += 1
            k = kappas_of(s)
            if sumdk(fp) != k[0] - k[1]:
                cnt["bad_dk"] += 1
            if c not in subcache:
                sub = strip_mine(rows, 1 << c)
                e2, full2 = my_dp(sub)
                N2 = my_pair_dp(e2, sub, my_ideals(sub), my_ups(sub), len(sub))
                kc = [i for i in range(n) if i != c]
                subcache[c] = (N2, {v: j for j, v in enumerate(kc)})
            N2, idx = subcache[c]
            ia, ib = idx[a], idx[b]
            lhs = (N[a][b] - Fraction(e[full], 2)) + (N2[ia][ib] - Fraction(A[2], 2))
            if 2 * lhs != sumT(fp):
                cnt["bad_Tpair"] += 1
            # L2 closed forms from the triple multiset only
            D3 = sum(d3_direct(*t) for t in fp)
            D2 = sum((min(x, y) + 1) * (y - x) for (x, y, g) in fp)
            if Fraction(e[full] + D3, 2 * e[full]) != Fraction(N[a][b], e[full]):
                cnt["bad_p"] += 1
            if Fraction(A[2] + D2, 2 * A[2]) != Fraction(N2[ia][ib], A[2]):
                cnt["bad_q"] += 1
            us = sum(Fraction(F3(*t) + d3_direct(*t), 2) for t in fp)
            vs = sum(Fraction((t[0] + 1) * (t[1] + 1) + min(t[0], t[1]) + 1
                              + (min(t[0], t[1]) + 1) * (t[1] - t[0]), 2) for t in fp)
            if us != N[a][b]:
                cnt["bad_u"] += 1
            if vs != N2[ia][ib]:
                cnt["bad_v"] += 1
            if sumT(fp) == 0:
                cnt["sumT0"] += 1
            if (N18[a][b] - Fraction(e18, 2)) + (N2[ia][ib] - Fraction(A[2], 2)) != lhs:
                cnt["bad_Tpair18"] += 1
            Q = insert_below(rows, C)
            eQ, fullQ = my_dp(Q)
            if eQ[fullQ] != s["mu"]:
                cnt["bad_mu"] += 1
            sig = sigmas_of(s)
            grid = {Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1)}
            q = all(x in grid for x in sig)
            q23 = all(x == Fraction(2, 3) for x in sig)
            if q:
                cnt["quant"] += 1
            if q23:
                cnt["quant23"] += 1
            if q != is_c1(s):
                cnt["quant_xor"] += 1
            NQ = my_pair_dp(eQ, Q, my_ideals(Q), my_ups(Q), n + 1)
            if (NQ[a][b] - Fraction(s["mu"], 2)) != lhs + Fraction(k[0] - k[1], 2):
                cnt["c1_bad_R1"] += 1
            if is_c1(s):
                cnt["c1"] += 1
                if lhs != 0:
                    cnt["c1_bad_bal"] += 1
                if sumG(fp) != 0:
                    cnt["c1_bad_G"] += 1
            else:
                if sumG(fp) == 0:
                    cnt["nonc1_sumGzero"] += 1
            ms = tuple(sorted(fp))
            if ms in wit_sets:
                hits_ms += 1
                log("   !! WITNESS MULTISET HIT n=%d C=%d tri=%s" % (n, C, tri))
            p = (cc, s["e"], (s["Aa"], s["Ab"], s["Ac"]), (s["Eab"], s["Eac"], s["Ebc"]))
            if p in wit_prof:
                hits_pr += 1
                log("   !! WITNESS PROFILE HIT n=%d C=%d tri=%s prof=%s" % (n, C, tri, p))
    log("windows %d | Z3-vs-DP mismatches %d | mu mismatches %d | sum dk vs kappa %d | "
        "2*LHS vs sumT %d | w18-pair engine %d" %
        (cnt["win"], cnt["bad_z3"], cnt["bad_mu"], cnt["bad_dk"], cnt["bad_Tpair"],
         cnt["bad_Tpair18"]))
    log("C1 windows %d | balance failures %d | R1 failures (ALL windows) %d | sumG!=0 %d"
        % (cnt["c1"], cnt["c1_bad_bal"], cnt["c1_bad_R1"], cnt["c1_bad_G"]))
    log("L2: p closed-form != DP %d | q %d | sum u_< != N_P %d | sum v_< != N_(P-c) %d | "
        "non-C1 windows with sumT=0 %d" % (cnt["bad_p"], cnt["bad_q"], cnt["bad_u"],
                                           cnt["bad_v"], cnt["nonc1_sumGzero"]))
    log("sigma census: quantized %d | all-2/3 %d | C1-vs-quantized disagreement %d | "
        "windows with sumT=0 %d of %d" % (cnt["quant"], cnt["quant23"], cnt["quant_xor"],
                                          cnt["sumT0"], cnt["win"]))
    log("|P|<=%d realization scan: multiset hits %d of %d witnesses | profile hits %d"
        % (nmax, hits_ms, len(wit_sets), hits_pr))
    log("elapsed %.1fs" % (time.time() - t0))
    return cnt


def strip_mine(rows, C):
    n = len(rows)
    keep = [i for i in range(n) if not (C >> i & 1)]
    idx = {v: j for j, v in enumerate(keep)}
    out = []
    for i in keep:
        m = 0
        r = rows[i]
        while r:
            bb = r & -r
            j = bb.bit_length() - 1
            r ^= bb
            if j in idx:
                m |= 1 << idx[j]
        out.append(m)
    return tuple(out)


def witness_multisets():
    W = [((0, 2, 0), (2, 1, 2)),
         ((1, 2, 2), (2, 0, 0)),
         ((0, 2, 0), (1, 1, 1), (2, 1, 2)),
         ((0, 3, 0), (1, 4, 1), (3, 0, 3))]
    return set(tuple(sorted(w)) for w in W)


def witness_profiles():
    out = set()
    for w in [((0, 2, 0), (2, 1, 2)), ((1, 2, 2), (2, 0, 0)),
              ((0, 2, 0), (1, 1, 1), (2, 1, 2)), ((0, 3, 0), (1, 4, 1), (3, 0, 3))]:
        s = z3_sums(list(w))
        out.add((s["c"], s["e"], (s["Aa"], s["Ab"], s["Ac"]), (s["Eab"], s["Eac"], s["Ebc"])))
    return out


def triple_features(t):
    """linear features of ONE triple: (e, Aa,Ab,Ac, Eab,Eac,Ebc, c)."""
    a, b, g = t
    return (F3(a, b, g),
            (b + 1) * (g + 1) + min(b, g) + 1,
            (a + 1) * (g + 1) + min(a, g) + 1,
            (a + 1) * (b + 1) + min(a, b) + 1,
            g + 1, b + 1, a + 1, 1)


def rows_C1(t):
    """the six C1 functionals evaluated at one triple (integers, Fraction-free)."""
    a, b, g = t
    e, Aa, Ab, Ac, Eab, Eac, Ebc, c = triple_features(t)
    mu = e + Aa + Ab + Ac + 2 * (Eab + Eac + Ebc) + 6 * c
    C1a = e - 2 * (Eab + Eac + Ebc) - 12 * c
    C1b = dk_of(a, b, g)
    C1c = dk_of(b, g, a)          # cyclic shift: kappa_b - kappa_c
    C1d = 3 * (e + Ab + Ac + 2 * Ebc) - 2 * mu      # sigma(a) = 2/3
    C1e = 3 * (e + Aa + Ac + 2 * Eac) - 2 * mu      # sigma(b) = 2/3
    C1f = 3 * (e + Aa + Ab + 2 * Eab) - 2 * mu      # sigma(c) = 2/3
    return [C1a, C1b, C1c, C1d, C1e, C1f]


def rank_frac(rows):
    """exact Gaussian elimination over Q on a list of integer rows."""
    M = [[Fraction(x) for x in r] for r in rows]
    if not M:
        return 0
    nr, nc = len(M), len(M[0])
    r = 0
    for col in range(nc):
        piv = None
        for i in range(r, nr):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        M[r] = [x / pv for x in M[r]]
        for i in range(nr):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
        if r == nr:
            break
    return r


def stage_q3(boxes=(8, 10, 12, 14)):
    log("== Q3  rank of the C1 functional span vs C1+T (own elimination over Q) ==")
    for K in boxes:
        trips = [(a, b, g) for a in range(K + 1) for b in range(K + 1) for g in range(K + 1)]
        R = [rows_C1(t) for t in trips]
        # transpose: columns = triples, rows = functionals
        C1 = [[R[i][j] for i in range(len(trips))] for j in range(6)]
        Trow = [T_of(*t) for t in trips]
        Grow = [G_of(*t) for t in trips]
        dkrow = [dk_of(*t) for t in trips]
        r3 = rank_frac(C1)
        r4T = rank_frac(C1 + [Trow])
        r4G = rank_frac(C1 + [Grow])
        r3b = rank_frac([C1[0], C1[1], C1[2]])
        log("box 0..%-2d: %5d triples | rank(C1 6 rows) = %d | rank(dk rows 1..3 only)=%d | "
            "rank(C1,T) = %d | rank(C1,G) = %d | rank(C1,dk) = %d"
            % (K, len(trips), r3, r3b, r4T, r4G, rank_frac(C1 + [dkrow])))
    # is G (equivalently T) actually outside the span? solve C1 c = T over the box 0..12
    K = 12
    trips = [(a, b, g) for a in range(K + 1) for b in range(K + 1) for g in range(K + 1)]
    R = [rows_C1(t) for t in trips]
    C1 = [[R[i][j] for i in range(len(trips))] for j in range(6)]
    Trow = [T_of(*t) for t in trips]
    # residual count: for the C1-space, count triples where T is forced by the span?
    log("(T not in span iff rank goes 3 -> 4, printed above; a direct solve of the "
        "6x2197 system for T is rank-deficient by construction)")


def stage_q4():
    log("== Q4  L7 free witnesses: every printed C1 quantity recomputed ==")
    W = [("((0,2,0),(2,1,2))", [(0, 2, 0), (2, 1, 2)]),
         ("mirror ((1,2,2),(2,0,0))", [(1, 2, 2), (2, 0, 0)]),
         ("((0,2,0),(1,1,1),(2,1,2))", [(0, 2, 0), (1, 1, 1), (2, 1, 2)]),
         ("((0,3,0),(1,4,1),(3,0,3))", [(0, 3, 0), (1, 4, 1), (3, 0, 3)])]
    for name, fp in W:
        s = z3_sums([tuple(t) for t in fp])
        k = kappas_of(s)
        sig = sigmas_of(s)
        c1 = is_c1(s)
        log("%-28s e=%d A=%s E=%s c=%d kappa=%s mu=%d sigma=%s C1all=%s sumG=%d sumT=%d "
            "RcorrLHS=%s"
            % (name, s["e"], (s["Aa"], s["Ab"], s["Ac"]), (s["Eab"], s["Eac"], s["Ebc"]),
               s["c"], k, s["mu"], tuple(str(x) for x in sig), c1, sumG(fp), sumT(fp),
               Fraction(sumT(fp), 2)))
        # the three C1 clauses explicitly
        log("      C1a e=2E+12c: %d == %d %s | C1b kappa equal: %s | C1c sigma=2/3: %s"
            % (s["e"], 2 * (s["Eab"] + s["Eac"] + s["Ebc"]) + 12 * s["c"],
               s["e"] == 2 * (s["Eab"] + s["Eac"] + s["Ebc"]) + 12 * s["c"],
               len(set(k)) == 1, all(x == Fraction(2, 3) for x in sig)))


def dump_scan(path, label, wit_ms, wit_pr):
    recs = dump_recs(path)
    hits_ms = hits_pr = 0
    nG = 0
    c1 = 0
    for r in recs:
        fp = tuple(sorted(tuple(t) for t in r["fp"]))
        s = z3_sums(list(fp))
        if fp in wit_ms:
            hits_ms += 1
            log("   !! WITNESS MULTISET HIT %s n=%d C=%d" % (label, r["n"], r["C"]))
        p = (s["c"], s["e"], (s["Aa"], s["Ab"], s["Ac"]), (s["Eab"], s["Eac"], s["Ebc"]))
        if p in wit_pr:
            hits_pr += 1
            log("   !! WITNESS PROFILE HIT %s n=%d C=%d" % (label, r["n"], r["C"]))
        if is_c1(s):
            c1 += 1
            if sumG(list(fp)) != 0:
                nG += 1
    log("[%s] %d recs | C1 %d | sumG!=0 %d | witness multiset hits %d | profile hits %d"
        % (label, len(recs), c1, nG, hits_ms, hits_pr))
    return dict(n=len(recs), c1=c1, nG=nG, ms=hits_ms, pr=hits_pr)


def stage_q5():
    wit_ms = witness_multisets()
    wit_pr = witness_profiles()
    log("== Q5  realization scans, dumps (|P| <= 9 and n = 10) ==")
    out9 = dump_scan(D9, "|P|<=9", wit_ms, wit_pr)
    out10 = dump_scan(D10, "n=10", wit_ms, wit_pr)
    return out9, out10


def rebuild_dump(path, label):
    """Fully independent: rebuild fp from (rows, C) with my own firstpos, re-derive
       e/A/E/c/mu from the DP, then re-run the weight-2 and weight-3 routes."""
    recs = dump_recs(path)
    bad_fp = bad_e = bad_A = bad_mu = bad_bal = bad_G = bad_dk = bad_c1 = bad_R1 = 0
    bad_18 = 0
    for r in recs:
        n = r["n"]
        rows = tuple(r["rows"])
        C = r["C"]
        D = r["D"]
        full = (1 << n) - 1
        e, full2 = my_dp(rows)
        up = my_ups(rows)
        xs = [i for i in range(n) if D >> i & 1]
        a, b, c = xs
        A = (e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)])
        E = (e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c)],
             e[full ^ (1 << b) ^ (1 << c)])
        cc = e[C]
        # rebuild fp by my own enumeration of LE(C) and first positions of U_x
        keep = [i for i in range(n) if C >> i & 1]
        idx = {v: k for k, v in enumerate(keep)}
        sub = []
        for i in keep:
            m = 0
            r2 = rows[i]
            while r2:
                bb = r2 & -r2
                j = bb.bit_length() - 1
                r2 ^= bb
                if j in idx:
                    m |= 1 << idx[j]
            sub.append(m)
        subs = []
        for x in xs:
            m = 0
            r2 = up[x] & C
            while r2:
                bb = r2 & -r2
                j = bb.bit_length() - 1
                r2 ^= bb
                m |= 1 << idx[j]
            subs.append(m)
        mine = sorted(firstpos_mine(sub, subs))
        theirs = sorted(tuple(t) for t in r["fp"])
        if mine != theirs:
            bad_fp += 1
            if bad_fp < 3:
                log("   FP MISMATCH %s n=%d C=%d: mine %s theirs %s"
                    % (label, n, C, mine[:6], theirs[:6]))
        if e[full] != r["e"]:
            bad_e += 1
        if A != tuple(r["A"]):
            bad_A += 1
        if cc != r["cc"]:
            bad_e += 1
        Q = insert_below(rows, C)
        eQ, fullQ = my_dp(Q)
        if eQ[fullQ] != r["mu"]:
            bad_mu += 1
        s = z3_sums([tuple(t) for t in mine]) if mine else z3_sums([])
        if s["mu"] != r["mu"] or s["e"] != e[full]:
            bad_mu += 1
        k = kappas_of(s)
        if sumdk(mine) != k[0] - k[1]:
            bad_dk += 1
        # weight-2 route, my engine and w18 engine
        idl, upn = my_ideals(rows), my_ups(rows)
        N = my_pair_dp(e, rows, idl, upn, n)
        e18, N18 = pair_counts(rows)
        subp = strip_mine(rows, 1 << c)
        e2, f2 = my_dp(subp)
        kc = [i for i in range(n) if i != c]
        idx2 = {v: j for j, v in enumerate(kc)}
        N2 = my_pair_dp(e2, subp, my_ideals(subp), my_ups(subp), len(subp))
        ia, ib = idx2[a], idx2[b]
        lhs = (N[a][b] - Fraction(e[full], 2)) + (N2[ia][ib] - Fraction(A[2], 2))
        lhs18 = (N18[a][b] - Fraction(e18, 2)) + (N2[ia][ib] - Fraction(A[2], 2))
        if lhs != lhs18:
            bad_18 += 1
        if lhs != 0 or 2 * lhs != sumT(mine):
            bad_bal += 1
        if sumG(mine) != 0:
            bad_G += 1
        if not is_c1(s):
            bad_c1 += 1
        # weight-3 route (R1 on Q)
        NQ = my_pair_dp(eQ, Q, my_ideals(Q), my_ups(Q), n + 1)
        if (NQ[a][b] - Fraction(s["mu"], 2)) != lhs + Fraction(k[0] - k[1], 2):
            bad_R1 += 1
    log("[rebuild %s] %d recs | fp mismatches %d | e %d | A %d | mu %d | "
        "sum dk %d | LHS!=0 or 2LHS!=sumT %d | two engines %d | sumG!=0 %d | "
        "not-C1 %d | R1 %d"
        % (label, len(recs), bad_fp, bad_e, bad_A, bad_mu, bad_dk, bad_bal, bad_18,
           bad_G, bad_c1, bad_R1))
    return dict(n=len(recs), bad_fp=bad_fp, bad_bal=bad_bal, bad_G=bad_G)


def taxonomy(path):
    """the memo's Q1/Q16 taxonomy claim, recomputed from the dump's fp."""
    recs = dump_recs(path)
    from collections import Counter
    forms = Counter()
    rows = []
    xtab = Counter()
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        ms = Counter(fp)
        swapinv = all(ms[(a, b, g)] == ms[(b, a, g)] for (a, b, g) in ms)
        T = [T_of(*t) for t in fp]
        G = [G_of(*t) for t in fp]
        gp = Counter(x for x in G if x > 0)
        gn = Counter(-x for x in G if x < 0)
        if all(x == 0 for x in T):
            f = "T=0"
        elif swapinv:
            f = "1:1"
        else:
            if set(gp) == {4} and set(gn) == {6} and gp[4] * 4 == gn[6] * 6:
                f = "3:2 +4/-6"
            elif set(gp) == {6} and set(gn) == {4} and gp[6] * 6 == gn[4] * 4:
                f = "2:3 +6/-4"
            else:
                f = "OTHER"
        forms[f] += 1
        xtab[(f, bool(r.get("swap")), bool(r.get("twin")), r.get("Us") and "".join(
            "x" if u == r["Us"][0] else ("y" if u == r["Us"][1] else "z") for u in r["Us"]))] += 1
        if f not in ("T=0", "1:1"):
            k = gp.get(4, gp.get(6, 0)) // (3 if 4 in gp else 2) if not swapinv else None
            rows.append((r["C"], tuple(r["rows"]), tuple(r["tri"]), tuple(r["Us"]), f,
                         dict(sorted(Counter(T).items())), k, r.get("swap")))
    log("[taxonomy %s] forms: %s" % (path.split("/")[-1], dict(forms)))
    for (f, sw, tw, uc), v in sorted(xtab.items(), key=lambda kv: -kv[1]):
        log("   form %-9s swap=%s twin=%s Us=%s : %d" % (f, sw, tw, uc, v))
    for row in rows:
        log("   3:2 roster C=%d rows=%s tri=%s Us=%s form=%s T=%s k=%s swap=%s" % row)
    return forms


def stage_q2_forms(path, label):
    """L2: p,q closed forms and the per-triple pair masses u_<, v_<."""
    recs = dump_recs(path)
    bad_p = bad_q = bad_uint = bad_vint = bad_usum = bad_vsum = 0
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        n = r["n"]
        rows = tuple(r["rows"])
        C = r["C"]
        D = r["D"]
        full = (1 << n) - 1
        e, _ = my_dp(rows)
        xs = [i for i in range(n) if D >> i & 1]
        a, b, c = xs
        A = (e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)])
        idl, upn = my_ideals(rows), my_ups(rows)
        N = my_pair_dp(e, rows, idl, upn, n)
        subp = strip_mine(rows, 1 << c)
        e2, f2 = my_dp(subp)
        kc = [i for i in range(n) if i != c]
        idx2 = {v: j for j, v in enumerate(kc)}
        N2 = my_pair_dp(e2, subp, my_ideals(subp), my_ups(subp), len(subp))
        ia, ib = idx2[a], idx2[b]
        D3 = sum(d3_direct(*t) for t in fp)
        D2 = sum((min(x, y) + 1) * (y - x) for (x, y, g) in fp)
        p_closed = Fraction(e[full] + D3, 2 * e[full])
        q_closed = Fraction(A[2] + D2, 2 * A[2])
        if p_closed != Fraction(N[a][b], e[full]):
            bad_p += 1
        if q_closed != Fraction(N2[ia][ib], A[2]):
            bad_q += 1
        us = [Fraction(F3(*t) + d3_direct(*t), 2) for t in fp]
        vs = [Fraction((t[0] + 1) * (t[1] + 1) + min(t[0], t[1]) + 1
                       + (min(t[0], t[1]) + 1) * (t[1] - t[0]), 2) for t in fp]
        if any(x.denominator != 1 for x in us):
            bad_uint += 1
        if any(x.denominator != 1 for x in vs):
            bad_vint += 1
        if sum(us) != N[a][b]:
            bad_usum += 1
        if sum(vs) != N2[ia][ib]:
            bad_vsum += 1
    log("[L2 %s] %d recs | p closed-form != DP %d | q %d | u_< non-integer %d | "
        "v_< non-integer %d | sum u_< != N_P(a<b) %d | sum v_< != N_(P-c)(a<b) %d"
        % (label, len(recs), bad_p, bad_q, bad_uint, bad_vint, bad_usum, bad_vsum))


def stage_q6():
    log("== Q6  L2 closed forms (dumps) ==")
    stage_q2_forms(D10, "n=10")
    stage_q2_forms(D9, "|P|<=9")
    log("== Q6  taxonomy (Q1/Q16 claim) ==")
    taxonomy(D10)


if __name__ == "__main__":
    stage = sys.argv[1] if len(sys.argv) > 1 else "smoke"
    if stage == "smoke":
        recs = [json.loads(l) for l in open(D10)]
        r = recs[0]
        fp = [tuple(t) for t in r["fp"]]
        s = z3_sums(fp)
        log("record 0: n=%d C=%d tri=%s" % (r["n"], r["C"], r["tri"]))
        log("  dump   c=%d e=%d mu=%d A=%s E=%s" % (r["cc"], r["e"], r["mu"], r["A"], r["E"]))
        log("  mine   c=%d e=%d mu=%d A=%s E=%s" % (
            s["c"], s["e"], s["mu"], (s["Aa"], s["Ab"], s["Ac"]), (s["Eab"], s["Eac"], s["Ebc"])))
        log("  sigmas %s  kappas %s  C1=%s" % (sigmas_of(s), kappas_of(s), is_c1(s)))
        log("  sumT=%d sumG=%d sumdk=%d" % (sumT(fp), sumG(fp), sumdk(fp)))
        bad = 0
        for a in range(13):
            for b in range(13):
                for g in range(13):
                    if d3_direct(a, b, g) != d3_formula(a, b, g):
                        bad += 1
                        if bad < 5:
                            log("  D3 MISMATCH %s %s %s: %s vs %s" % (a, b, g, d3_direct(a, b, g), d3_formula(a, b, g)))
        log("  d3 direct-vs-formula on box 0..12 (2197): mismatches %d" % bad)
    elif stage == "q1":
        stage_q1()
    elif stage == "q3":
        stage_q3()
    elif stage == "q4":
        stage_q4()
    elif stage == "q5":
        stage_q5()
    elif stage == "q6":
        stage_q6()
    elif stage == "rebuild":
        rebuild_dump(D10, "n=10")
        rebuild_dump(D9, "|P|<=9")
    elif stage == "fence":
        stage_fence(int(sys.argv[2]) if len(sys.argv) > 2 else 8)
    open(OUT, "a").write("\n".join(_LOG) + "\n")
