"""Desk SIX-MECH (20261207) -- mechanical decomposition of the six swap-failure
C1 windows of w20-c1-dump-10.jsonl.

FACES (all machine, own code w24_*):
  P1  count swap==false records; print n,rows,tri  (expect 6)
  P2  per-window E3 decomposition: T(L)=d3(a,b,g)+(min(a,b)+1)(b-a) over dump fp list;
      distinct T values with multiplicities + total sum (expect 0)
  P3  involution candidates on the fp-triple multiset:
      (i) swap   phi(a,b,g)=(b,a,g)
      (ii) cyclic phi(a,b,g)=(b,g,a)
      (iii) rot3  phi(a,b,g)=(g,b,a)  (swap first/third -- the |LE(C)|-class rotation)
      pass = multiset-invariant under phi AND T antisymmetric under phi (T(phi t)=-T t)
      plus the generic sign-symmetry of the T-multiset (necessary for any cancelling
      involution) and the residual unmatched T-multiset after greedy +/- cancellation
  P4  U-pattern faces: Us field, classify (x,y,x) vs (x,y,z)
  P5  cross-check ALL 1403: sum==0 count (expect 1403), candidate pass counts overall

d3 is COPIED from w18_rgamma.py (desk I Lemma Z3, TOWER-RGAMMA-20261207 lines 37-38):
    P(u,v,g) = sum_{0<=i<j, i<=u, j<=v} [(g+1) + [i<=g] + [j<=g]]
    d3(a,b,g) = P(a,b,g) - P(b,a,g)
Usage: python w24_six_mech.py
"""
import sys, os, json, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
DUMP = os.path.join(HERE, "w20-c1-dump-10.jsonl")

sys.setrecursionlimit(10000)

# ---- desk I Lemma Z3 d3, copied from w18_rgamma.py (lines 288-309) ----
_D3 = {}

def P(u, v, g):
    t = 0
    for i in range(u + 1):
        for j in range(i + 1, v + 1):
            t += (g + 1) + (1 if i <= g else 0) + (1 if j <= g else 0)
    return t

def d3(alpha, beta, gamma):
    key = (alpha, beta, gamma)
    v = _D3.get(key)
    if v is not None:
        return v
    out = P(alpha, beta, gamma) - P(beta, alpha, gamma)
    _D3[key] = out
    return out

def T(alpha, beta, gamma):
    """E3 per-LE-of-C term: d3 + (min(alpha,beta)+1)(beta-alpha)
       (desk K Lemma E3, TOWER-EXCHANGE-20261207 lines 49, 142-143)."""
    return d3(alpha, beta, gamma) + (min(alpha, beta) + 1) * (beta - alpha)

# ---- candidate bijections on triples ----
def phi_swap(t):     a,b,g = t;  return (b, a, g)
def phi_cyc(t):      a,b,g = t;  return (b, g, a)
def phi_rot3(t):     a,b,g = t;  return (g, b, a)

CANDS = [("swap", phi_swap), ("cyclic", phi_cyc), ("rot3", phi_rot3)]

def candidate_pass(fp, phi):
    """pass = fp-multiset invariant under phi AND T antisymmetric under phi on support."""
    ms = Counter(fp)
    inv = Counter(phi(t) for t in fp)
    invariant = (ms == inv)
    antisym = all(T(*phi(t)) == -T(*t) for t in ms.keys())
    return invariant, antisym, (invariant and antisym)

def residual_sign_symmetry(fp):
    """Generic necessary condition for ANY cancelling involution:
       T-multiset N = {T(t): t in fp} is sign-symmetric (N == -N as multiset).
       Return (sign_symmetric, residual Counter after greedy +/- cancellation)."""
    N = Counter(T(*t) for t in fp)
    neg = Counter({-k: c for k, c in N.items()})   # multiplicities preserved
    sign_sym = (N == neg)
    # greedy cancellation: pair +v with -v, leftover = residual multiset of T values;
    # T=0 terms are self-cancelling (contribute nothing) and are not residuals
    rem = Counter(N)
    for v in list(rem.keys()):
        if v == 0:
            rem[0] = 0
            continue
        if v > 0:
            c = min(rem[v], rem[-v])
            rem[v] -= c
            rem[-v] -= c
    residual = Counter({k: c for k, c in rem.items() if c})
    return sign_sym, residual

def classify_us(Us):
    x, y, z = Us
    if x == y == z:
        return "xxx"
    if x == z:
        return "xyx"      # (a,c) twins, U_a = U_c
    if x == y:
        return "xxy"      # twin (U_a = U_b) -- the swap-twin
    if y == z:
        return "yzz"
    return "xyz"          # all pairwise distinct

def main():
    recs = [json.loads(l) for l in open(DUMP)]
    N = len(recs)
    print("P0  records = %d" % N)

    # ---- P1: swap==false records ----
    six = [r for r in recs if not r["swap"]]
    print("\nP1  swap==false count = %d (expect 6)" % len(six))
    for r in six:
        print("    n=%d rows=%s C=%d tri=%s cchain=%s cmin=%s minP=%s nauto=%s pointwise=%s twin=%s"
              % (r["n"], r["rows"], r["C"], tuple(r["tri"]), r["cchain"], r["cmin"],
                 r["minP"], r.get("nauto"), r["pointwise"], r["twin"]))

    # ---- P2: per-window E3 decomposition ----
    print("\nP2  E3 decomposition over dump fp (T = d3 + (min(a,b)+1)(b-a))")
    for r in six:
        fp = [tuple(t) for t in r["fp"]]
        tvals = Counter(T(*t) for t in fp)
        tot = sum(T(*t) for t in fp)
        dsum = sum(d3(*t) for t in fp)
        d2sum = sum((min(t[0], t[1]) + 1) * (t[1] - t[0]) for t in fp)
        print("  window n=%d rows=%s C=%d  |LE(C)|=%d (len fp=%d, cc=%d)"
              % (r["n"], r["rows"], r["C"], len(fp), len(fp), r["cc"]))
        # distinct T values with multiplicities, sorted
        items = sorted(tvals.items())
        print("     T-multiset (value x multiplicity): %s"
              % ", ".join("%d x%d" % (v, c) for v, c in items))
        print("     d3-sum=%d  d2-sum=%d  E3 total-sum=%d  (expect 0)"
              % (dsum, d2sum, tot))
        # full triple multiset
        tri_ms = Counter(fp)
        print("     fp-triple multiset: %s"
              % ", ".join("(%d,%d,%d) x%d" % (t[0], t[1], t[2], c)
                          for t, c in sorted(tri_ms.items())))

    # ---- P3: involution candidates on the six ----
    print("\nP3  involution candidates on the six (pass = multiset-invariant + T-antisym)")
    print("  window            swap                cyclic              rot3                signsym  residual")
    for r in six:
        fp = [tuple(t) for t in r["fp"]]
        row = []
        for nm, phi in CANDS:
            inv, antisym, p = candidate_pass(fp, phi)
            row.append("%s(inv=%d,ant=%d)" % ("PASS" if p else "fail", inv, antisym))
        signsym, resid = residual_sign_symmetry(fp)
        resid_s = ("none" if not resid
                   else ", ".join("%d x%d" % (v, c) for v, c in sorted(resid.items())))
        print("  n=%d C=%-4d tri=%-11s %s %s %s %s  resid=[%s]"
              % (r["n"], r["C"], str(tuple(r["tri"])),
                 row[0], row[1], row[2], "signsym=%d" % signsym, resid_s))
    # matrix summary
    print("  candidate pass counts over the six:")
    for nm, phi in CANDS:
        c = sum(1 for r in six if candidate_pass([tuple(t) for t in r["fp"]], phi)[2])
        print("     %s: %d / 6" % (nm, c))
    gc = sum(1 for r in six if residual_sign_symmetry([tuple(t) for t in r["fp"]])[0])
    print("     generic sign-symmetry of T-multiset (necessary for ANY T<->-T pairing): %d / 6" % gc)

    # ---- P3b: the weighted cancellation structure on the six ----
    print("\nP3b  weighted cancellation structure (the residual IS the witness):")
    for r in six:
        fp = [tuple(t) for t in r["fp"]]
        signsym, resid = residual_sign_symmetry(fp)
        pos = sorted((v, c) for v, c in resid.items() if v > 0)
        neg = sorted((v, c) for v, c in resid.items() if v < 0)
        rel = " + ".join("%d*(%d)" % (c, v) for v, c in pos + neg)
        tot = sum(v * c for v, c in resid.items())
        nz = sum(1 for t in fp if T(*t) != 0)
        print("  n=%d C=%-4d  |LE(C)|=%d  T!=0 terms: %d  cancel: %s = %d"
              % (r["n"], r["C"], len(fp), nz, rel, tot))
        # triple-level attribution of the nonzero T values
        att = {}
        for t in sorted(set(fp)):
            tv = T(*t)
            if tv != 0:
                att[t] = (tv, fp.count(t))
        print("       nonzero triple types: %s"
              % ", ".join("(%d,%d,%d) T=%+d x%d" % (t[0], t[1], t[2], tv, c)
                          for t, (tv, c) in sorted(att.items())))
        print("       D-pair vals (dump): %s  bal=%s" % (r["vals"], r["bal"]))

    # ---- P4: U-pattern faces ----
    print("\nP4  U-pattern faces (Us field, classify)")
    for r in six:
        Us = r["Us"]
        print("  n=%d rows=%s C=%d  Us=%s  class=%s"
              % (r["n"], r["rows"], r["C"], Us, classify_us(Us)))
    from collections import Counter as C2
    cls = C2(classify_us(r["Us"]) for r in six)
    print("  class tally over the six: %s" % dict(cls))

    # ---- P5: cross-check on ALL 1403 ----
    print("\nP5  cross-check on ALL %d records" % N)
    zero = 0
    pass_counts = {nm: 0 for nm, _ in CANDS}
    signsym_all = 0
    resid_fail = 0
    swap_pass = 0
    xt = Counter()   # cross-tab: swap-candidate-pass  x  signsym  x  in-six
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        tot = sum(T(*t) for t in fp)
        if tot == 0:
            zero += 1
        sp = candidate_pass(fp, phi_swap)[2]
        if sp:
            swap_pass += 1
        for nm, phi in CANDS:
            if candidate_pass(fp, phi)[2]:
                pass_counts[nm] += 1
        ss, resid = residual_sign_symmetry(fp)
        if ss:
            signsym_all += 1
        if resid:
            resid_fail += 1
        xt[(sp, ss, not r["swap"])] += 1
    print("  windows with E3 sum == 0 : %d / %d (expect %d)" % (zero, N, N))
    for nm in pass_counts:
        print("  candidate '%s' passes on : %d / %d" % (nm, pass_counts[nm], N))
    print("  generic sign-symmetry of T-multiset : %d / %d" % (signsym_all, N))
    print("  windows with NON-EMPTY residual after greedy +/- cancel : %d / %d" % (resid_fail, N))
    print("  cross-tab (swap-cand-pass, signsym, swap==false):")
    for k in sorted(xt):
        print("     swap=%d signsym=%d swapfalse=%d : %d windows" % (k[0], k[1], k[2], xt[k]))
    # the 6 are exactly the swap-candidate failures
    sw_fail = [r for r in recs if not candidate_pass([tuple(t) for t in r["fp"]], phi_swap)[2]]
    print("  swap-candidate failures = %d ; identical to dump swap==false set: %s"
          % (len(sw_fail),
             sorted(map(str, [(r["rows"], r["C"]) for r in sw_fail]))
             == sorted(map(str, [(r["rows"], r["C"]) for r in six]))))

    # ---- P6: p and q at the six, DIRECT pair counts (w18 machinery) vs the
    #      Δ3/Δ2 firstpos formula (desk I Lemma Z3 + desk K Lemma E3) ----
    sys.path.insert(0, HERE)
    import w18_rgamma as w18
    from fractions import Fraction
    print("\nP6  p = lam_P(a,b), q = lam_{P-c}(a,b) at the six (direct vs formula)")
    for r in six:
        rows = tuple(r["rows"])
        a, b, c3 = r["tri"]
        fp = [tuple(t) for t in r["fp"]]
        dsum = sum(d3(*t) for t in fp)          # Delta3 = N_P(a<b)-N_P(b<a)
        d2sum = sum((min(t[0], t[1]) + 1) * (t[1] - t[0]) for t in fp)  # Delta2
        e, idl, up = w18.dp_all(rows)
        eP, N = w18.pair_counts(rows, e, idl, up)
        p = Fraction(N[a][b], eP)
        rc, kept = w18.strip(rows, {c3})
        i2 = {v: k for k, v in enumerate(kept)}
        Ec, Nc = w18.pair_counts(rc)
        q = Fraction(Nc[i2[a]][i2[b]], Ec)
        Ac = r["A"][2]
        p_f = Fraction(1, 2) + Fraction(dsum, 2 * eP)
        q_f = Fraction(1, 2) + Fraction(d2sum, 2 * Ac)
        print("  C=%-4d e=%-5d A_c=%-5d: p=%s q=%s  (formula p=%s q=%s; match %s)"
              % (r["C"], eP, Ac, p, q, p_f, q_f,
                 "YES" if (p == p_f and q == q_f) else "NO"))
        print("      p-1/2 = %s = D3/2e ; q-1/2 = %s = D2/2A_c ; "
              "e(p-1/2)+A_c(q-1/2) = %s  [p==1/2: %s, q==1/2: %s]"
              % (p - Fraction(1, 2), q - Fraction(1, 2),
                 eP * (p - Fraction(1, 2)) + Ac * (q - Fraction(1, 2)),
                 p == Fraction(1, 2), q == Fraction(1, 2)))

if __name__ == "__main__":
    main()
