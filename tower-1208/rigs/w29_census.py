"""Desk Q (20261208, row C5-19612) -- R-EXIT-DELTA attack 1: the twin support lemma.

OWN RIG (GP841).  Primitives dp_all/strip/remap/firstpos/le_list/insert_below/read_bin
reused READ-ONLY from w18_rgamma.py; every functional (d3,d2,dk,G,DELTA) coded here.
Fence bins are NOT used for conclusions: every C1 window below comes from the three
exhaustive censuses (|P|<=8 own test, dump-9, dump-10).

FACES
  A0  validation: own fp multiset vs the 1,801 dump records; |P|<=8 C1 count
  A1  census: class x |Min(C)| x max-exit  over all 1,907 C1 windows
  A2  every C1 window with max exit >= 3: full print (rows, C, class, |Min(C)|, support)
  A3  the xyx/yzz windows: six-shape anatomy (Min(C), A=Wa&Wb, u, v, atom e-values,
      chain sets of the level-1 signatures)
  A4  CUT FORMULA recomputation of M(t) as chain e-sums (length <= r) vs direct multiset;
      the atom identity 2*e(C\\{m,u}) = 3*e(C\\{m,v})
  A5  the class 'C1 + |Min(C)|=2': does max exit <= 2 hold?  counterexample list
Usage: python w29_census.py [A0|A1|A2|A3|A4|A5|all] [depthbox]
"""
import sys, os, json
from collections import Counter, defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18

DUMP10 = os.path.join(HERE, "w20-c1-dump-10.jsonl")
DUMP9 = os.path.join(HERE, "w20-c1-dump-9.jsonl")

# ------------------------------------------------------------------ functionals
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

def dk(a, b, g):
    return (g + 3) * (b - a) + min(b, g) - min(a, g)

def G(a, b, g):
    return d3(a, b, g) + (min(a, b) - g - 2) * (b - a) + min(a, g) - min(b, g)

def DELTA(a, b, g):
    return d3(a, b, g) + (b - a) * (min(a, b) - 2 * g - 5) + 2 * min(a, g) - 2 * min(b, g)

def cls_of(Us):
    a, b, c = Us
    if a == b == c: return "xxx"
    if a == b: return "xxy"
    if a == c: return "xyx"
    if b == c: return "yzz"
    return "xyz"

# ------------------------------------------------------------------ window build
def build(rows, Cmask, tri):
    """exit-time data of one window, all in C-index space."""
    Dm = 0
    for t in tri:
        Dm |= 1 << t
    e, idl, up = w18.dp_all(rows)
    Crows, kept = w18.strip(rows, Dm)
    iC = {v: k for k, v in enumerate(kept)}
    nC = len(kept)
    full = (1 << nC) - 1
    Us = [w18.remap(up[t] & Cmask, iC) for t in tri]
    fp = w18.firstpos(Crows, Us)
    eC, idlC, upC = w18.dp_all(Crows)
    return dict(rows=rows, tri=tuple(tri), C=Cmask, Crows=Crows, kept=kept, nC=nC,
                full=full, Us=Us, fp=fp, W=[full ^ U for U in Us], eC=eC,
                idlC=idlC, upC=upC, eP=e[full if False else (1 << len(rows)) - 1])

def win8():
    out = []
    for n in range(4, 9):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in w18.win_iter(n):
            kap = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
            if eP != 2 * sum(E) + 12 * cc:
                continue
            if not (kap[0] == kap[1] == kap[2]):
                continue
            w = build(rows, C, x)
            w.update(dict(n=n, A=A, E=E, cc=cc, e=eP, mu=mu, depth="8"))
            out.append(w)
    return out

def load(p):
    return [json.loads(l) for l in open(p)]

def recs():
    R = list(win8())
    for p, lab in ((DUMP9, "9"), (DUMP10, "10")):
        for r in load(p):
            w = build(tuple(r["rows"]), r["C"], tuple(r["tri"]))
            w.update(dict(n=r["n"], A=r["A"], E=r["E"], cc=r["cc"], e=r["e"],
                          mu=r["mu"], depth=lab, dump_us=r["Us"],
                          dump_fp=[tuple(t) for t in r["fp"]],
                          swap=r.get("swap"), cmin=r.get("cmin"), minP=r.get("minP")))
            R.append(w)
    return R

# ------------------------------------------------------------------ structure
def minimals(Crows, mask):
    """elements minimal in the induced subposet on `mask` (C-index space)."""
    out = []
    m = mask
    while m:
        b = m & -m
        i = b.bit_length() - 1
        m ^= b
        if Crows[i] & mask == 0:
            out.append(i)
    return out

def maxexit(fp):
    return max((max(t) for t in fp), default=-1)

def support(fp):
    return sorted(set(fp))

def chains(r, W, full):
    """all exit-signature chains y_1..y_k, k<=r, of the ideal lattice of C.
       Returns list of (chain, signature) with signature the triple of exit times
       encoded as (t_a,t_b,t_c) with t_x = j-1 if y_j notin W_x (first such j),
       else |chain| if the chain never leaves W_x."""
    nC = full.bit_length()
    out = []
    def rec(pref, mask, sig):
        if len(pref) == r:
            out.append((tuple(pref), tuple(sig)))
            return
        for y in minimals_of(mask):
            ns = list(sig)
            for k in range(3):
                if ns[k] is None and not (W[k] >> y & 1):
                    ns[k] = len(pref)
            rec(pref + [y], mask ^ (1 << y), ns)
    def minimals_of(mask):
        return [i for i in range(nC) if mask >> i & 1 and (CURROWS[i] & mask) == 0]
    rec([], full, [None, None, None])
    return out

# ------------------------------------------------------------------ faces
def A0(R):
    print("A0 validation")
    bad = Counter()
    for r in R:
        if r["depth"] == "8":
            continue
        if list(r["Us"]) != list(r["dump_us"]):
            bad["Us"] += 1
        if Counter(r["fp"]) != Counter(r["dump_fp"]):
            bad["fp"] += 1
    print("   dump records %d   mismatches %s" % (sum(1 for r in R if r["depth"] != "8"), dict(bad)))
    print("   |P|<=8 C1 windows (own test) %d" % sum(1 for r in R if r["depth"] == "8"))
    print("   total windows %d  (|LE(C)| sum %d)" % (len(R), sum(len(r["fp"]) for r in R)))
    c = Counter((r["depth"], cls_of(r["Us"])) for r in R)
    print("   class census %s" % dict(sorted(c.items())))
    # twin pointwise check
    tw = Counter()
    for r in R:
        k = cls_of(r["Us"])
        if k == "xyx":
            tw[all(t[0] == t[2] for t in r["fp"])] += 1
        if k == "yzz":
            tw[all(t[1] == t[2] for t in r["fp"])] += 1
    print("   twin pointwise (alpha=gamma resp beta=gamma) %s" % dict(tw))

def A1(R):
    print("A1 census: class x |Min(C)| x max-exit  (all %d C1 windows)" % len(R))
    tab = Counter()
    for r in R:
        mc = len(minimals(r["Crows"], r["full"]))
        tab[(cls_of(r["Us"]), mc, maxexit(r["fp"]))] += 1
    keys = sorted(tab)
    print("   %-4s %-6s %-4s %s" % ("cls", "|MinC|", "mxex", "windows"))
    for k in keys:
        print("   %-4s %-6d %-4d %d" % (k[0], k[1], k[2], tab[k]))
    print("   --- marginal: |Min(C)| vs class")
    m1 = Counter((cls_of(r["Us"]), len(minimals(r["Crows"], r["full"]))) for r in R)
    for k in sorted(m1):
        print("      %-4s |Min(C)|=%-2d : %d" % (k[0], k[1], m1[k]))
    print("   --- marginal: max exit vs class")
    m2 = Counter((cls_of(r["Us"]), maxexit(r["fp"])) for r in R)
    for k in sorted(m2):
        print("      %-4s maxexit=%-2d : %d" % (k[0], k[1], m2[k]))
    print("   --- |Min(C)|=2 and maxexit>=3: list")
    for r in R:
        if len(minimals(r["Crows"], r["full"])) == 2 and maxexit(r["fp"]) >= 3:
            print("      depth %s cls %-3s C=%d |Min(C)|=2 maxexit=%d support=%s"
                  % (r["depth"], cls_of(r["Us"]), r["C"], maxexit(r["fp"]), support(r["fp"])))
    print("   --- |Min(C)|=2 count by maxexit (all classes)")
    m3 = Counter((maxexit(r["fp"])) for r in R if len(minimals(r["Crows"], r["full"])) == 2)
    print("      %s" % dict(sorted(m3.items())))

def A2(R):
    print("A2 all C1 windows with max exit >= 3")
    n = 0
    for r in R:
        if maxexit(r["fp"]) < 3:
            continue
        n += 1
        mc = len(minimals(r["Crows"], r["full"]))
        car = Counter((t, DELTA(*t)) for t in r["fp"])
        print("   depth %s cls %-4s C=%-5d n=%d |Min(C)|=%d |Min(P)|=%s maxexit=%d"
              % (r["depth"], cls_of(r["Us"]), r["C"], r["n"], mc, r.get("minP"),
                 maxexit(r["fp"])))
        print("      rows=%s tri=%s" % (list(r["rows"]), list(r["tri"])))
        print("      e=%s A=%s E=%s c=%s" % (r["e"], r["A"], r["E"], r["cc"]))
        print("      |LE(C)|=%d support=%s" % (len(r["fp"]), support(r["fp"])))
        print("      sumG=%d sumDELTA=%d G-carriers=%s"
              % (sum(G(*t) for t in r["fp"]), sum(DELTA(*t) for t in r["fp"]),
                 {t: v for t, v in Counter(t for t in r["fp"] if G(*t)).items()}))
        print("      DELTA-carriers=%s"
              % {t: v for t, v in Counter(t for t in r["fp"] if DELTA(*t)).items()})
        print("      swap=%s cmin=%s" % (r.get("swap"), r.get("cmin")))
    print("   count %d" % n)


def main():
    face = sys.argv[1] if len(sys.argv) > 1 else "all"
    import time
    t0 = time.time()
    R = recs()
    print("loaded %d windows in %.1fs" % (len(R), time.time() - t0))
    if face in ("A0", "all"): A0(R)
    if face in ("A1", "all"): A1(R)
    if face in ("A2", "all"): A2(R)
    print("done %.1fs" % (time.time() - t0))

if __name__ == "__main__":
    main()
