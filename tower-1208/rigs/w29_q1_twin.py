"""Desk Q re-fire (20261208, row C5-19612) -- ATTACK 1: the twin support lemma faces.

GP841: every number below is printed by THIS rig.  Primitives dp_all/strip/remap/
firstpos/le_list/insert_below/read_bin reused READ-ONLY from w18_rgamma.py.
Window builder, functionals P/d3/dk/G/DELTA, minimals/maxexit reused READ-ONLY from the
SURVIVING FILES of the dead desk Q (w29_census.py); minof/ideals_of_size from w29_shape.py.
Their faces were re-run at this door first (w29-census-REDRIVEN-OUTPUT.txt,
w29-shape-REDRIVEN-OUTPUT.txt) -- including the w29_shape A4 face `1899/1907` (8 degenerate
windows: chainsig truncates fully-non-exiting tails) and the A4 `DIFFER` label at C=923
(fixed xyx orientation; the yzz law is the twin mirror 3e(C\\{m,u}) = 2e(C\\{m,v})).
This rig re-implements the CUT FORMULA with desk O's `r = max{t_x+1 : t_x < |C|}` rule
(zero-length chain when no coordinate exits before |C|) and gets 1907/1907.

FACES
  S0  reuse validation + own CUT FORMULA chain sums (all triples, all 1907 windows)
  S1  measure-first: class x |Min(C)| x max-exit + region shape |A| x 2-ideal-in-A x
      Min(C)&C' x swap-invariance  (marginals + joint)
  S2  answers: is |Min(C)|=2 forced at every xyx/yzz?  is max-exit>=3 realized at any
      NON-swap-invariant C1 window?  (named windows)
  S3  structural equivalences (L-Q1 gamma=0 <=> Min(C)&C' ; L-Q2 min(alpha,beta)>=2 <=>
      2-ideal in A ; L-Q3 twin sufficiency) machine-checked over all 1907
  S4  mass squeeze: identity (M) 12c = sum of the four walk atom-sums at a,c-twin C1
      windows (PROVED via A0K 2.4 walks + C1a) + front-placement bound 6Sa+2Scp+Sb <= 6c
  S5  R-EXIT-DELTA global face: unpaired DELTA mass, per-class
Usage: python w29_q1_twin.py [S0|S1|S2|S3|S4|S5|all]
"""
import sys, os, json, time
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W          # REUSED read-only (dead desk Q survivor)
import w29_shape as WS         # REUSED read-only (dead desk Q survivor)

minof = WS.minof


def twin_ac(r):
    return r["Us"][0] == r["Us"][2]


def twin_bc(r):
    return r["Us"][1] == r["Us"][2]


def regions(r):
    """A = Wa&Wb, B = Wa\\Wb, Cp = Wb\\Wa, OUT = C\\(Wa|Wb), all in C-index masks."""
    Wa, Wb, Wc = r["W"]
    f = r["full"]
    A = Wa & Wb
    B = Wa & (f ^ Wb)
    Cp = Wb & (f ^ Wa)
    OUT = f & ~(Wa | Wb)
    return A, B, Cp, OUT


def swapinv(r):
    """is the fp-multiset (alpha,beta)-swap invariant?  (own computation, all depths)"""
    M = Counter(r["fp"])
    return all(M.get((b, a, g), 0) == v for (a, b, g), v in M.items())


def has2ideal(Crows, mask):
    return len(WS.ideals_of_size(Crows, mask, 2)) > 0


def cutsums(r, K):
    """own CUT FORMULA: M(t) as sum of e(C\\chain) over exit-signature chains of length
       exactly r_len = max{t_x+1 : t_x < |C|} (0 when no coordinate exits before |C|)."""
    nC = r["nC"]
    Ws = r["W"]
    ts = [t for coord in zip(*r["fp"]) for t in coord]
    r_len = max([t + 1 for t in ts if t < nC], default=0)
    r_len = min(r_len, K)
    acc = Counter()
    chains = []

    def rec(pref, rest):
        if len(pref) == r_len:
            sig = []
            for k in range(3):
                t = nC
                for j, y in enumerate(pref, start=1):
                    if not (Ws[k] >> y & 1):
                        t = j - 1
                        break
                sig.append(t)
            mask = r["full"]
            for y in pref:
                mask ^= 1 << y
            acc[tuple(sig)] += r["eC"][mask]
            chains.append((tuple(pref), tuple(sig), r["eC"][mask]))
            return
        for y in minof(r["Crows"], rest):
            rec(pref + [y], rest ^ (1 << y))
    rec([], r["full"])
    return acc, chains, r_len


def Pmask(r, s):
    """mask in P-space of the C-elements listed in C-index space `s`, plus removal set."""
    m = 0
    for c in s:
        m |= 1 << r["kept"][c]
    return m


def eP_del(r, earr, extra_c_indices, drop_tri_positions):
    """e(P \\ (D-subset by tri positions) \\ (C-elements by C-index))."""
    m = 0
    for p in drop_tri_positions:
        m |= 1 << r["tri"][p]
    m |= Pmask(r, extra_c_indices)
    return earr[((1 << len(r["rows"])) - 1) ^ m]


# ---------------------------------------------------------------- S0
def S0(R):
    print("S0 reuse validation + own CUT FORMULA (tail clause, r = max{t+1: t<|C|})")
    tot = bad = 0
    degenerate = 0
    for r in R:
        acc, chains, r_len = cutsums(r, 4)
        M = Counter(r["fp"])
        keys = set(acc) | set(M)
        if any(acc.get(t, 0) != M.get(t, 0) for t in keys):
            bad += 1
            if bad <= 6:
                print("   MISMATCH cls=%s C=%d r_len=%d  own=%s dump=%s"
                      % (W.cls_of(r["Us"]), r["C"], r_len, dict(acc), dict(M)))
        if r_len == 0:
            degenerate += 1
        tot += 1
    print("   windows %d   cut-formula mismatches %d   zero-length-chain windows %d"
          % (tot, bad, degenerate))
    print("   chain-sum = |LE(C)|: %d/%d windows" %
          (sum(1 for r in R if sum(cutsums(r, 4)[0].values()) == len(r["fp"])), len(R)))
    sw = Counter(swapinv(r) for r in R)
    print("   own swap-invariance of fp-multiset: %s" % dict(sw))
    print("   non-swap-invariant windows: %s"
          % sorted((r["depth"], W.cls_of(r["Us"]), r["C"]) for r in R if not swapinv(r)))
    return sw


# ---------------------------------------------------------------- S1
def shape_of(r):
    A, B, Cp, OUT = regions(r)
    mc = minof(r["Crows"], r["full"])
    inA = [y for y in mc if A >> y & 1]
    inB = [y for y in mc if B >> y & 1]
    inCp = [y for y in mc if Cp >> y & 1]
    inOUT = [y for y in mc if OUT >> y & 1]
    return dict(A=A, B=B, Cp=Cp, OUT=OUT, mc=mc, inA=inA, inB=inB, inCp=inCp, inOUT=inOUT,
                szA=bin(A).count("1"), two=has2ideal(r["Crows"], A),
                mx=W.maxexit(r["fp"]), mnc=len(mc))


def S1(R):
    print("S1 measure-first: class x |Min(C)| x maxexit  and  class x |A| x 2-ideal-in-A x Min&CP")
    tab = Counter()
    for r in R:
        s = shape_of(r)
        tab[(W.cls_of(r["Us"]), s["mnc"], s["mx"])] += 1
    print("   --- joint class x |Min(C)| x maxexit")
    for k in sorted(tab):
        print("      %-4s |MinC|=%-2d mxex=%d : %d" % (k[0], k[1], k[2], tab[k]))
    tab2 = Counter()
    for r in R:
        s = shape_of(r)
        tab2[(W.cls_of(r["Us"]), s["szA"], s["two"], bool(s["inCp"]), swapinv(r))] += 1
    print("   --- joint class x |A| x 2-ideal-in-A x Min(C)&C' nonempty x swapinv")
    for k in sorted(tab2):
        print("      %-4s |A|=%-2d 2ideal=%-5s MinCp=%-5s swapinv=%-5s : %d"
              % (k[0], k[1], k[2], k[3], k[4], tab2[k]))
    tab3 = Counter()
    for r in R:
        s = shape_of(r)
        tab3[(W.cls_of(r["Us"]), s["mnc"], s["szA"])] += 1
    print("   --- joint class x |Min(C)| x |A|")
    for k in sorted(tab3):
        print("      %-4s |MinC|=%-2d |A|=%-2d : %d" % (k[0], k[1], k[2], tab3[k]))


# ---------------------------------------------------------------- S2
def S2(R):
    print("S2 the two brief questions")
    q1 = [(W.cls_of(r["Us"]), r["C"], shape_of(r)["mnc"]) for r in R
          if W.cls_of(r["Us"]) in ("xyx", "yzz")]
    print("   Q1  |Min(C)|=2 forced at every xyx/yzz?  faces: %s" % sorted(q1))
    print("   Q1 verdict: %s" % ("YES (all %d)" % len(q1) if all(t[2] == 2 for t in q1)
                                 else "NO -> %s" % [t for t in q1 if t[2] != 2]))
    n = [(W.cls_of(r["Us"]), r["C"], shape_of(r)["mx"], swapinv(r)) for r in R
         if shape_of(r)["mx"] >= 3]
    print("   Q2  max-exit>=3 windows: %s" % sorted(n))
    print("   Q2 verdict: any NON-swap-invariant C1 window with maxexit>=3? %s"
          % ([t for t in n if not t[3]] or "NONE (all %d are swap-invariant)" % len(n)))
    q3 = [(W.cls_of(r["Us"]), r["C"], shape_of(r)["szA"], shape_of(r)["two"])
          for r in R if W.cls_of(r["Us"]) in ("xyx", "yzz")]
    print("   Q3  the six: |A| and 2-ideal-in-A: %s" % sorted(q3))
    cnt = Counter((W.cls_of(r["Us"]), shape_of(r)["szA"]) for r in R)
    print("   Q4  |A| marginal by class: %s" % dict(sorted(cnt.items())))


# ---------------------------------------------------------------- S3
def S3(R):
    print("S3 structural equivalences (L-Q1 / L-Q2 / L-Q3), machine over all %d" % len(R))
    c1 = c1n = c2 = c2n = c3 = c3n = 0
    ex1, ex2 = [], []
    for r in R:
        s = shape_of(r)
        M = Counter(r["fp"])
        g0 = any(t[2] == 0 and t[0] == 0 and t[1] >= 1 for t in M)
        cp = bool(s["inCp"])
        if twin_ac(r):
            c1 += 1
            if g0 == cp:
                c1n += 1
            else:
                ex1.append((r["C"], W.cls_of(r["Us"]), g0, cp))
        lo2 = any(min(t[0], t[1]) >= 2 for t in M)
        two = s["two"]
        c2 += 1
        if lo2 == two:
            c2n += 1
        elif r["nC"] >= 3:
            ex2.append((r["C"], W.cls_of(r["Us"]), lo2, two, r["nC"]))
        # L-Q3: at a,c-twin, DELTA-carriers must come from g0-source or level>=2-source
        if twin_ac(r):
            dc = [t for t in M if W.DELTA(*t)]
            src = g0 or any(min(t[0], t[1]) >= 2 for t in dc)
            c3 += 1
            if (bool(dc) == src):
                c3n += 1
    print("   L-Q1  (0,beta,0)-carrier <=> Min(C)&(Wb\\Wa)<>empty at a,c-twin: %d/%d  exceptions %s"
          % (c1n, c1, ex1[:6]))
    print("   L-Q2  min(alpha,beta)>=2 realized <=> 2-ideal in A=Wa&Wb: %d/%d  exceptions(|C|>=3) %s"
          % (c2n, c2, ex2[:6]))
    print("   L-Q3  DELTA-carriers at a,c-twin are exactly the (L-Q1 or level>=2) sources: %d/%d"
          % (c3n, c3))
    # the sufficiency lemma face: twin windows satisfying both shape conditions
    good = [r for r in R if twin_ac(r) and not shape_of(r)["inCp"] and not shape_of(r)["two"]]
    bad = [r for r in good if any(W.DELTA(*t) for t in set(r["fp"]))]
    print("   twin windows with Min(C)&C'=empty AND no 2-ideal in A: %d  of which DELTA<>0 "
          "somewhere on support: %d" % (len(good), len(bad)))
    tw = [r for r in R if twin_ac(r)]
    print("   a,c-twin C1 windows total %d ; of these with |A|>=2: %d ; with Min(C)&C'<>empty: %d"
          % (len(tw), sum(1 for r in tw if shape_of(r)["szA"] >= 2),
             sum(1 for r in tw if shape_of(r)["inCp"])))
    print("   NON-swap-invariant windows (the six): all a,c-twin? %s"
          % all(twin_ac(r) for r in R if not swapinv(r)))


# ---------------------------------------------------------------- S4
def S4(R):
    print("S4 mass squeeze at a,c-twin C1 windows (identity M + front-placement bound)")
    n_id = n_bad = n_bd = 0
    rows6 = []
    for r in R:
        if not twin_ac(r):
            continue
        earr, idl, up = w18.dp_all(r["rows"])
        r["earr"] = earr
        s = shape_of(r)
        Wa, Wb, Wc = r["W"]
        mc = s["mc"]
        Sa = sum(r["eC"][r["full"] ^ (1 << y)] for y in s["inA"])
        Sb = sum(r["eC"][r["full"] ^ (1 << y)] for y in s["inB"])
        Sc = sum(r["eC"][r["full"] ^ (1 << y)] for y in s["inCp"])
        So = sum(r["eC"][r["full"] ^ (1 << y)] for y in s["inOUT"])
        c = r["cc"]
        lhs = 0
        for y in mc:
            inWa, inWb = Wa >> y & 1, Wb >> y & 1
            if inWb:                       # Min(C) & Wb  -> e(P\a,y) + e(P\c,y)
                lhs += eP_del(r, earr, [y], [0]) + eP_del(r, earr, [y], [2])
            if Wa >> y & 1:                # Min(C) & W(=Wa=Wc) -> e(P\b,y)
                lhs += eP_del(r, earr, [y], [1])
            if inWa and inWb:              # Min(C) & A -> e(P\y)
                lhs += eP_del(r, earr, [y], [])
        n_id += 1
        if lhs != 12 * c:
            n_bad += 1
            if n_bad <= 5:
                print("   IDENTITY FAIL C=%d cls=%s lhs=%d 12c=%d" % (r["C"], W.cls_of(r["Us"]), lhs, 12 * c))
        bound = 6 * Sa + 2 * Sc + Sb
        if bound <= 6 * c:
            n_bd += 1
        if W.cls_of(r["Us"]) in ("xyx", "yzz"):
            rows6.append((r["C"], c, Sa, Sb, Sc, So, lhs, 12 * c, bound, 6 * c,
                          sum(1 for _ in [0])))
    print("   identity (M): %d/%d exact, %d failures" % (n_id - n_bad, n_id, n_bad))
    print("   front-placement bound 6Sa+2Scp+Sb <= 6c: %d/%d" % (n_bd, n_id))
    print("   the six (a,c-twin side): C  c  Sa  Sb  Scp  Sout  lhs(M) 12c  bound 6c")
    for t in rows6:
        print("      C=%-5d c=%-5d Sa=%-4d Sb=%-4d Sc=%-4d So=%-4d | %d=%d | %d<=%d"
              % (t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8], t[9]))
    # also the yzz mirror identity (b,c-twin)
    n_id2 = n_bad2 = 0
    for r in R:
        if not twin_bc(r) or twin_ac(r):
            continue
        earr = r.get("earr")
        if earr is None:
            earr, _, _ = w18.dp_all(r["rows"])
            r["earr"] = earr
        s = shape_of(r)
        Wa, Wb, Wc = r["W"]
        lhs = 0
        for y in s["mc"]:
            if Wa >> y & 1:
                lhs += eP_del(r, earr, [y], [1]) + eP_del(r, earr, [y], [2])
            if Wb >> y & 1:
                lhs += eP_del(r, earr, [y], [0])
            if (Wa & Wb) >> y & 1:
                lhs += eP_del(r, earr, [y], [])
        n_id2 += 1
        if lhs != 12 * r["cc"]:
            n_bad2 += 1
    print("   identity (M) mirror at b,c-twin C1 windows: %d/%d exact" % (n_id2 - n_bad2, n_id2))


# ---------------------------------------------------------------- S5
def S5(R):
    print("S5 R-EXIT-DELTA global face")
    viol, anyd = [], []
    for r in R:
        M = Counter(r["fp"])
        un = {t: v for t, v in M.items() if W.DELTA(*t) and M.get((t[1], t[0], t[2]), 0) != v}
        if un and sum(W.DELTA(*t) * v for t, v in un.items()) != 0:
            viol.append((r["C"], W.cls_of(r["Us"]), un))
        d = {t: v for t, v in M.items() if W.DELTA(*t)}
        if d:
            anyd.append((r["C"], W.cls_of(r["Us"]), swapinv(r), d))
    print("   windows with unpaired DELTA carrier of nonzero net mass: %d  %s" % (len(viol), viol[:6]))
    print("   windows with ANY DELTA carrier: %d  %s" % (len(anyd), anyd[:6]))
    print("   DELTA==0 on support: %d/%d" % (sum(1 for r in R if not any(W.DELTA(*t) for t in set(r["fp"]))), len(R)))
    cls = Counter(W.cls_of(r["Us"]) for r in R if not any(W.DELTA(*t) for t in set(r["fp"])))
    print("   by class: %s" % dict(sorted(cls.items())))
    print("   coverage (swapinv OR DELTA==0 on support): %d/%d"
          % (sum(1 for r in R if swapinv(r) or not any(W.DELTA(*t) for t in set(r["fp"]))), len(R)))


def S6(R):
    print("S6 mass identity (M') in the Min(C)&A form + the front-placement bound (all legs)")
    n_id = n_bad = n_bd = 0
    for r in R:
        if not twin_ac(r):
            continue
        earr = r.get("earr")
        if earr is None:
            earr, _, _ = w18.dp_all(r["rows"])
            r["earr"] = earr
        s = shape_of(r)
        mc = s["mc"]
        Sa = sum(r["eC"][r["full"] ^ (1 << y)] for y in s["inA"])
        Sb = sum(r["eC"][r["full"] ^ (1 << y)] for y in s["inB"])
        Sc = sum(r["eC"][r["full"] ^ (1 << y)] for y in s["inCp"])
        lhs = 0
        for y in mc:
            if (s["A"] >> y) & 1:                      # Min(C)&A:  e(a,y) + e(c,y) + e(y)
                lhs += (eP_del(r, earr, [y], [0]) + eP_del(r, earr, [y], [2])
                        + eP_del(r, earr, [y], []))
            if (r["W"][0] >> y) & 1:                   # Min(C)&W(=Wa=Wc): e(b,y)
                lhs += eP_del(r, earr, [y], [1])
        n_id += 1
        if lhs != 12 * r["cc"]:
            n_bad += 1
            if n_bad <= 4:
                print("   (M') FAIL C=%d cls=%s lhs=%d 12c=%d" % (r["C"], W.cls_of(r["Us"]), lhs, 12 * r["cc"]))
        if 6 * Sa + Sb <= 6 * r["cc"]:
            n_bd += 1
    print("   (M') identity: %d/%d exact, %d failures" % (n_id - n_bad, n_id, n_bad))
    print("   front-placement bound 6Sa + Sb <= 6c (a,c-twin C1): %d/%d" % (n_bd, n_id))
    n2 = b2 = 0
    for r in R:
        if not twin_bc(r) or twin_ac(r):
            continue
        earr = r.get("earr")
        if earr is None:
            earr, _, _ = w18.dp_all(r["rows"])
            r["earr"] = earr
        s = shape_of(r)
        lhs = 0
        for y in s["mc"]:
            if (s["A"] >> y) & 1:
                lhs += (eP_del(r, earr, [y], [1]) + eP_del(r, earr, [y], [2])
                        + eP_del(r, earr, [y], []))
            if (r["W"][1] >> y) & 1:
                lhs += eP_del(r, earr, [y], [0])
        n2 += 1
        if lhs != 12 * r["cc"]:
            b2 += 1
    print("   (M') mirror at b,c-twin C1 windows: %d/%d exact" % (n2 - b2, n2))


FACES = dict(S0=S0, S1=S1, S2=S2, S3=S3, S4=S4, S5=S5, S6=S6)


def main():
    face = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    R = W.recs()
    print("windows %d loaded in %.1fs" % (len(R), time.time() - t0))
    for k in sorted(FACES):
        if face in (k, "all"):
            FACES[k](R)
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
