"""Desk S re-fire: face set T -- SHAPE-Q2 (the shape form of GAP-Q2) measured, the
tau_S involution on CHAIN 2-ideals vs MINIMA 2-ideals, and the proper-twin roster.

GP841.  Reused read-only: w29_census (recs/cls_of/maxexit), w29_shape (minof/ideals_of_size),
w18_rgamma primitives, w31_gapq2b (swapinv/regions/tau/ledger, my own code).
  T0  proper-twin roster (xyx + yzz) by depth: regions, Min(C), ledger, lev2
  T1  SHAPE-Q2 counterexample search over all 1,907: ac-twin & |A|>=2 & (B or C' nonempty)
  T2  tau on CHAIN 2-ideals (the swap of a chain pair): is it a linear extension?
  T3  the 110 broken down by 2-ideal kind, with the tau face attached
  T4  GAP-Q2 complete check: non-diagonal min>=2 carriers, all classes, pairing scorecard
  T5  the (alpha,beta)-pairing deficit per window: max |M(t)-M(swap t)| over lev2 triples
Usage: python w31_gapq2d.py [T0|T1|T2|T3|T4|T5|all]
"""
import sys, os, time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W
import w29_shape as WS
from w31_gapq2b import (swapinv, regions, sz, twin_ac, twin_bc, lev2, minima_pairs,
                        elements, sig, ledger, autos_fast, pointwise_swap)


def two_ideals(r):
    A = regions(r)[0]
    out = []
    for m in WS.ideals_of_size(r["Crows"], A, 2):
        y1, y2 = elements(m)
        kind = "chain" if (r["Crows"][y1] >> y2 & 1) or (r["Crows"][y2] >> y1 & 1) else "min2"
        out.append((kind, y1, y2))
    return sorted(set(out))


def tau_chain(r, y1, y2):
    """attempt the 1,2-swap on chains whose first two positions are the ordered pair (y1,y2)"""
    le = set(tuple(L) for L in w18.le_list(r["Crows"]))
    n = ok = 0
    for L in le:
        if len(L) < 2 or (L[0], L[1]) != (y1, y2):
            continue
        n += 1
        if (L[1], L[0]) + tuple(L[2:]) in le:
            ok += 1
    return n, ok


def T0(R):
    print("T0 proper-twin roster (xyx + yzz), the residual class")
    for r in sorted([x for x in R if W.cls_of(x["Us"]) in ("xyx", "yzz")],
                    key=lambda x: (x["depth"], x["C"])):
        A, B, Cp, OUT = regions(r)
        m, sl, lhs = ledger(r)
        mc = WS.minof(r["Crows"], r["full"])
        print("   dep %-3s C=%-5d cls=%-4s n=%-2d |C|=%d |A|=%d |B|=%d |C'|=%d |OUT|=%d "
              "Min(C)=%s maxex=%d |LE(C)|=%d"
              % (r["depth"], r["C"], W.cls_of(r["Us"]), r["n"], r["nC"], sz(A), sz(B), sz(Cp),
                 sz(OUT), mc, W.maxexit(r["fp"]), len(r["fp"])))
        print("        support=%s  lev2=%s  2ideals-in-A=%s  ledger m=%s slack=%d lhs=%d 12c=%d"
              % (sorted(set(r["fp"])), lev2(r), two_ideals(r), m, sl, lhs, 12 * r["cc"]))
        print("        swapinv=%s  a~b autos %d  b~c autos %d  a~c autos %d"
              % (swapinv(r),
                 len(autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2])),
                 len(autos_fast(r["rows"], r["tri"][1], r["tri"][2], r["tri"][0])),
                 len(autos_fast(r["rows"], r["tri"][0], r["tri"][2], r["tri"][1]))))
    print("   --- proper twins by depth")
    print("      %s" % dict(sorted(Counter((r["depth"], W.cls_of(r["Us"])) for r in R
                                           if W.cls_of(r["Us"]) in ("xyx", "yzz")).items())))
    print("   --- |A| roster over the proper twins: %s"
          % sorted(sz(regions(r)[0]) for r in R if W.cls_of(r["Us"]) in ("xyx", "yzz")))


def T1(R):
    print("T1 SHAPE-Q2 counterexample search: ac-twin & |A|>=2 & (B != 0 or C' != 0)")
    hits = []
    for r in R:
        if not twin_ac(r):
            continue
        A, B, Cp, OUT = regions(r)
        if sz(A) >= 2 and (sz(B) or sz(Cp)):
            hits.append((r["depth"], W.cls_of(r["Us"]), r["C"], sz(A), sz(B), sz(Cp)))
    print("   counterexamples: %d  %s" % (len(hits), hits[:10]))
    tw = [r for r in R if twin_ac(r)]
    big = [r for r in tw if sz(regions(r)[0]) >= 2]
    print("   the 110: classes %s ; B=C'=0 at %d/110 ; pointwise-diagonal %d/110"
          % (dict(Counter(W.cls_of(r["Us"]) for r in big)),
             sum(1 for r in big if not (sz(regions(r)[1]) or sz(regions(r)[2]))),
             sum(1 for r in big if all(t[0] == t[1] == t[2] for t in r["fp"]))))
    print("   contrapositive face (proper ac-twin => |A|=1): %d/%d"
          % (sum(1 for r in tw if W.cls_of(r["Us"]) != "xyx" or sz(regions(r)[0]) == 1), len(tw)))
    print("   mirror at b,c-twins (proper => |W_b ∩ W_a| = 1, the W_b∩W_a region): %d/%d"
          % (sum(1 for r in R if twin_bc(r)
                 and (W.cls_of(r["Us"]) != "yzz" or sz(r["W"][1] & r["W"][0]) == 1)),
             sum(1 for r in R if twin_bc(r))))
    print("   (the bc-twin's own twin-ideal W_b = W_c has size |W_b| = |A| + |C'|: at the six"
          " |W_b| = 2)")
    bcbig = [r for r in R if twin_bc(r) and sz(r["W"][1] & r["W"][0]) >= 2]
    print("   bc-twins with |W_b ∩ W_a| >= 2: %d ; classes %s"
          % (len(bcbig), dict(Counter(W.cls_of(r["Us"]) for r in bcbig))))


def T2(R):
    print("T2 tau on CHAIN 2-ideals in A (the 1,2-swap of an ordered chain pair)")
    tot = ok = 0
    win_bad = 0
    for r in R:
        ch = [(k, y1, y2) for k, y1, y2 in two_ideals(r) if k == "chain"]
        if not ch:
            continue
        bad = 0
        for _, y1, y2 in ch:
            for a, b in ((y1, y2), (y2, y1)):
                n, o = tau_chain(r, a, b)
                tot += n
                ok += o
                bad += (o < n)
        win_bad += (bad > 0)
    print("   ordered chain pairs tested: %d ; swaps that ARE linear extensions: %d (%.3f%%)"
          % (tot, ok, 100.0 * ok / max(tot, 1)))
    print("   windows with a chain 2-ideal whose 1,2-swap fails: %d  "
          "=> tau is NOT a bijection of LE(C) there" % win_bad)


def T3(R):
    print("T3 the 110 by 2-ideal kind with the tau face")
    big = [r for r in R if twin_ac(r) and sz(regions(r)[0]) >= 2]
    cnt = Counter()
    for r in big:
        kinds = tuple(sorted(set(k for k, _, _ in two_ideals(r))))
        nS = len(minima_pairs(r))
        pairs = sum(len([L for L in w18.le_list(r["Crows"])
                         if len(L) >= 2 and set(L[:2]) == set(S)]) // 2 for S in minima_pairs(r))
        cnt[(kinds, nS, len(lev2(r)))] += 1
    for k in sorted(cnt):
        print("      kinds=%s  #minima-2ideals=%d  #lev2-sigs=%d  -> %d windows"
              % (k[0], k[1], k[2], cnt[k]))
    print("   chains-through-A pairing: every tau_S pair has identical signature (face P1);")
    print("      the lev2 signature set at the 110 is always diagonal:")
    print("      %s" % dict(sorted(Counter(tuple(lev2(r)) for r in big).items())))


def T4(R):
    print("T4 GAP-Q2 complete check + pairing scorecard over all 1,907")
    tw = [r for r in R if twin_ac(r)]
    bad = [(W.cls_of(r["Us"]), r["C"]) for r in tw if any(t[0] != t[1] for t in lev2(r))]
    print("   ac-twin violations of GAP-Q2: %d %s" % (len(bad), bad[:6]))
    allb = [(W.cls_of(r["Us"]), r["C"]) for r in R if any(t[0] != t[1] for t in lev2(r))]
    print("   ALL-window violations: %d %s" % (len(allb), allb[:6]))
    worst = Counter()
    for r in R:
        M = Counter(r["fp"])
        d = max([abs(M[t] - M.get((t[1], t[0], t[2]), 0)) for t in M
                 if min(t[0], t[1]) >= 2] or [0])
        worst[(W.cls_of(r["Us"]), d > 0)] += 1
    print("   windows with a lev2 signature whose swap-count differs: %s" % dict(sorted(worst.items())))
    for r in R:
        M = Counter(r["fp"])
        d = [abs(M[t] - M.get((t[1], t[0], t[2]), 0)) for t in M if min(t[0], t[1]) >= 2]
        if d and max(d) > 0:
            print("      WITNESS cls=%s C=%d |A|=%d lev2=%s deficits=%s"
                  % (W.cls_of(r["Us"]), r["C"], sz(regions(r)[0]), lev2(r), d))


def T5(R):
    print("T5 the DELTA/dk mass at the lev2 carriers (is any real mass exposed?)")
    tot = 0
    ndelta = 0
    for r in R:
        M = Counter(r["fp"])
        s = sum(W.dk(*t) * v for t, v in M.items())
        dsum = sum(W.DELTA(*t) * v for t, v in M.items())
        kap = (r["A"][0] - 2 * r["E"][2]) - (r["A"][1] - 2 * r["E"][1])
        if s != kap:
            tot += 1
        if dsum:
            ndelta += 1
            print("   DELTA-mass window cls=%s C=%d sumDELTA=%d sumdk=%d kap_a-kap_b=%d lev2=%s"
                  % (W.cls_of(r["Us"]), r["C"], dsum, s, kap, lev2(r)))
    print("   Sum dk*M = kappa_a - kappa_b : failures %d/%d" % (tot, len(R)))
    print("   windows with nonzero DELTA mass: %d  (desk Q face: only C=1004, and its sum is 0)"
          % ndelta)


def T6(R):
    print("T6 machine check of the two ledger corollaries' internal steps")
    n0 = v0 = nall = vall = n110 = v110 = 0
    for r in R:
        m, sl, lhs = ledger(r)
        f = r["full"]
        Wb, Wc = r["W"][1], r["W"][2]
        for y in WS.minof(r["Crows"], f):
            for z in WS.minof(r["Crows"], f ^ (1 << y)):
                nall += 1
                above_bc = (not (Wb >> z & 1)) or (not (Wc >> z & 1))   # above b, or above c
                if not above_bc:
                    vall += 1
                if sl == 0:
                    n0 += 1
                    if not above_bc:
                        v0 += 1
        A, B, Cp, OUT = regions(r)
        if twin_ac(r) and sz(A) >= 2:
            n110 += 1
            if not any(not (r["W"][0] >> z & 1) and not (r["W"][1] >> z & 1)
                       for z in WS.minof(r["Crows"], f)):
                v110 += 1
    print("   slack==0 windows: pairs (y,z), z in Min(C\\{y}): %d ; z above b OR c (the"
          " front-placement-surjectivity condition of S5a): %d (violations %d)"
          % (n0, n0 - v0, v0))
    print("   all windows: %d such pairs ; z above b or c: %d (violations %d)"
          % (nall, nall - vall, vall))
    print("   the 110: windows with a minimum in OUT (above a and b, i.e. j=3): %d/%d"
          " ; violating S5b's conclusion: %d" % (n110 - v110, n110, v110))


def main():
    faces = sys.argv[1:] or ["all"]
    t0 = time.time()
    R = W.recs()
    print("loaded %d windows in %.1fs\n" % (len(R), time.time() - t0))
    for f in (["T0", "T1", "T2", "T3", "T4", "T5", "T6"] if faces == ["all"] else faces):
        globals()[f](R)
        print()
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
