"""Desk S re-fire: face P5x -- AUT-3 mechanism, per depth, and the cross-check of my
own pruned automorphism search (w31_gapq2b.autos_fast) against w20_c1.autos.

GP841.  Reused read-only: w29_census.recs, w20_c1.autos (cross-check only).
  Q0  autos_fast vs w20_c1.autos on the six + 8 of the 110 + 4 xyz  (roster equality)
  Q1  per-depth sweep: automorphic(a~b,fix c) / a one inducing the pointwise fp-swap /
      swapinv(fp)  -- desk K's 398/398 face at |P|<=9, the new depth-10 face
  Q2  the automorphic roster of the 110 and of the six ; non-automorphic roster
Usage: python w31_gapq2c.py [Q0|Q1|Q2|all]
"""
import sys, os, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w29_census as W
import w20_c1 as C1
from w31_gapq2b import (swapinv, regions, sz, twin_ac, autos_fast, pointwise_swap, sig,
                        lev2, minima_pairs)


def P(R):
    return R


def Q0(R):
    print("Q0 autos_fast vs w20_c1.autos (cross-check of my pruned search)")
    probes = ([r for r in R if not swapinv(r)]
              + [r for r in R if twin_ac(r) and sz(regions(r)[0]) >= 2][:8]
              + [r for r in R if W.cls_of(r["Us"]) == "xyz"][:4])
    bad = 0
    for r in probes:
        a, b, c = r["tri"]
        mine = sorted(autos_fast(r["rows"], a, b, c))
        theirs = sorted(C1.autos(r["rows"], r["C"], a, b, c))
        if mine != theirs:
            bad += 1
            print("   MISMATCH cls=%s C=%d n=%d: mine %d theirs %d"
                  % (W.cls_of(r["Us"]), r["C"], r["n"], len(mine), len(theirs)))
    print("   probes %d  roster mismatches %d" % (len(probes), bad))


def sweep(R, tag):
    na = ngood = nswap = 0
    nonauto = []
    for r in R:
        a, b, c = r["tri"]
        autos = autos_fast(r["rows"], a, b, c)
        good = any(pointwise_swap(r, pi) for pi in autos)
        na += bool(autos)
        ngood += bool(good)
        nswap += swapinv(r)
        if not autos:
            nonauto.append((W.cls_of(r["Us"]), r["C"]))
    print("   %-10s windows %-5d automorphic %-5d pointwise-fp-swap %-5d swapinv(fp) %-5d"
          % (tag, len(R), na, ngood, nswap))
    print("              non-automorphic roster %s" % sorted(nonauto))
    return na, ngood, nswap


def Q1(R):
    print("Q1 per-depth AUT-3 face (own search)")
    for d in ("8", "9", "10"):
        sweep([r for r in R if r["depth"] == d], "depth " + d)
    sweep(R, "ALL")
    print("   --- twins only")
    for d in ("8", "9", "10"):
        sweep([r for r in R if r["depth"] == d and twin_ac(r)], "twin " + d)
    print("   --- the 110 (ac-twin |A|>=2) and the 133 (|A|>=2)")
    sweep([r for r in R if twin_ac(r) and sz(regions(r)[0]) >= 2], "the 110")
    sweep([r for r in R if sz(regions(r)[0]) >= 2], "the 133")
    print("   --- proper twins (xyx + yzz)")
    sweep([r for r in R if W.cls_of(r["Us"]) in ("xyx", "yzz")], "proper")


def Q2(R):
    print("Q2 automorphism counts at the 110 and the six")
    big = [r for r in R if twin_ac(r) and sz(regions(r)[0]) >= 2]
    cnt = Counter()
    for r in big:
        autos = autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2])
        good = sum(1 for pi in autos if pointwise_swap(r, pi))
        cnt[(len(autos), bool(good))] += 1
    print("   (#a~b autos, some inducing pointwise fp-swap) -> windows: %s"
          % dict(sorted(cnt.items())))
    print("   the 110 with ZERO a~b automorphism: %d"
          % sum(1 for r in big
                if not autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2])))
    for r in sorted([x for x in R if not swapinv(x)], key=lambda x: x["C"]):
        autos = autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2])
        print("   six C=%-5d cls=%-4s |A|=%d a~b autos %d  b~c autos %d  a~c autos %s"
              % (r["C"], W.cls_of(r["Us"]), sz(regions(r)[0]),
                 len(autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2])),
                 len(autos_fast(r["rows"], r["tri"][1], r["tri"][2], r["tri"][0])),
                 len(autos_fast(r["rows"], r["tri"][0], r["tri"][2], r["tri"][1]))))


def Q3(R):
    print("Q3 validation against the dump fields auto/nauto/pointwise/swap (desk K's own)")
    import json
    bad = Counter()
    n = 0
    for p in ("w20-c1-dump-9.jsonl", "w20-c1-dump-10.jsonl"):
        for line in open(os.path.join(HERE, p)):
            d = json.loads(line)
            r = [x for x in R if x["rows"] == tuple(d["rows"]) and x["C"] == d["C"]
                 and tuple(x["tri"]) == tuple(d["tri"])][0]
            autos = autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2])
            good = any(pointwise_swap(r, pi) for pi in autos)
            n += 1
            if bool(autos) != bool(d["auto"]):
                bad["auto"] += 1
            if len(autos) != d["nauto"]:
                bad["nauto"] += 1
            if good != bool(d["pointwise"]):
                bad["pointwise"] += 1
            if swapinv(r) != bool(d["swap"]):
                bad["swap"] += 1
    print("   dump records checked %d  field mismatches %s" % (n, dict(bad)))
    pw = [r for r in R if any(pointwise_swap(r, pi) for pi in
          autos_fast(r["rows"], r["tri"][0], r["tri"][1], r["tri"][2]))]
    print("   my face: automorphic-and-pointwise %d/%d ; roster of windows with NO such"
          " automorphism: %s" % (len(pw), len(R),
                                 sorted((W.cls_of(r["Us"]), r["C"]) for r in R
                                       if not autos_fast(r["rows"], r["tri"][0],
                                                         r["tri"][1], r["tri"][2]))))


def main():
    faces = sys.argv[1:] or ["all"]
    t0 = time.time()
    R = W.recs()
    print("loaded %d windows in %.1fs\n" % (len(R), time.time() - t0))
    for f in (["Q0", "Q1", "Q2", "Q3"] if faces == ["all"] else faces):
        globals()[f](R)
        print()
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
