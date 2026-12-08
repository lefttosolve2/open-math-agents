"""Desk S (20261208) -- GAP-Q2 attack: |A| = 1 at non-swap-invariant C1 a,c-twin windows.

GP841.  Every number printed by THIS rig.  Window builder / functionals reused READ-ONLY
from the surviving files (w29_census.py: build/recs/minimals/cls_of/DELTA; w29_shape.py:
minof/ideals_of_size); w18_rgamma.py primitives read-only.  No ledger, no git.

FACES
  G0  census rebuild + validation (1,907 windows; the six; the 110; |A|>=2 roster)
  G1  joint table: class x swap-invariant x |A|  (all 1,907)
  G2  the 110 |A|>=2 ac-twins: fp-multiset swap-invariance, support, 2-ideal structure
      in A (two-minima antichain vs chain), level>=2 part
  G3  mechanism refutation: the first-two-position chain swap is not a bijection on LE(C);
      measured on every window where A holds a two-minima ideal
  G4  GAP-Q2 complete check + the proper-twin rigidity table (the five + yzz mirror)
  G5  level-2 residue: triples with min(alpha,beta) >= 2 at the 110 and at the six
  G6  Lemma S-B machine face: B perp C'; Min(B) predecessors in A; synthetic proper-twin
      witnesses for the (|A|>=2 => non-diagonal level>=2 triple) construction
  G7  the level-1 3:2 face at the six (M(1,2,1) : M(2,1,2))
  G8  the equivalence legs, each counted
Usage: python w31_gapq2.py [G0|G1|...|all]
"""
import sys, os, json, time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W
import w29_shape as WS

minof = WS.minof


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


def two_ideals(Crows, A):
    """all 2-element ideals of C inside A (masks DEDUPED), classified:
       'min2' = two minima (antichain), 'chain' = y1 < y2 with down(y2) = {y1,y2}."""
    seen, out = set(), []
    for m in WS.ideals_of_size(Crows, A, 2):
        if m in seen:
            continue
        seen.add(m)
        y1, y2 = elements(m)
        if Crows[y1] & (1 << y2) or Crows[y2] & (1 << y1):
            out.append(("chain", y1, y2))
        else:
            out.append(("min2", y1, y2))
    return out


def shape(r):
    A, B, Cp, OUT = regions(r)
    return dict(A=A, B=B, Cp=Cp, OUT=OUT, szA=len(elements(A)), szB=len(elements(B)),
                szC=len(elements(Cp)), szO=len(elements(OUT)),
                two=two_ideals(r["Crows"], A), mc=minof(r["Crows"], r["full"]))


def twin_ac(r):
    return r["Us"][0] == r["Us"][2]


def proper_twin(r):
    return W.cls_of(r["Us"]) in ("xyx", "yzz")


def lev2(r):
    return sorted(set(t for t in r["fp"] if min(t[0], t[1]) >= 2))


# ------------------------------------------------------------------ G0
def G0(R):
    print("G0 census rebuild + validation")
    print("   windows %d  |LE(C)| sum %d  by depth %s"
          % (len(R), sum(len(r["fp"]) for r in R),
             dict(sorted(Counter(r["depth"] for r in R).items()))))
    print("   by class %s" % dict(sorted(Counter(W.cls_of(r["Us"]) for r in R).items())))
    print("   by class x depth %s"
          % dict(sorted(Counter((W.cls_of(r["Us"]), r["depth"]) for r in R).items())))
    six = [r for r in R if not swapinv(r)]
    print("   non-swap-invariant: %d  %s"
          % (len(six), sorted((W.cls_of(r["Us"]), r["C"]) for r in six)))
    print("   non-swap-invariant classes %s ; proper-twin windows %d %s"
          % (dict(Counter(W.cls_of(r["Us"]) for r in six)),
             sum(1 for r in R if proper_twin(r)),
             dict(Counter(W.cls_of(r["Us"]) for r in R if proper_twin(r)))))
    tw = [r for r in R if twin_ac(r)]
    print("   ac-twin %d %s ; ac-twin with |A|>=2 %d ; |A|>=2 overall %d"
          % (len(tw), dict(Counter(W.cls_of(r["Us"]) for r in tw)),
             sum(1 for r in tw if shape(r)["szA"] >= 2),
             sum(1 for r in R if shape(r)["szA"] >= 2)))
    print("   ac-twins realizing min(alpha,beta)>=2: %d ; with a NON-diagonal such triple: %d"
          % (sum(1 for r in tw if lev2(r)),
             sum(1 for r in tw if any(t[0] != t[1] for t in lev2(r)))))
    return six, tw


# ------------------------------------------------------------------ G1
def G1(R):
    print("G1 joint table: class x swap-invariant x |A|   [all %d windows]" % len(R))
    tab = Counter((W.cls_of(r["Us"]), swapinv(r), min(shape(r)["szA"], 3)) for r in R)
    print("   %-4s %-6s %-6s %s" % ("cls", "swapinv", "|A|", "windows"))
    for k in sorted(tab):
        print("   %-4s %-6s %-6s %d" % (k[0], k[1], ("%d+" % k[2]) if k[2] == 3 else k[2], tab[k]))
    print("   --- non-swap-invariant x class x |A|: %s"
          % dict(sorted(Counter((W.cls_of(r["Us"]), shape(r)["szA"])
                                for r in R if not swapinv(r)).items())))
    print("   --- |A|>=2 x class x swapinv: %s"
          % dict(sorted(Counter((W.cls_of(r["Us"]), swapinv(r))
                                for r in R if shape(r)["szA"] >= 2).items())))
    print("   --- |A|>=2 windows by class: %s"
          % dict(sorted(Counter(W.cls_of(r["Us"]) for r in R if shape(r)["szA"] >= 2).items())))


# ------------------------------------------------------------------ G2
def G2(R):
    print("G2 the 110 |A|>=2 ac-twin windows")
    tw = [r for r in R if twin_ac(r) and shape(r)["szA"] >= 2]
    print("   count %d  swapinv %s  classes %s"
          % (len(tw), dict(Counter(swapinv(r) for r in tw)),
             dict(Counter(W.cls_of(r["Us"]) for r in tw))))
    print("   2-ideal-in-A kinds (set per window): %s"
          % dict(Counter(tuple(sorted(set(k for k, _, _ in shape(r)["two"]))) for r in tw)))
    print("   (#2ideals, all-min2, #level>=2 sigs, #non-diag level>=2 sigs) -> windows")
    cnt = Counter()
    for r in tw:
        s = shape(r)
        cnt[(len(s["two"]), all(k == "min2" for k, _, _ in s["two"]), len(lev2(r)),
             len([t for t in lev2(r) if t[0] != t[1]]))] += 1
    for k in sorted(cnt):
        print("      %s -> %d" % (k, cnt[k]))
    print("   all realized triples diagonal (alpha=beta=gamma): %d/%d"
          % (sum(1 for r in tw if all(t[0] == t[1] == t[2] for t in r["fp"])), len(tw)))
    print("   full multiset swap-invariant: %d/%d" % (sum(1 for r in tw if swapinv(r)), len(tw)))
    print("   |B| = 0 at %d/%d ; |A| distribution %s"
          % (sum(1 for r in tw if shape(r)["szB"] == 0), len(tw),
             dict(sorted(Counter(shape(r)["szA"] for r in tw).items()))))
    print("   |C| distribution %s ; |LE(C)| range %d..%d"
          % (dict(sorted(Counter(r["nC"] for r in tw).items())),
             min(len(r["fp"]) for r in tw), max(len(r["fp"]) for r in tw)))


# ------------------------------------------------------------------ G3
def G3(R):
    print("G3 mechanism refutation: first-two-position chain swap on LE(C)")
    nm2 = [r for r in R if any(k == "min2" for k, _, _ in shape(r)["two"])]
    nch = [r for r in R if shape(r)["two"] and all(k == "chain" for k, _, _ in shape(r)["two"])]
    mixed = [r for r in nm2 if any(k == "chain" for k, _, _ in shape(r)["two"])]
    print("   windows with a two-minima 2-ideal in A: %d ; only chain 2-ideals: %d ; mixed: %d"
          % (len(nm2), len(nch), len(mixed)))
    tw110 = [r for r in R if twin_ac(r) and shape(r)["szA"] >= 2]
    print("   among the 110: two-minima %d ; only-chain %d ; mixed %d"
          % (sum(1 for r in tw110 if any(k == "min2" for k, _, _ in shape(r)["two"])),
             sum(1 for r in tw110 if shape(r)["two"] and all(k == "chain" for k, _, _ in shape(r)["two"])),
             sum(1 for r in tw110 if any(k == "min2" for k, _, _ in shape(r)["two"])
                 and any(k == "chain" for k, _, _ in shape(r)["two"]))))
    ok2 = fail2 = ok3 = fail3 = 0
    wit = []
    for r in nm2:
        M = Counter(r["fp"])
        bad2 = [t for t in M if min(t[0], t[1]) >= 2 and M.get((t[1], t[0], t[2]), 0) != M[t]]
        bad3 = [t for t in M if min(t[0], t[1]) >= 3 and M.get((t[1], t[0], t[2]), 0) != M[t]]
        if bad2:
            fail2 += 1
            if len(wit) < 4:
                wit.append((r, sorted(bad2)[:3]))
        else:
            ok2 += 1
        if bad3:
            fail3 += 1
        else:
            ok3 += 1
    print("   of those %d windows:" % (ok2 + fail2))
    print("      multiset (alpha,beta)-symmetric on min>=2 : %d/%d (failures %d)"
          % (ok2, ok2 + fail2, fail2))
    print("      multiset (alpha,beta)-symmetric on min>=3 : %d/%d (failures %d)"
          % (ok3, ok3 + fail3, fail3))
    for r, bad in wit:
        M = Counter(r["fp"])
        print("      WITNESS cls=%s C=%d |A|=%d  t=%s M(t)=%d M(swap t)=%d  support=%s"
              % (W.cls_of(r["Us"]), r["C"], shape(r)["szA"], bad[0], M[bad[0]],
                 M.get((bad[0][1], bad[0][0], bad[0][2]), 0), sorted(M)))
    closed = 0
    for r in R:
        le = set(tuple(x) for x in w18.le_list(r["Crows"]))
        if all((L[1], L[0]) + tuple(L[2:]) in le for L in le):
            closed += 1
    print("   windows whose LE(C) is closed under swapping positions 1,2: %d/%d"
          % (closed, len(R)))


# ------------------------------------------------------------------ G4
def G4(R):
    print("G4 GAP-Q2 complete check + proper-twin rigidity")
    tw = [r for r in R if twin_ac(r)]
    bad = [(W.cls_of(r["Us"]), r["C"]) for r in tw if any(t[0] != t[1] for t in lev2(r))]
    print("   GAP-Q2 over all %d ac-twin windows: violations %d %s" % (len(tw), len(bad), bad[:5]))
    print("   GAP-Q2 over all %d windows: violations %d"
          % (len(R), sum(1 for r in R if any(t[0] != t[1] for t in lev2(r)))))
    print("   proper ac-twins (xyx): |A|=1 at %d/%d ; b,c-twin mirror (yzz): %d/%d"
          % (sum(1 for r in R if W.cls_of(r["Us"]) == "xyx" and shape(r)["szA"] == 1),
             sum(1 for r in R if W.cls_of(r["Us"]) == "xyx"),
             sum(1 for r in R if W.cls_of(r["Us"]) == "yzz" and shape(r)["szA"] == 1),
             sum(1 for r in R if W.cls_of(r["Us"]) == "yzz")))
    print("   proper twins with |A|>=2: %d"
          % sum(1 for r in R if proper_twin(r) and shape(r)["szA"] >= 2))
    print("   --- rigidity table of the six")
    for r in sorted([r for r in R if proper_twin(r)], key=lambda r: (W.cls_of(r["Us"]), -r["C"])):
        s, M = shape(r), Counter(r["fp"])
        print("   %-4s C=%-4d n=%d |C|=%d |A|=%d |B|=%d |C'|=%d |OUT|=%d |Min(C)|=%d maxex=%d |LE(C)|=%d"
              % (W.cls_of(r["Us"]), r["C"], r["n"], r["nC"], s["szA"], s["szB"], s["szC"],
                 s["szO"], len(s["mc"]), W.maxexit(r["fp"]), len(r["fp"])))
        print("        support=%s  M roster=%s" % (sorted(M), dict(sorted(M.items()))))
        print("        e=%d A=%s E=%s c=%d  A-elems=%s B=%s C'=%s"
              % (r["e"], r["A"], r["E"], r["cc"],
                 elements(s["A"]), elements(s["B"]), elements(s["Cp"])))


# ------------------------------------------------------------------ G5
def G5(R):
    print("G5 level-2 residue (triples with min(alpha,beta) >= 2)")
    tw = [r for r in R if twin_ac(r)]
    c110 = [r for r in tw if shape(r)["szA"] >= 2]
    print("   the 110: level>=2 signature sets -> windows: %s"
          % dict(Counter(tuple(lev2(r)) for r in c110)))
    print("   the 110: max exit %s ; diagonal triples only: %d/%d"
          % (dict(sorted(Counter(W.maxexit(r["fp"]) for r in c110).items())),
             sum(1 for r in c110 if all(t[0] == t[1] for t in r["fp"])), len(c110)))
    six = [r for r in R if not swapinv(r)]
    print("   the six: level>=2 signature sets: %s" % {r["C"]: lev2(r) for r in six})
    print("   ac-twins with |A|=1 realizing min(alpha,beta)>=2: %d (L-Q2 face)"
          % sum(1 for r in tw if shape(r)["szA"] == 1 and lev2(r)))


# ------------------------------------------------------------------ G6
SYNTH = [
    # (name, rows, tri, Cmask).  a=0,b=1,c=2 ; C={3,4,5,6} ; 5 above a,c ; 6 above b
    ("synth-1", (0, 0, 0, 0, 0, 0b101, 0b10), (0, 1, 2), 0b1111000),
    # same plus 7 above 5 and 6 (goes to OUT)
    ("synth-2", (0, 0, 0, 0, 0, 0b101, 0b10, 0b1100000), (0, 1, 2), 0b11111000),
    # chain 2-ideal in A: 3 < 4 in C, 5 above a,c ; 6 above b
    ("synth-3", (0, 0, 0, 0, 0b1000, 0b101, 0b10), (0, 1, 2), 0b1111000),
]


def G6(R):
    print("G6 Lemma S-B machine face")
    viol = tot = 0
    for r in R:
        s = shape(r)
        for b in elements(s["B"]):
            for c in elements(s["Cp"]):
                tot += 1
                if (r["Crows"][b] >> c & 1) or (r["Crows"][c] >> b & 1):
                    viol += 1
    print("   B perp C' (no comparability over all pairs): %d pairs, violations %d" % (tot, viol))
    viol2 = tot2 = 0
    for r in R:
        s = shape(r)
        if not s["B"]:
            continue
        for y in minof(r["Crows"], s["B"]):
            tot2 += 1
            if r["Crows"][y] & ~s["A"]:
                viol2 += 1
    print("   y in Min(B) with a predecessor outside A: %d/%d" % (viol2, tot2))
    print("   the 110 have B = empty at %d/%d"
          % (sum(1 for r in R if twin_ac(r) and shape(r)["szA"] >= 2 and shape(r)["szB"] == 0),
             sum(1 for r in R if twin_ac(r) and shape(r)["szA"] >= 2)))
    print("   synthetic proper-twin witnesses (arbitrary windows, NOT C1):")
    for name, rows, tri, Cmask in SYNTH:
        w = W.build(tuple(rows), Cmask, tuple(tri))
        s, M = shape(w), Counter(w["fp"])
        nd = sorted(t for t in M if min(t[0], t[1]) >= 2 and t[0] != t[1])
        isC1 = (w["e"] == 2 * sum(w["E"]) + 12 * w["cc"]) and \
               (w["A"][0] - 2 * w["E"][2] == w["A"][1] - 2 * w["E"][1] == w["A"][2] - 2 * w["E"][0])
        print("      %-8s cls=%-4s |C|=%d |A|=%d |B|=%d |C'|=%d |OUT|=%d C1=%s |LE(C)|=%d"
              % (name, W.cls_of(w["Us"]), w["nC"], s["szA"], s["szB"], s["szC"], s["szO"],
                 isC1, len(w["fp"])))
        print("         non-diagonal level>=2 triples: %s" % nd[:6])
        if s["szB"]:
            mb = minof(w["Crows"], s["B"])
            print("         Min(B)=%s (preds %s) ; constructed triple beta=|A|=%d, alpha>|A|"
                  % (mb, [bin(w["Crows"][y]) for y in mb], s["szA"]))


# ------------------------------------------------------------------ G7
def G7(R):
    print("G7 the level-1 3:2 face at the six")
    for r in sorted([r for r in R if not swapinv(r)], key=lambda r: r["C"]):
        M = Counter(r["fp"])
        a1, b1 = M.get((1, 2, 1), 0), M.get((2, 1, 2), 0)
        print("   C=%-4d cls=%-4s M(1,2,1)=%-3d M(2,1,2)=%-3d  ratio %d:%d   4*M(1,2,1)-6*M(2,1,2)=%d"
              % (r["C"], W.cls_of(r["Us"]), a1, b1, a1, b1, 4 * a1 - 6 * b1))
        print("        sum dk*M = %d   kappa_a-kappa_b = %d   M(0,0,0)=%d M(1,1,1)=%d"
              % (sum(W.dk(*t) * v for t, v in M.items()),
                 (r["A"][0] - 2 * r["E"][2]) - (r["A"][1] - 2 * r["E"][1]),
                 M.get((0, 0, 0), 0), M.get((1, 1, 1), 0)))


# ------------------------------------------------------------------ G8
def G8(R):
    print("G8 the equivalence legs, counted")
    print("   leg 1  |A|>=2 <=> 2-element ideal in A : %d/%d"
          % (sum(1 for r in R if (shape(r)["szA"] >= 2) == bool(shape(r)["two"])), len(R)))
    n2 = [r for r in R if W.cls_of(r["Us"]) == "xxx"]
    print("   leg 2  class xxx => every triple diagonal : %d/%d"
          % (sum(1 for r in n2 if all(t[0] == t[1] == t[2] for t in r["fp"])), len(n2)))
    n3 = [r for r in R if shape(r)["szA"] == 1]
    print("   leg 3  |A|=1 => no triple with min>=2 : %d/%d"
          % (sum(1 for r in n3 if not lev2(r)), len(n3)))
    print("   leg 4  proper twin & |A|>=2 windows: %d (existence lemma tested in G6)"
          % sum(1 for r in R if proper_twin(r) and shape(r)["szA"] >= 2))
    print("   verdict: GAP-Q2 at ac-twins <=> [no proper ac-twin window has |A|>=2]")
    print("      RHS: proper twins %d, all |A|=1: %s"
          % (sum(1 for r in R if proper_twin(r)),
             all(shape(r)["szA"] == 1 for r in R if proper_twin(r))))


def main():
    faces = sys.argv[1:] or ["all"]
    t0 = time.time()
    R = W.recs()
    print("loaded %d windows in %.1fs\n" % (len(R), time.time() - t0))
    for f in (["G0", "G1", "G2", "G3", "G4", "G5", "G6", "G7", "G8"]
              if faces == ["all"] else faces):
        globals()[f](R)
        print()
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
