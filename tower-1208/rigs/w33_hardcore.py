"""Desk T hard-core census under ALL THREE twin conventions (20261208, steer from parent).

For each |D|=3 antichain window (own enumeration from the fence bins, |P| <= maxn) and for each
of the three twin conventions -- pair (a,c) with middle b, pair (a,b) with middle c, pair (b,c)
with middle a -- print the kappa-balanced windows that carry a REAL boundary minimum
(Min(C) & (B union Cp) <> empty at that convention) together with the C1a residual
res = e - 2E - 12c.  Desk R's ac-convention hard core (|P|<=8) has residuals
-32,-78,-108,-156,-216,-228; the parent's steer predicts -456, -432, -90 under ab / bc labelings.

GP841: own rig, primitives dp_all/read_bin/up_masks READ-ONLY from w18_rgamma.py.
Faces:
  H0  census counts per convention (twins / kappa-balanced / real-boundary / C1)
  H1  the hard core: kappa-balanced + real boundary + res <> 0  -> named rows (res, n, rows, tri,
      convention, |A|,|B|,|Cp|,|Min&A|) and the residual roster
  H2  SHAPE-Q2 counterexamples per convention at C1 windows (|A|>=2 & B union Cp <> empty)
  H3  the antipodality face per convention at C1 + (X1)(X2): windows with exactly one of B,Cp
Usage: python w33_hardcore.py [maxn]
"""
import sys, os, time
from itertools import combinations
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18

CONV = {"ac": (0, 1, 2), "ab": (0, 2, 1), "bc": (1, 0, 2)}
# convention NAME = the twin pair; the triple order is (first of pair, middle, second of pair)
# ac: pair (a,c), middle b -> order (a, b, c)
# ab: pair (a,b), middle c -> order (a, c, b)
# bc: pair (b,c), middle a -> order (b, a, c)


def pop(m):
    return bin(m).count("1")


def bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def main():
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    tot = Counter()
    hard = []
    shape = []
    anti = []
    for n in range(4, maxn + 1):
        t0 = time.time()
        tab = Counter()
        for rows in w18.read_bin(n):
            if not rows:
                continue
            e, idl, up = w18.dp_all(rows)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rows[i] == 0]
            if len(Mn) < 3:
                continue
            for tri in combinations(Mn, 3):
                Dm = (1 << tri[0]) | (1 << tri[1]) | (1 << tri[2])
                C = full ^ Dm
                cc = e[C]
                eP = e[full]
                for conv, order in CONV.items():
                    x, mid, y = [tri[i] for i in order]
                    ux, uy = up[x] & C, up[y] & C
                    if ux != uy:
                        continue
                    tab["twin_" + conv] += 1
                    Wx, Wy, Wm = C ^ ux, C ^ uy, C ^ (up[mid] & C)
                    # asymmetry pair = (x, mid) = (a',b'); y = c' is the twin partner
                    # (the twin pair's own difference is empty by ux == uy)
                    A = Wx & Wm
                    B = Wx & (C ^ Wm)
                    Cp = Wm & (C ^ Wx)
                    Ax = e[full ^ (1 << x)]
                    Ay = e[full ^ (1 << y)]
                    Am = e[full ^ (1 << mid)]
                    Exy = e[full ^ (1 << x) ^ (1 << y)]
                    Exm = e[full ^ (1 << x) ^ (1 << mid)]
                    Eym = e[full ^ (1 << y) ^ (1 << mid)]
                    kap = (Ax - 2 * Eym, Ay - 2 * Exm, Am - 2 * Exy)
                    bal = (kap[0] == kap[1] == kap[2])
                    if bal:
                        tab["bal_" + conv] += 1
                    res = eP - 2 * (Exy + Exm + Eym) - 12 * cc
                    is1 = (res == 0) and bal
                    if is1:
                        tab["c1_" + conv] += 1
                    MinC = [z for z in bits(C) if rows[z] & C == 0]
                    MinB = [z for z in MinC if B >> z & 1]
                    MinCp = [z for z in MinC if Cp >> z & 1]
                    MinA = [z for z in MinC if A >> z & 1]
                    real = bool(MinB) or bool(MinCp)
                    if real:
                        tab["real_" + conv] += 1
                        if bal:
                            tab["realbal_" + conv] += 1
                            hard.append((res, n, conv, rows, tri, order, pop(A), pop(B), pop(Cp),
                                         len(MinA), len(MinB), len(MinCp), eP, cc))
                    if is1:
                        if pop(A) >= 2 and (B or Cp):
                            tab["shapeviol_" + conv] += 1
                            shape.append((n, conv, rows, tri, pop(A), pop(B), pop(Cp)))
                        if bool(B) != bool(Cp):
                            tab["antiviol_" + conv] += 1
                            anti.append((n, conv, rows, tri, pop(B), pop(Cp), len(MinB), len(MinCp),
                                         len(MinA)))
        print("n=%-2d (%.1fs)  ac: twin %-7d bal %-6d c1 %-5d real %-6d realbal %-4d "
              "shape %-3d anti %-3d | ab: twin %-7d bal %-6d c1 %-5d real %-6d realbal %-4d "
              "shape %-3d anti %-3d | bc: twin %-6d bal %-6d c1 %-5d real %-6d realbal %-4d "
              "shape %-3d anti %-3d"
              % (n, time.time() - t0, tab["twin_ac"], tab["bal_ac"], tab["c1_ac"], tab["real_ac"],
                 tab["realbal_ac"], tab["shapeviol_ac"], tab["antiviol_ac"],
                 tab["twin_ab"], tab["bal_ab"], tab["c1_ab"], tab["real_ab"], tab["realbal_ab"],
                 tab["shapeviol_ab"], tab["antiviol_ab"],
                 tab["twin_bc"], tab["bal_bc"], tab["c1_bc"], tab["real_bc"], tab["realbal_bc"],
                 tab["shapeviol_bc"], tab["antiviol_bc"]))
        for k in tab:
            tot[k] += tab[k]
    print("TOTAL |P|<=%d: %s" % (maxn, dict(sorted(tot.items()))))
    hard.sort()
    print("--- HARD CORE (kappa-balanced + real boundary minima), residual roster ---")
    print("   distinct residuals: %s" % sorted(set(h[0] for h in hard)))
    for h in hard:
        print("   res=%-6d n=%d conv=%s rows=%s tri=%s order=%s |A|=%d |B|=%d |Cp|=%d"
              " MinA=%d MinB=%d MinCp=%d e=%d c=%d" % h)
    print("--- SHAPE-Q2 counterexamples at C1 (|A|>=2 & B union Cp nonempty) ---")
    print("   count %d" % len(shape))
    for s in shape[:20]:
        print("   %s" % (s,))
    print("--- antipodality violations at C1 (exactly one of B,Cp nonempty) ---")
    print("   count %d" % len(anti))
    tt = [s for s in anti if s[6] == 0 and s[7] == 0 and s[8] > 0]
    print("   of which satisfying (X1)(X2) (MinB=MinCp=empty) with Min&A nonempty"
          " [the Lemma T2 violation class]: %d" % len(tt))
    for s in anti[:20]:
        print("   %s" % (s,))


if __name__ == "__main__":
    main()
