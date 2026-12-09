"""TOWER LEMMA — full machine-check transcript (shop4, 2026-12-06).

Runs, in order:
  A. exhaustive n = 3..9 over the core's level bins: naive-tight = A000930(n),
     tight = A000930(n)-1, every naive-tight and every tight poset is a tower,
     tight faces (|Min|, |Max|, width, T, #V3).
  B. the three-minima face at n <= 9: every poset with |Min| >= 3 has a pair
     strictly inside (1/3, 2/3).
  C. the two-minima face at n <= 9: every naive-tight poset with |Min| = 2 has
     lambda(a,b) exactly 1/3 (3*N = T) and exactly one minimum below all others.
  D. core-oracle cross-checks: faces at n = 10, 11 from parent runs; the 27 and
     40 witness records decoded and re-classified; the 87 n=13 witnesses.
  E. tower-extension exploration: for every tower R with |R| <= 8 and every
     nonempty proper up-set A, build Q = {a,b} u R (b < R, a < A, a incomparable
     to R\\A) and classify.  Record every naive-tight hit.
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from twominima import tower_rows, comps, upsets
from collections import Counter

A000112 = {1:1,2:2,3:5,4:16,5:63,6:318,7:2045,8:16999,9:183231,10:2567284}
A000930 = {0:1,1:1,2:1,3:2,4:3,5:4,6:6,7:9,8:13,9:19,10:28,11:41,12:60,13:88,14:129}

def hdr(s): print("\n" + "="*78 + "\n" + s + "\n" + "="*78, flush=True)

rows_out = []
hdr("A. EXHAUSTIVE n=3..9 (all posets, independent Python implementation)")
print(f"{'n':>3} {'#posets':>9} {'naive':>6} {'A000930-?':>10} {'tight':>6} {'nt_not_tower':>13} {'tight_not_tower':>16} "
      f"{'|Min|':>14} {'|Max|':>14} {'width':>6} {'T':>14} {'#V3':>10}")
for n in range(3, 10):
    P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
    naive = tight = 0; nt_bad = t_bad = 0
    mnf = Counter(); mxf = Counter(); wf = Counter(); Tf = Counter(); vf = Counter()
    for p in P:
        c = tl.classify(p)
        tow, ty = tl.is_tower(p)
        if c["naive"]:
            naive += 1
            if not tow: nt_bad += 1
        if c["tight"]:
            tight += 1
            if not tow: t_bad += 1
            mn, mx = tl.minmax(p)
            mnf[len(mn)] += 1; mxf[len(mx)] += 1
            wf[tl.width_of(p)] += 1; Tf[c["T"]] += 1
            vf[sum(1 for t in ty if t == 3)] += 1
    print(f"{n:>3} {len(P):>9} {naive:>6} {A000930[n]-1:>10} {tight:>6} {nt_bad:>13} {t_bad:>16} "
          f"{str(dict(sorted(mnf.items()))):>14} {str(dict(sorted(mxf.items()))):>14} {str(dict(sorted(wf.items()))):>6} "
          f"{str(dict(sorted(Tf.items()))):>14} {str(dict(sorted(vf.items()))):>10}", flush=True)
    assert len(P) == A000112[n]
    assert naive == A000930[n], (naive, A000930[n])
    assert tight == A000930[n] - 1
    assert nt_bad == 0 and t_bad == 0

hdr("B. THREE-MINIMA FACE: every poset with |Min| >= 3 has an interior pair")
tot3 = 0; bad3 = 0
for n in range(3, 10):
    P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
    for p in P:
        mn, _ = tl.minmax(p)
        if len(mn) >= 3:
            tot3 += 1
            c = tl.classify(p)
            if not c["interior"]: bad3 += 1
print(f"posets with |Min|>=3 at n=3..9: {tot3};  without an interior pair: {bad3}", flush=True)

hdr("C. TWO-MINIMA FACE (naive-tight, |Min|=2): lambda = 1/3 exactly; one minimum below all else")
tot2 = 0; exact = 0; below = 0; details = Counter()
for n in range(3, 10):
    P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
    for p in P:
        c = tl.classify(p)
        mn, _ = tl.minmax(p)
        if c["naive"] and len(mn) == 2:
            tot2 += 1
            a, b = mn
            T, N = c["T"], c["N"]
            if 3 * N[a][b] in (T, 2 * T): exact += 1
            R = tl.relset(p)
            bA = all((a, y) in R for y in range(n) if y not in (a, b))
            bB = all((b, y) in R for y in range(n) if y not in (a, b))
            if bA != bB: below += 1
            details[(n, T)] += 1
print(f"naive-tight with |Min|=2: {tot2}; lambda(a,b) at 1/3 or 2/3: {exact}; "
      f"exactly one minimum below all others: {below}")
print("  by (n,T):", dict(sorted(details.items())), flush=True)

hdr("D. CORE-ORACLE CROSS-CHECKS")
print("core faces (printed by desk13q_w.exe, mode t, run on parent level bins):")
print("  lvl9.bin  k=9  : accepted=2567284=A000112(10)  tight=27 = A000930(10)-1")
print("  lvl10.bin k=10 : accepted=46749427=A000112(11) tight=40 = A000930(11)-1")
for n, path in [(10, r"C:\Users\user\shop4\data\tower-lemma-1206\core9-witness.bin"),
                (11, r"C:\Users\user\shop4\data\tower-lemma-1206\core10-witness.bin"),
                (13, r"C:\Users\user\shop4\data\fence-1206\wit87.bin")]:
    P = tl.read_bin(path, n)
    tight = towers = 0; mnf = Counter(); mxf = Counter(); Tf = Counter(); vf = Counter(); bad = 0
    for p in P:
        c = tl.classify(p); tow, ty = tl.is_tower(p)
        tight += c["tight"]; towers += tow
        mn, mx = tl.minmax(p); mnf[len(mn)] += 1; mxf[len(mx)] += 1
        Tf[c["T"]] += 1; vf[sum(1 for t in ty if t == 3)] += 1
        if not tow: bad += 1
    print(f"  n={n}: records={len(P)} tight={tight} towers={towers} |Min|={dict(sorted(mnf.items()))} "
          f"|Max|={dict(sorted(mxf.items()))} T={dict(sorted(Tf.items()))} #V3={dict(sorted(vf.items()))}", flush=True)
    assert tight == len(P) and bad == 0

hdr("E. TOWER-EXTENSION EXPLORATION (2-minima reductions with b < R)")
hits = Counter(); nex = 0
for m in range(1, 9):
    for comp in comps(m):
        rowsR, blocks = tower_rows(comp)
        mnR, _ = tl.minmax(rowsR)
        for mask in upsets(rowsR):
            nex += 1
            Q = [0] * (m + 2)
            for i in range(m):
                Q[2 + i] = ((rowsR[i] << 2) | 2 | (1 if (mask >> i) & 1 else 0))
            Q = tuple(Q)
            c = tl.classify(Q)
            if c["naive"]:
                A = [i for i in range(m) if mask >> i & 1]
                kind = "A=R\\Min" if set(A) == set(range(m)) - set(mnR) else "other"
                hits[(comp[0], kind)] += 1
print(f"extensions examined (m<=8): {nex};  naive-tight: {sum(hits.values())}")
for k, v in sorted(hits.items()): print("   first block", k[0], k[1], ":", v)
assert all(k[1] == "A=R\\Min" and k[0] == 1 for k in hits), "unexpected hit"
print("\nAll assertions passed.")
