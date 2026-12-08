"""CASE-BETA reduction test (the heart of Gap B after the case analysis).

Setting: R a poset with a unique minimum c; A a proper up-set of R (c not in A);
Q = {a,b} u R with b < every r in R, a < A, a incomparable to R\\A, a perp b.
Then Min(Q) = {a,b}.  Claim (Gap B, Case beta):  Q naive-tight  <=>  A = R - {c}.
(NB then Q = V3 + (R-c).)

Also collects, for the NON-normal-form members, the interior pairs and the
quantity Avg_{r in D} lambda(a,r) (D = R\\A) against the closed formula
   sum_{r in D} lambda(a,r) = |D| - sum_L alpha(alpha+1)/(2E).
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter
from fractions import Fraction

def upsets(rows):
    n = len(rows); R = tl.relset(rows); full = (1 << n) - 1
    out = []
    for mask in range(0, full + 1):   # include empty and full
        A = [i for i in range(n) if mask >> i & 1]
        ok = all(all((b in A) for b in range(n) if (a, b) in R) for a in A)
        if ok:
            out.append(mask)
    return out

def build(rowsR, msk):
    m = len(rowsR); Q = [0] * (m + 2)
    Q[0] = 0              # a minimal
    Q[1] = 0              # b minimal
    for i in range(m):
        # r_i (index 2+i) is above b (bit 1) and above its R-predecessors (shift 2)
        Q[2 + i] = (rowsR[i] << 2) | 2
        if msk >> i & 1:  # a < r_i
            Q[2 + i] |= 1
    # transitivity of a < r handled since A is an up-set: if a<r and r<s then
    # s in A, so a<s is added directly.
    return tuple(Q)

def main(mmax=6):
    t0 = time.time()
    tot = 0; naive = 0; naive_ok = 0; nontriv = []
    avg_stats = []
    for m in range(1, mmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{m}.bin", m)
        for R in P:
            mn, _ = tl.minmax(R)
            if len(mn) != 1:
                continue
            c = mn[0]
            eR = tl.pair_counts(R)[0]
            for msk in upsets(R):
                if msk >> c & 1:      # A contains c -> A = R
                    continue
                Q = build(R, msk)
                if len(Q) > 9:
                    continue
                tot += 1
                cc = tl.classify(Q)
                tow, ty = tl.is_tower(Q)
                target = ((1 << m) - 1) ^ (1 << c)   # A = R - {c}
                if cc["naive"]:
                    naive += 1
                    if msk == target:
                        naive_ok += 1
                    else:
                        nontriv.append(dict(m=m, R=list(R), A=msk, T=cc["T"], eR=eR))
                # average formula check + interior anatomy for deep cases
                Rrel = tl.relset(R)
                Qrel = tl.relset(Q)
                D = [2 + i for i in range(m) if not (msk >> i & 1)]
                # sum over r in D of lambda(a, r) computed from N matrix
                if D:
                    s = sum(Fraction(cc["N"][0][r], cc["T"]) for r in D)
                    # formula: |D| - sum_L alpha(alpha+1)/(2E)
                    # alpha(L) = position of first A element in L
                    Ls = tl.pair_counts(R)  # not extensions; need enumeration
                    alpha_sum = 0
                    @staticmethod
                    def _dummy(): pass
                    # enumerate extensions of R directly (m <= 6)
                    exts = enum_ext(R)
                    for L in exts:
                        al = m
                        for j, r in enumerate(L):
                            if msk >> r & 1:
                                al = j; break
                        alpha_sum += al * (al + 1) // 2
                    formula = len(D) - Fraction(alpha_sum, cc["T"])
                    avg_stats.append((s == formula, m, msk))
        print(f"m={m}: tot={tot} naive={naive} normal-form-ok={naive_ok} (t={time.time()-t0:.1f}s)", flush=True)
    print("\nNON-normal-form naive members (should be none):", nontriv)
    okc = sum(1 for x in avg_stats if x[0]); print(f"\navg-formula identity holds: {okc}/{len(avg_stats)}")
    print("total", tot, "naive", naive, "naive_ok", naive_ok)

def enum_ext(rows):
    n = len(rows); R = tl.relset(rows)
    out = []
    def rec(seq, used):
        if len(seq) == n:
            out.append(tuple(seq)); return
        for i in range(n):
            if used >> i & 1: continue
            if all(j in seq for j in range(n) if (j, i) in R):
                rec(seq + [i], used | 1 << i)
    rec([], 0)
    return out

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
