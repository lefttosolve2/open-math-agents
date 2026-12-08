"""Remark 2.4 check: average identity over Case-beta pairs of TOWERS, |P| <= 9.

Q = {a,b} u P with b < P, a < A (A a proper up-set, A /= P), a perp b, P a tower.
Identity:  (1/|D|) sum_{r in D} lambda(a,r) = 1 - sum_L alpha(alpha+1)/(2 T |D|),
D = P - A, alpha = position of the first A element.  Also reports the range of the
average (it reaches 6/7, so the average alone does not force an interior pair).
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from twominima import tower_rows, comps

def enum_ext(rows):
    n = len(rows); R = tl.relset(rows); out = []
    def rec(seq, used):
        if len(seq) == n:
            out.append(tuple(seq)); return
        for i in range(n):
            if used >> i & 1: continue
            if all(j in seq for j in range(n) if (j, i) in R):
                rec(seq + [i], used | 1 << i)
    rec([], 0); return out

def upsets_of(rows):
    n = len(rows); R = tl.relset(rows); out = []
    for mask in range(1 << n):
        A = {i for i in range(n) if mask >> i & 1}
        if all(all((b in A) for b in range(n) if (a, b) in R) for a in A):
            out.append(mask)
    return out

def main(mmax=9):
    lo = Fraction(10); hi = Fraction(-10); cnt = bad = 0
    for m in range(1, mmax + 1):
        for comp in comps(m):
            rowsR, blocks = tower_rows(comp)
            exts = enum_ext(rowsR)
            for ma in upsets_of(rowsR):
                A = {i for i in range(m) if (ma >> i) & 1}
                D = [i for i in range(m) if i not in A]
                if not D:
                    continue
                Q = [0] * (m + 2)
                for i in range(m):
                    Q[2 + i] = (rowsR[i] << 2) | 2 | (1 if i in A else 0)
                c = tl.classify(tuple(Q)); T = c["T"]
                X = 0; sa = 0
                for L in exts:
                    al = m
                    for q, r in enumerate(L):
                        if r in A: al = q; break
                    X += al; sa += al * (al + 1) // 2
                s = sum(Fraction(c["N"][0][2 + r], T) for r in D)
                formula = len(D) - Fraction(sa, T)
                cnt += 1
                if s != formula:
                    bad += 1
                avg = s / len(D)
                lo = min(lo, avg); hi = max(hi, avg)
    print(f"Case-beta tower pairs |P|<={mmax}: {cnt}; identity failures {bad}; "
          f"average range [{lo}, {hi}] = [{float(lo):.4f}, {float(hi):.4f}]")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
