"""Machine backing for the two finite steps of the TOWER THEOREM proof.

(A) FIRST-BLOCK TABLE.  For a tower R and up-sets A,B with A u B = R, look at the
first block T1 and the pair (A1,B1) = (A^T1, B^T1) with A1 u B1 = T1.  When both
A1 and B1 are non-empty, alpha(L) and beta(L) are decided inside block 1, so
    p = lambda(a,b) = (1 + Ybar) / (2 + Xbar + Ybar)
depends only on (T1,A1,B1); enumerate exactly.  Print the table.
(B) The Case-beta small-O_j check for the prefix spread argument:
for O_j in 0..40, every composition of O_j into 1s and 3s (prefix blocks), and
every r in {0,1/3,2/3,5/3}, check whether some prefix element r has
(2+q_r)/(2+O_j+r) strictly inside (1/3,2/3).  Expected exceptions: O_j = 0
(empty prefix; handled by the cut-block case analysis) and (O_j,r)=(1,0)
(the normal form).
"""
import sys, itertools
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter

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

def block_rows(sz, base=0):
    if sz == 1:
        return [0]
    # V3: 0 isolated, 1 < 2
    return [0, 0, 2]

def tableA():
    print("(A) FIRST-BLOCK TABLE")
    for sz in (1, 3):
        rows = block_rows(sz)
        n = len(rows)
        ups = upsets_of(rows)
        print(f"  block {'point' if sz==1 else 'V3'}: up-sets at masks {[bin(u) for u in ups]}")
        for ma in ups:
            for mb in ups:
                if ma | mb != (1 << n) - 1:
                    continue
                A = {i for i in range(n) if (ma >> i) & 1}
                B = {i for i in range(n) if (mb >> i) & 1}
                if not A or not B:
                    print(f"    A={bin(ma):>6} B={bin(mb):>6}:  A or B empty in block 1 -> "
                          f"{'Case beta / excluded' }")
                    continue
                Xb = Yb = 0
                for L in enum_ext(rows):
                    al = n
                    for q, r in enumerate(L):
                        if r in A: al = q; break
                    be = n
                    for q, r in enumerate(L):
                        if r in B: be = q; break
                    Xb += al; Yb += be
                e = len(enum_ext(rows))
                Xb = Fraction(Xb, e); Yb = Fraction(Yb, e)
                p = (1 + Yb) / (2 + Xb + Yb)
                band = "INTERIOR" if Fraction(1,3) < p < Fraction(2,3) else (
                       "p<=1/3" if p <= Fraction(1,3) else "p>=2/3")
                print(f"    A={bin(ma):>6} B={bin(mb):>6}:  Xbar={Xb} Ybar={Yb}  p={p}  {band}")

def qvalues(comp):
    """average positions of elements of a tower with block sizes comp (1s and 3s)."""
    vals = []; o = 0
    for sz in comp:
        if sz == 1:
            vals.append(Fraction(o))
        else:
            vals += [Fraction(3*o+1,3), Fraction(o+1), Fraction(o+2)]
        o += sz
    return vals

def comps_of(m):
    if m == 0:
        yield ()
    if m >= 1:
        for c in comps_of(m-1): yield c + (1,)
    if m >= 3:
        for c in comps_of(m-3): yield c + (3,)

def tableB(maxO=12):
    print("\n(B) PREFIX SPREAD CHECK: (2+q_r)/(2+O+r) inside (1/3,2/3)?")
    exceptions = []
    rvals = [Fraction(0), Fraction(1,3), Fraction(2,3), Fraction(5,3)]
    for O in range(0, maxO+1):
        for comp in comps_of(O):
            qs = qvalues(comp)
            for rv in rvals:
                D0 = 2 + O + rv
                hit = any(Fraction(1,3) < (2 + q)/D0 < Fraction(2,3) for q in qs)
                if not hit:
                    exceptions.append((O, comp, str(rv)))
    print(f"  exceptions (no interior value): {len(exceptions)}")
    for e in exceptions[:20]:
        print("   ", e)
    print("  exception set is exactly {O=0} u {(O,r)=(1,0)}:",
          set((e[0], e[2]) for e in exceptions) <= {(0,'0'),(0,'1/3'),(0,'2/3'),(0,'5/3'),(1,'0')})
    # count how many have no hit for O>=2
    bad = [e for e in exceptions if e[0] >= 2]
    print("  exceptions with O>=2:", len(bad))

if __name__ == "__main__":
    tableA()
    tableB(12)
