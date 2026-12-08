"""B-I (interior-pair inheritance) -- exact identities behind the fiber decomposition.

Setting: Q finite poset, Min(Q) = {a,b}, R = Q - {a,b}, m = |R|, e = e(R),
A = up(a) cap R, B = up(b) cap R, A u B = R (Lemma 1.1 of TOWER-GAPB).
A' = A - B, B' = B - A, C = A cap B.  A' and B' are DOWN-sets of R, C is an UP-set,
and A' is completely incomparable with B' (Lemma 1 of the B-I memo).

For L in LE(R): alpha(L) = first A position, beta(L) = first B position,
X = sum alpha, Y = sum beta, I_t(L) = set of the first t elements.

Verified on every Q with exactly two minima at n <= NMAX:
  F1  E = 2e+X+Y and min(alpha,beta)=0 everywhere          (Lemma 1.2/1.3/1.4)
  F2  fiber count  N_L = (al+1)(be+1)+min(al,be)+1  for every L  (brute force)
  F3  N_Q(a<b) = e+Y, N_Q(b<a) = e+X, sum = E
  F4  N_Q(x<y) = 2 N_R(x<y) + D_xy,   D_xy = sum_L (al+be) 1[x<y in L]   (x,y in R)
  F5  lambda_Q(x<y) = [ (e+Y) lam_{Q-a}(x<y) + (e+X) lam_{Q-b}(x<y) ] / E
  F6  lambda_Q(x<y) - lambda_R(x<y) = [ sum_L (al+be)(1[x<y]-p_R) ] / E
  F7  N_Q(a<r) = e + Y + T_B'(r),  T_D(r) = sum_{t=0..m} #{L : I_t(L) <= D, r not in I_t}
      N_Q(b<r) = e + X + T_A'(r)
  F8  r not in B' => N_Q(a<r) = E ;  r not in A' => N_Q(b<r) = E
  F9  pair formula Thm 1.5
All exact integer arithmetic; nothing rounded.
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction

def enum_ext(rows):
    n = len(rows); Rel = tl.relset(rows); out = []
    def rec(seq, used):
        if len(seq) == n:
            out.append(tuple(seq)); return
        for i in range(n):
            if used >> i & 1:
                continue
            if all(j in seq for j in range(n) if (j, i) in Rel):
                rec(seq + [i], used | 1 << i)
    rec([], 0)
    return out

def subposet_map(rows, keep):
    """rows of the induced subposet on `keep` (labels 0..len-1 == keep order)."""
    idx = {r: k for k, r in enumerate(keep)}
    Rel = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in Rel) for r in keep]

def pair_counts_brute(rows):
    n = len(rows); ext = enum_ext(rows)
    N = {}
    for L in ext:
        for i in range(n):
            for j in range(i + 1, n):
                N[(L[i], L[j])] = N.get((L[i], L[j]), 0) + 1
    return len(ext), N

def check(rows):
    n = len(rows)
    mn = [i for i in range(n) if rows[i] == 0]
    if len(mn) != 2:
        return None
    a, b = mn
    keep = [i for i in range(n) if i != a and i != b]
    m = len(keep)
    Rel = tl.relset(rows)
    Aidx = {k for k in range(m) if (a, keep[k]) in Rel}
    Bidx = {k for k in range(m) if (b, keep[k]) in Rel}
    Ap = Aidx - Bidx; Bp = Bidx - Aidx; Cc = Aidx & Bidx
    Rrows = subposet_map(rows, keep)
    ext = enum_ext(rows); E = len(ext)
    Ls = enum_ext(Rrows) if m else [()]
    e = len(Ls)
    al = [next((k for k, r in enumerate(L) if r in Aidx), m) for L in Ls]
    be = [next((k for k, r in enumerate(L) if r in Bidx), m) for L in Ls]
    X = sum(al); Y = sum(be)
    fails = []
    if E != 2 * e + X + Y:
        fails.append(("F1", E, 2 * e + X + Y))
    if any(min(al[i], be[i]) != 0 for i in range(e)):
        fails.append(("F1min",))
    fiber = {}
    for Lq in ext:
        rest = tuple(keep.index(r) for r in Lq if r != a and r != b)
        fiber[rest] = fiber.get(rest, 0) + 1
    for i, L in enumerate(Ls):
        want = (al[i] + 1) * (be[i] + 1) + min(al[i], be[i]) + 1
        if fiber.get(L, 0) != want:
            fails.append(("F2", L, fiber.get(L, 0), want))
    NQ = pair_counts_brute(rows)[1]
    NR = pair_counts_brute(Rrows)[1] if m else {}
    first = {}
    for Lq in ext:
        first[Lq[0]] = first.get(Lq[0], 0) + 1
    if first.get(a, 0) != e + Y or first.get(b, 0) != e + X:
        fails.append(("F3", first.get(a, 0), e + Y, first.get(b, 0), e + X))
    if (NQ.get((a, b), 0) != e + Y or NQ.get((b, a), 0) != e + X
            or NQ.get((a, b), 0) + NQ.get((b, a), 0) != E):
        fails.append(("F3p", NQ.get((a, b), 0), e + Y, NQ.get((b, a), 0), e + X, E))
    pos = {(i, r): k for i, L in enumerate(Ls) for k, r in enumerate(L)}
    for x in range(m):
        for y in range(m):
            if x == y:
                continue
            D = sum((al[i] + be[i]) for i in range(e) if pos[(i, x)] < pos[(i, y)])
            if NQ.get((keep[x], keep[y]), 0) != 2 * NR.get((x, y), 0) + D:
                fails.append(("F4", x, y, NQ.get((keep[x], keep[y]), 0), 2 * NR.get((x, y), 0) + D))
            pR = Fraction(NR.get((x, y), 0), e)
            lhs = Fraction(NQ.get((keep[x], keep[y]), 0), E)
            cov = sum((al[i] + be[i]) * ((1 if pos[(i, x)] < pos[(i, y)] else 0) - pR) for i in range(e))
            if lhs - pR != Fraction(cov, E):
                fails.append(("F6", x, y, str(lhs - pR), str(Fraction(cov, E))))
    QA = [i for i in range(n) if i != a]; QB = [i for i in range(n) if i != b]
    subA = subposet_map(rows, QA); subB = subposet_map(rows, QB)
    eA = len(enum_ext(subA)); eB = len(enum_ext(subB))
    NA = pair_counts_brute(subA)[1]; NB = pair_counts_brute(subB)[1]
    locA = {g: k for k, g in enumerate(QA)}; locB = {g: k for k, g in enumerate(QB)}
    if (eA, eB) != (e + Y, e + X):
        fails.append(("F5w", eA, e + Y, eB, e + X))
    for x in range(m):
        for y in range(m):
            if x == y:
                continue
            gx, gy = keep[x], keep[y]
            lhs = Fraction(NQ.get((gx, gy), 0), E)
            lamA = Fraction(NA.get((locA[gx], locA[gy]), 0), eA)
            lamB = Fraction(NB.get((locB[gx], locB[gy]), 0), eB)
            rhs = (eA * lamA + eB * lamB) / E
            if lhs != rhs:
                fails.append(("F5", x, y, str(lhs), str(rhs)))
    TA = {r: 0 for r in range(m)}; TB = {r: 0 for r in range(m)}
    for L in Ls:
        for t in range(m + 1):
            It = set(L[:t])
            if all(r in Bp for r in It):
                for r in range(m):
                    if r not in It:
                        TB[r] += 1
            if all(r in Ap for r in It):
                for r in range(m):
                    if r not in It:
                        TA[r] += 1
    for r in range(m):
        g = keep[r]
        if NQ.get((a, g), 0) != e + Y + TB[r]:
            fails.append(("F7a", r, NQ.get((a, g), 0), e + Y + TB[r]))
        if NQ.get((b, g), 0) != e + X + TA[r]:
            fails.append(("F7b", r, NQ.get((b, g), 0), e + X + TA[r]))
        if r not in Bidx and NQ.get((a, g), 0) != E:
            fails.append(("F8a", r, NQ.get((a, g), 0), E))
        if r not in Aidx and NQ.get((b, g), 0) != E:
            fails.append(("F8b", r, NQ.get((b, g), 0), E))
        want = e + sum((min(al[i], pos[(i, r)]) + 1) * (be[i] + 1) for i in range(e))
        if NQ.get((a, g), 0) != want:
            fails.append(("F9", r, NQ.get((a, g), 0), want))
    return dict(n=n, rows=tuple(rows), fails=fails, E=E, e=e, X=X, Y=Y, m=m,
                nAp=len(Ap), nBp=len(Bp), nC=len(Cc), p=Fraction(e + Y, E))

def main(nmax=7):
    tot = bad = 0
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        c = cb = 0
        shown = 0
        for p in P:
            r = check(p)
            if r is None:
                continue
            c += 1
            if r["fails"]:
                cb += 1
                if shown < 3:
                    print("FAIL", n, p, r["fails"][:4])
                    shown += 1
        tot += c; bad += cb
        print(f"n={n}: |Min|=2 posets {c}, identity failures {cb}", flush=True)
    print(f"\nTOTAL |Min|=2 tested {tot}, failures {bad}")
    return tot, bad

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
