"""Tower analysis for GAP B (general A,B with A u B = R).

For every tower R with |R| <= 9 (all compositions into 1 and 3 blocks), and every
pair of up-sets A,B of R with A u B = R, build
    Q = {a,b} u R,  a < A,  b < B,  a perp b,   Min(Q) = {a,b},
and check, with exact integers:
  (F1) T = 2 e(R) + X + Y   and   lambda(a,b) = (e(R)+Y) / T,
       where X = sum_L alpha(L), Y = sum_L beta(L), alpha/beta = position of the
       first A/B element in L in LE(R) (m if empty).
  (F2) Case-beta sub-formula (only when B = R, i.e. b below all of R):
       lambda(a,b) = 1/(2 + O_j + r) where j = first block meeting A,
       O_j = size of blocks before j, r = average over LE(block j) of the
       initial run of D_j = block_j \ A elements;  A = empty gives 1/(m+2).
  (TB) TOWER THEOREM: Q naive-tight  <=>  {A,B} = {R-{c}, R} with c = min(R),
       i.e. <=> Q = V3 + (R-c).  In particular no member with |Min(R)| >= 2 is
       naive-tight.
Face counts printed and dumped to gapB-tower-faces.json.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter
from twominima import tower_rows, comps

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

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    R = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in R) for r in keep]

def upsets_of(rows):
    n = len(rows); R = tl.relset(rows)
    out = []
    for mask in range(1 << n):
        A = {i for i in range(n) if mask >> i & 1}
        if all(all((b in A) for b in range(n) if (a, b) in R) for a in A):
            out.append(mask)
    return out

def main(mmax=9):
    tot = 0; naive = 0; ok = 0; badF1 = 0; badF2 = 0
    face = Counter(); witness = []
    for m in range(1, mmax + 1):
        for comp in comps(m):
            rowsR, blocks = tower_rows(comp)
            ups = upsets_of(rowsR)
            extsR = enum_ext(rowsR)
            eR = len(extsR)
            Rmin, _ = tl.minmax(rowsR)
            full = (1 << m) - 1
            for ma in ups:
                for mb in ups:
                    if ma | mb != full:
                        continue
                    Q = [0] * (m + 2)
                    for i in range(m):
                        Q[2 + i] = (rowsR[i] << 2) | (2 if (mb >> i) & 1 else 0) | (1 if (ma >> i) & 1 else 0)
                    c = tl.classify(tuple(Q))
                    mn, _ = tl.minmax(tuple(Q))
                    assert len(mn) == 2
                    tot += 1
                    A = {i for i in range(m) if (ma >> i) & 1}
                    B = {i for i in range(m) if (mb >> i) & 1}
                    X = Y = 0; okmin = True
                    for L in extsR:
                        al = m
                        for q, r in enumerate(L):
                            if r in A: al = q; break
                        be = m
                        for q, r in enumerate(L):
                            if r in B: be = q; break
                        X += al; Y += be; okmin &= min(al, be) == 0
                    T, N = c["T"], c["N"]
                    got = Fraction(N[0][1], T)
                    pred = Fraction(eR + Y, 2 * eR + X + Y)
                    if not (T == 2 * eR + X + Y and got == pred and okmin):
                        badF1 += 1
                        if badF1 < 6:
                            print("F1 FAIL", comp, bin(ma), bin(mb), T, 2*eR+X+Y, got, pred)
                    if mb == full:
                        if ma == 0:
                            pred2 = Fraction(1, m + 2)
                        else:
                            j = next(bi for bi, Bl in enumerate(blocks) if any(x in A for x in Bl))
                            O = sum(len(Bl) for Bl in blocks[:j])
                            Bj = blocks[j]
                            Djloc = {k for k, x in enumerate(Bj) if x not in A}
                            extsB = enum_ext(subposet(rowsR, Bj))
                            rho = 0
                            for L in extsB:
                                run = 0
                                for x in L:
                                    if x in Djloc: run += 1
                                    else: break
                                rho += run
                            rval = Fraction(rho, len(extsB))
                            pred2 = Fraction(1, 2 + O + rval)
                        if got != pred2:
                            badF2 += 1
                            if badF2 < 6:
                                print("F2 FAIL", comp, bin(ma), got, pred2)
                    isnorm = False
                    if len(Rmin) == 1:
                        c0 = Rmin[0]; rest = full ^ (1 << c0)
                        isnorm = (ma == rest and mb == full) or (ma == full and mb == rest)
                    if c["naive"]:
                        naive += 1
                        if isnorm:
                            ok += 1
                        else:
                            print("NAIVE NON-NORMAL", comp, bin(ma), bin(mb), "|MinR|", len(Rmin))
                            if len(witness) < 10:
                                witness.append(dict(comp=comp, A=bin(ma), B=bin(mb), mR=len(Rmin)))
                    face[(m, c["naive"], isnorm)] += 1
        print(f"m={m}: pairs={tot} naive={naive} normal={ok}", flush=True)
    print(f"\nTOTAL tower pairs {tot}; naive-tight {naive}; normal form {ok}; F1 failures {badF1}; F2 failures {badF2}")
    print("naive by m:", {m: v for (m, nv, isn), v in sorted(face.items()) if nv and isn})
    print("|Min(R)|>=2 naive:", len(witness), witness)
    json.dump(dict(tot=tot, naive=naive, normal=ok, badF1=badF1, badF2=badF2,
                   faces={str(k): v for k, v in sorted(face.items())}),
              open(r"C:\Users\user\shop4\data\tower-lemma-1206\gapB-tower-faces.json", "w"))
    assert naive == ok and badF1 == 0 and badF2 == 0

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
