"""Validate the exact Gap-B formulas and the tower reduction formula.

PART 1 (formula validation, all |Min(Q)|=2 posets at n<=8):
   For each Q, a,b the two minima, R = Q-{a,b}, e=e(R):
     A = {r: a<r}, B = {r: b<r}, alpha(L) = position of first A in L (m if A empty),
     beta(L) = position of first B in L (m if B empty),
     X = sum_L alpha, Y = sum_L beta.
   Assert:
     E  = e(Q) = 2e + X + Y
     Ea = #extensions starting with a = e + Y
     Eb = #extensions starting with b = e + X
     min(alpha,beta) = 0 for every L
     N(a<r) = e + sum_L (min(alpha,j_r)+1)(beta+1)   for r in R

PART 2 (tower formula): for every tower R with |R| <= 9 and every pair of up-sets
A,B with A u B = R: build Q = {a,b} u R (a<A, b<B, a perp b), let j = first
block meeting A (if A nonempty), O_j = total size of blocks before j,
r_blk = (sum over extensions of block j of the initial run of D_j-elements)/e_j.
Assert  lambda(a,b) = 1/(2+O_j+r_blk).  Also verify the naive-tight <=> normal-form
statement (Tower Theorem) and print face counts.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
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

def part1(nmax=8):
    bad = 0; cases = 0
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            mn, _ = tl.minmax(p)
            if len(mn) != 2:
                continue
            a, b = mn
            keep = [i for i in range(n) if i not in mn]
            Rset = tl.relset(p)
            A = {k for k, r in enumerate(keep) if (a, r) in Rset}
            B = {k for k, r in enumerate(keep) if (b, r) in Rset}
            e = tl.pair_counts(subposet(p, keep))[0] if keep else 1
            exts = enum_ext(subposet(p, keep)) if keep else [()]
            m = len(keep)
            X = Y = 0
            ok_min = True
            for L in exts:
                al = m
                for j, r in enumerate(L):
                    if r in A: al = j; break
                be = m
                for j, r in enumerate(L):
                    if r in B: be = j; break
                X += al; Y += be
                ok_min &= min(al, be) == 0
            c = tl.classify(p)
            T, N = c["T"], c["N"]
            Ea = sum(1 for L in exts)  # extensions starting a: one per L
            # direct first-element counts
            Ea_d = sum(1 for L in exts)  # a in gap 0, b anywhere <= beta: count below
            cnt_a = cnt_b = 0
            for L in exts:
                al = m
                for j, r in enumerate(L):
                    if r in A: al = j; break
                be = m
                for j, r in enumerate(L):
                    if r in B: be = j; break
                cnt_a += be + 1
                cnt_b += al + 1
            cases += 1
            if not (T == 2 * e + X + Y and cnt_a == e + Y and cnt_b == e + X and ok_min
                    and N[a][b] == e + Y):
                bad += 1
                if bad < 5:
                    print("FORMULA FAIL n=%d rows=%s T=%d 2e+X+Y=%d Ea=%d/%d Eb=%d/%d minok=%s"
                          % (n, list(p), T, 2 * e + X + Y, cnt_a, e + Y, cnt_b, e + X, ok_min))
            # pair formula (local index rr)
            if keep:
                for rr in range(m):
                    s = 0
                    for L in exts:
                        j = L.index(rr)
                        al = m
                        for q, r2 in enumerate(L):
                            if r2 in A: al = q; break
                        be = m
                        for q, r2 in enumerate(L):
                            if r2 in B: be = q; break
                        s += (min(al, j) + 1) * (be + 1)
                    if N[a][keep[rr]] != e + s:
                        bad += 1
                        if bad < 8:
                            print("PAIR FORMULA FAIL n=%d rows=%s a=%d r=%d N=%d got=%d"
                                  % (n, list(p), a, keep[rr], N[a][keep[rr]], e + s))
        print(f"part1 n={n} cases={cases} bad={bad}", flush=True)
    print(f"PART1: {cases} posets checked, {bad} failures")

def upsets_of(rows):
    n = len(rows); R = tl.relset(rows)
    out = []
    for mask in range(1 << n):
        A = {i for i in range(n) if mask >> i & 1}
        if all(all((b in A) for b in range(n) if (a, b) in R) for a in A):
            out.append(mask)
    return out

def blocks_of(comp):
    bs = []; pos = 0
    for sz in comp:
        bs.append(list(range(pos, pos + sz))); pos += sz
    return bs

def part2(mmax=9):
    tot = 0; naive = 0; ok = 0; formula_bad = 0
    face = {}
    for m in range(1, mmax + 1):
        for comp in comps(m):
            rowsR, blocks = tower_rows(comp)
            ups = upsets_of(rowsR)
            for ma in ups:
                for mb in ups:
                    if ma | mb != (1 << m) - 1:
                        continue
                    # build Q
                    Q = [0] * (m + 2)
                    for i in range(m):
                        Q[2 + i] = (rowsR[i] << 2) | (2 if (mb >> i) & 1 else 0) | (1 if (ma >> i) & 1 else 0)
                    Q = tuple(Q)
                    tot += 1
                    c = tl.classify(Q)
                    mn, _ = tl.minmax(Q)
                    assert len(mn) == 2, (comp, mn)
                    # formula for p
                    A = {i for i in range(m) if (ma >> i) & 1}
                    # j = first block meeting A
                    j = None
                    for bi, B in enumerate(blocks):
                        if any(x in A for x in B):
                            j = bi; break
                    if j is None:
                        O = m; rval = 0
                    else:
                        O = sum(len(B) for B in blocks[:j])
                        Bj = blocks[j]
                        Dj = [x for x in Bj if x not in A]
                        extsB = enum_ext(subposet(rowsR, Bj))
                        rho = 0
                        for L in extsB:
                            run = 0
                            for x in L:
                                if x in Dj: run += 1
                                else: break
                            rho += run
                        rval = Fraction(rho, len(extsB))
                    pred = Fraction(1) / (2 + O + rval)
                    T, N = c["T"], c["N"]
                    got = Fraction(N[0][1], T) if 0 in mn and 1 in mn else None
                    # a is element 0, b element 1
                    got = Fraction(N[0][1], T)
                    if got != pred:
                        formula_bad += 1
                        if formula_bad < 8:
                            print("TOWER FORMULA FAIL comp=%s A=%s B=%s got=%s pred=%s" %
                                  (comp, bin(ma), bin(mb), got, pred))
                    # tower theorem statement
                    minR = mn[0] if False else None
                    Rmin, _ = tl.minmax(rowsR)
                    target = ((1 << m) - 1) ^ ((1 << Rmin[0]) & (1 << 0) if False else 0)
                    isnorm = False
                    if len(Rmin) == 1:
                        c0 = Rmin[0]
                        # Q = V3 + (R-c): check a perp c, a<c? Actually normal form:
                        # B = R (all elements above b), A = R - {c}
                        isnorm = (mb == (1 << m) - 1) and (ma == ((1 << m) - 1) ^ (1 << c0))
                    if c["naive"]:
                        naive += 1
                        if isnorm:
                            ok += 1
                    face[(m, c["naive"], isnorm)] = face.get((m, c["naive"], isnorm), 0) + 1
        print(f"part2 m={m} tot={tot} naive={naive} ok={ok}", flush=True)
    print(f"\nPART2: tower pairs checked {tot}; naive-tight {naive}; normal form {ok}; formula failures {formula_bad}")
    print("faces (m, naive, isnorm):", dict(sorted(face.items())))
    assert naive == ok and formula_bad == 0

if __name__ == "__main__":
    # Part 1 only: the general tower-pair census (DNF of this script's part 2 after the
    # formula fix) lives in gapB_tower.py, which uses the correct general formula
    # p = (e+Y)/(2e+X+Y) for arbitrary up-set pairs (A,B).
    part1(8)
