"""B-I probe: where does the two-minima tower sit relative to A' / B' / C ?

Structure (all proved in the memo):
  A' = A - B and B' = B - A are DOWN-sets of R,  C = A cap B is an UP-set,
  A' is completely incomparable with B' (every x in A', y in B': x perp y).
  Q = {a,b} u R, a < A, b < B, A u B = R.

Two exact facts this rig tests:
  (T1)  C = empty  =>  Q = (a + A') DISJOINT-UNION (b + B')  and hence
        lambda_Q(x,y) = lambda_R(x,y) for ALL x,y in R.
  (T2)  for r in B':  lambda(a,r) = nu_{B'}(r)/E,  nu_D(r) = sum_{J <= D, r in J} e(J)e(R-J)
        for r in A':  lambda(b,r) = nu_{A'}(r)/E
        and mu_D = sum_{J <= D} e(J)e(R-J) gives  E = mu_{A'} + mu_{B'},  lambda(a,b) = mu_{A'}/E.

Diagnostic counted here: in the C != empty case with R interior, is there always a
q-interior pair AMONG THE STAR PAIRS (a,b),(a,r),(b,r) ?  (if yes for all n, B-I
would follow without touching the interior pair of R itself)
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    Rel = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in Rel) for r in keep]

def ideal_dp(rows):
    """P[J]=e(J) for ideals, F[U]=e(U) for filters, plus lists."""
    n = len(rows); size = 1 << n; full = size - 1
    up = tl.up_masks(rows)
    ordD = [0] * size; ordU = [0] * size
    IDP = [0]; IDQ = [0]
    for S in range(1, size):
        b = S & -S; i = b.bit_length() - 1; prev = S ^ b
        od = ordD[prev] | rows[i]; ordD[S] = od
        if od & (full ^ S) == 0:
            IDP.append(S)
        ou = ordU[prev] | up[i]; ordU[S] = ou
        if ou & (full ^ S) == 0:
            IDQ.append(S)
    P = [0] * size; P[0] = 1
    for I in IDP[1:]:
        t = 0; s = I
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if up[i] & I == 0:
                t += P[I ^ b]
        P[I] = t
    F = [0] * size; F[0] = 1
    for U in IDQ[1:]:
        t = 0; s = U
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if rows[i] & U == 0:
                t += F[U ^ b]
        F[U] = t
    return P, F, IDP

def mu(P, F, D, IDP, full):
    """sum over ideals J <= D of e(J) e(R-J)."""
    s = 0
    for J in IDP:
        if J & ~D == 0:
            s += P[J] * F[full ^ J]
    return s

def nu(P, F, D, r, IDP, full):
    """sum over ideals J <= D with bit r set."""
    s = 0
    for J in IDP:
        if J & ~D == 0 and (J >> r) & 1:
            s += P[J] * F[full ^ J]
    return s

def analyze(rows, deep=True):
    n = len(rows)
    mn = [i for i in range(n) if rows[i] == 0]
    if len(mn) != 2:
        return None
    a, b = mn
    keep = [i for i in range(n) if i != a and i != b]
    m = len(keep)
    if m == 0:
        return None
    Rel = tl.relset(rows)
    Aidx = {k for k in range(m) if (a, keep[k]) in Rel}
    Bidx = {k for k in range(m) if (b, keep[k]) in Rel}
    Ap = Aidx - Bidx; Bp = Bidx - Aidx; Cc = Aidx & Bidx
    Rrows = subposet(rows, keep)
    P, F, IDP = ideal_dp(Rrows)
    full = (1 << m) - 1
    e = P[full]
    MA = mu(P, F, sum(1 << k for k in Ap), IDP, full)
    MB = mu(P, F, sum(1 << k for k in Bp), IDP, full)
    E = MA + MB
    T, N = tl.pair_counts(rows)
    assert T == E, ("E mismatch", T, E, rows)
    interiorQ = []
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in Rel or (y, x) in Rel:
                continue
            c3 = 3 * N[x][y]
            if T < c3 < 2 * T:
                interiorQ.append((x, y))
    TR, NR = tl.pair_counts(Rrows)
    interiorR = []
    for x in range(m):
        for y in range(x + 1, m):
            if (x, y) in tl.relset(Rrows) or (y, x) in tl.relset(Rrows):
                continue
            c3 = 3 * NR[x][y]
            if TR < c3 < 2 * TR:
                interiorR.append((x, y))
    star = []
    for r in range(m):
        g = keep[r]
        for (p, q) in ((a, g), (b, g)):
            if (p, q) in Rel or (q, p) in Rel:
                continue
            c3 = 3 * N[p][q]
            if T < c3 < 2 * T:
                star.append((p, q))
    if (a, b) in Rel or (b, a) in Rel:
        pass
    else:
        c3 = 3 * N[a][b]
        if T < c3 < 2 * T:
            star.append((a, b))
    # T1: C empty => lambda preserved on R
    t1_ok = None
    if not Cc:
        t1_ok = True
        RR = tl.relset(Rrows)
        for x in range(m):
            for y in range(m):
                if x == y:
                    continue
                lhs = Fraction(N[keep[x]][keep[y]], T)
                rhs = Fraction(NR[x][y], TR)
                if lhs != rhs:
                    t1_ok = False
    # T2: nu formula for star pairs
    t2_ok = True
    for r in range(m):
        g = keep[r]
        # lambda(r,a) for r in B'  = nu_B'(r)/E ; and lambda(r,b) for r in A' = nu_A'(r)/E
        if r in Bp:
            if Fraction(N[g][a], T) != Fraction(nu(P, F, sum(1 << k for k in Bp), r, IDP, full), E):
                t2_ok = False
        if r in Ap:
            if Fraction(N[g][b], T) != Fraction(nu(P, F, sum(1 << k for k in Ap), r, IDP, full), E):
                t2_ok = False
    if not (a, b) in Rel and not (b, a) in Rel:
        if Fraction(N[a][b], T) != Fraction(MA, E):
            t2_ok = False
    return dict(n=n, rows=tuple(rows), e=e, E=E, MA=MA, MB=MB,
                nAp=len(Ap), nBp=len(Bp), nC=len(Cc),
                intQ=len(interiorQ), intR=len(interiorR), star=len(star),
                Rint=bool(interiorR), t1=t1_ok, t2=t2_ok,
                p=Fraction(N[a][b], T) if (a, b) not in Rel and (b, a) not in Rel else None)

def main(nmax=8):
    agg = Counter()
    examples = dict(nostar=[], cempty_q_int_not_r=[], cempty_t1fail=[])
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            d = analyze(p)
            if d is None:
                continue
            agg["total"] += 1
            agg["C_empty" if d["nC"] == 0 else "C_nonempty"] += 1
            if d["t1"] is not None:
                agg["T1_ok" if d["t1"] else "T1_FAIL"] += 1
            agg["T2_ok" if d["t2"] else "T2_FAIL"] += 1
            if d["Rint"]:
                agg["R_int"] += 1
                if d["intQ"] > 0:
                    agg["impl_ok"] += 1
                else:
                    agg["COUNTEREXAMPLE"] += 1
                if d["star"] > 0:
                    agg["R_int_with_star"] += 1
                else:
                    agg["R_int_no_star"] += 1
                    if len(examples["nostar"]) < 8:
                        examples["nostar"].append(dict(n=d["n"], rows=d["rows"],
                                                       nAp=d["nAp"], nBp=d["nBp"], nC=d["nC"],
                                                       intR=d["intR"], intQ=d["intQ"]))
                if d["nC"] == 0 and d["intQ"] == 0:
                    examples["cempty_q_int_not_r"].append(dict(n=d["n"], rows=d["rows"]))
            if d["nC"] == 0 and d["t1"] is False and len(examples["cempty_t1fail"]) < 8:
                examples["cempty_t1fail"].append(dict(n=d["n"], rows=d["rows"]))
        print(f"n={n} done; agg={dict(agg)}", flush=True)
    print("\nAGG", dict(agg))
    print("examples R_int_no_star:", examples["nostar"])
    print("examples C empty but intQ=0 while R int:", examples["cempty_q_int_not_r"])
    print("T1 failures:", examples["cempty_t1fail"])
    json.dump(dict(agg=dict(agg), examples=examples),
              open(r"C:\Users\user\shop4\data\tower-lemma-1206\bi-probe.json", "w"), default=str)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
