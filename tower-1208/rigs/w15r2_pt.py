"""Desk R2A -- point-window faces: the T1-form and the S-bound lemma.

S-bound lemma (memo Lemma S): Q grid-tight with point window D={x}, C=P\\{x}, e=2eC,
mu=3eC  =>  at most ONE element of C is incomparable to x.
Proof uses T3 (N_Q(x,c)=N_P(x,c)+eC), the grid on the pair (x,c) and
N_P(x,c) = sum_L min(s(L), p_L(c)) >= eC (every term >=1).

Faces printed:
  P1  grid-tight point windows |P|<=PMAX: shape of C, |Min(C)|, T1-form, |S|
  P2  band-clean point windows: same, for contrast (this is the shop's naive class)
  P3  the mixed case (Min(C)={y perp x, m' > x}): count (expect 0)
Usage: python w15r2_pt.py [PMAX]
"""
import sys, time
from fractions import Fraction
import w15r2_quant2 as W


def t1form(rows, x, C):
    """Min(C) singleton y, x perp y, x < every c != y."""
    n = len(rows)
    sub = [i for i in range(n) if C >> i & 1]
    mins = [i for i in sub if not any((rows[i] >> j & 1) for j in sub if j != i)]
    if len(mins) != 1:
        return False, len(mins), None
    y = mins[0]
    if rows[y] >> x & 1 or rows[x] >> y & 1:
        return False, 1, "comparable"
    for c in sub:
        if c == y:
            continue
        if not (rows[c] >> x & 1):
            return False, 1, "tail"
    return True, 1, None


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    t0 = time.time()
    st = dict(gridpt=0, gridptT1=0, gridptmixed=0, gridptS=0, gridptSbad=0,
              bandpt=0, bandptT1=0, bandptmixed=0)
    for n in range(1, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = ((1 << n) - 1) ^ C
                if bin(D).count('1') != 1:
                    continue
                x = D.bit_length() - 1
                sig, mu = W.sigma_vector(rows, C, idl, e)
                if any(W.in_band(f) for f in sig.values()):
                    continue
                Q = W.insert_below(rows, C)
                E, N = W.pair_counts_scatter(Q)
                relQ = W.rel_pairs(Q)
                grid = True
                band = True
                for u in range(n + 1):
                    for v in range(u + 1, n + 1):
                        if (u, v) in relQ or (v, u) in relQ:
                            continue
                        f = Fraction(N[u][v], E)
                        if W.in_band(f):
                            band = False
                            grid = False
                        elif f not in W.GRID:
                            grid = False
                S = [c for c in range(n) if (C >> c & 1) and c != x
                     and not (rows[c] >> x & 1) and not (rows[x] >> c & 1)]
                ok, nmin, why = t1form(rows, x, C)
                if grid:
                    st['gridpt'] += 1
                    if ok:
                        st['gridptT1'] += 1
                    if nmin > 1:
                        st['gridptmixed'] += 1
                        print("   MIXED grid-tight point window", n, rows, "C", C,
                              "nmin", nmin)
                    if len(S) <= 1:
                        st['gridptS'] += 1
                    else:
                        st['gridptSbad'] += 1
                        print("   S-LEMMA FAIL", n, rows, C, S, why)
                if band:
                    st['bandpt'] += 1
                    if ok:
                        st['bandptT1'] += 1
                    if nmin > 1:
                        st['bandptmixed'] += 1
        print("  |P|=%d  %s  t=%.1f" % (n, st, time.time() - t0))
    print("\nFACES", st)


if __name__ == "__main__":
    main()