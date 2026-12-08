"""Desk GAMMA (20261207) -- the PEEL faces (Theorem G2).

Theorem G2 (all n, proof in the memo): a grid Q with a 3-antichain window cannot
have TWO elements of D below all of C.  Crux step: if x in D lies below all of C
then (P_x, C_x, D_x) = (Q\\x, C, {z} u D\\x) is again an exact 3-antichain window,
and the star formula there reads  sigma_x(y) = lam_Q(x,y).

Faces:
  K1  every 3-antichain window |P| <= PMAX with an element x below all of C:
      - the peel window is an exact 3-antichain with C_x != 0      (structural)
      - sigma_x(y) computed on the PEELED poset == lam_Q(x,y)      (crux, both ways)
      - how many such windows have TWO elements below all of C (G2's hypothesis),
        their sigma vector and grid status
  K2  V3-shape windows: if the chain bottom a is below all of C then the peel at
      a has D_a = {c,z} exactly (a 2-antichain window) -> desk F Cor B2 applies.
      Count such windows and verify |D_a| = 2.
Usage: python w17d_g2.py [PMAX]
"""
import sys, time
from fractions import Fraction
import w15r2_quant2 as W
import w17_gamma as G

ONE3 = Fraction(1, 3)
TWO3 = Fraction(2, 3)


def below_all_C(rows, C, x):
    n = len(rows)
    return all((rows[j] >> x & 1) for j in range(n) if C >> j & 1)


def peel_check(rows, C, D, x):
    """build the peeled window (Q\\x, C, D_x) and compare sigma_x(y) with lam_Q(x,y)"""
    n = len(rows)
    Q = W.insert_below(rows, C)
    Qn = n + 1
    # pair counts of Q
    EQ, NQ = W.pair_counts_scatter(Q)
    # peeled poset
    Qx = W.strip(Q, {x})
    kept = [i for i in range(Qn) if i != x]
    idx = {v: k for k, v in enumerate(kept)}
    Cx = 0
    for i in range(Qn):
        if (C >> i & 1) and i != x:
            Cx |= 1 << idx[i]
    idlx, isidx, ex, upx = W.masks_tables(Qx)
    sigx, mux = W.sigma_vector(Qx, Cx, idlx, ex)
    # D_x = peeled elements other than C_x
    ok = True
    det = []
    for i in range(Qn):
        if i == x or (C >> i & 1):
            continue
        j = idx[i]
        lam = Fraction(NQ[i][x] if i < x else NQ[x][i], EQ) if i != x else None
        lam = Fraction(NQ[x][i], EQ)               # lam_Q(x, i): x before i
        s = sigx.get(j)
        det.append((i, str(lam), None if s is None else str(s),
                    s == lam if s is not None else False))
        if s != lam:
            ok = False
    return Qx, Cx, sigx, mux, ok, det


def run(PMAX=7):
    t0 = time.time()
    k1n = k1two = k1ok = k1bad = 0
    k1sig = {}
    k1grid = 0
    k2n = 0
    k2ok = 0
    for n in range(1, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3:
                    continue
                el, r = G.rel_within(rows, D)
                if r == 0:      # 3-antichain  -> K1
                    X = [x for x in el if below_all_C(rows, C, x)]
                    if not X:
                        continue
                    k1n += 1
                    if len(X) >= 2:
                        k1two += 1
                        sig, mu = W.sigma_vector(rows, C, idl, e)
                        sv = tuple(sig[i] for i in sorted(sig))
                        k1sig[sv] = k1sig.get(sv, 0) + 1
                        Q = W.insert_below(rows, C)
                        if W.classify(Q)["grid"]:
                            k1grid += 1
                    # crux: the peel at one x
                    for x in X[:1]:
                        Qx, Cx, sigx, mux, ok, det = peel_check(rows, C, D, x)
                        # structural: is the peeled D exactly a 3-antichain with C_x != 0?
                        Dx = (1 << len(Qx)) - 1 ^ Cx
                        struct = (bin(Dx).count("1") == 3 and Cx != 0
                                  and G.rel_within(Qx, Dx)[1] == 0)
                        if ok and struct:
                            k1ok += 1
                        else:
                            k1bad += 1
                            print("K1 FAIL n=%d P=%s C=%d x=%d struct=%s det=%s"
                                  % (n, rows, C, x, struct, det))
                elif r == 1:    # V3 -> K2 ; chain bottom = the element with a lower in D
                    # in V3 (a<b, c incomparable to both): the bottom a is the one
                    # whose up-set inside D is nonempty
                    bot = None
                    for x in el:
                        if any((x != y) and (rows[y] >> x & 1) for y in el):
                            bot = x
                    if bot is None:
                        continue
                    if not below_all_C(rows, C, bot):
                        continue
                    k2n += 1
                    Q = W.insert_below(rows, C)
                    Qx = W.strip(Q, {bot})
                    kept = [i for i in range(n + 1) if i != bot]
                    idx = {v: k for k, v in enumerate(kept)}
                    Cx = 0
                    for i in range(n + 1):
                        if ((C >> i & 1) or i == bot) and i != bot:
                            Cx |= 1 << idx[i]
                    # the peeled cone is C u {b} where b is the element above bot inside D
                    for y in el:
                        if y != bot and (rows[y] >> bot & 1):
                            Cx |= 1 << idx[y]
                    Dx = (1 << len(Qx)) - 1 ^ Cx
                    if bin(Dx).count("1") == 2 and G.rel_within(Qx, Dx)[1] == 0:
                        k2ok += 1
        print("   ... n=%d  %.1fs" % (n, time.time() - t0))
    print("\nK1  3-antichain windows with an element below all of C, |P| <= %d : %d"
          % (PMAX, k1n))
    print("    of these with TWO such elements (G2 hypothesis): %d ; grid-tight: %d"
          % (k1two, k1grid))
    print("    sigma vectors of those:", [(tuple(str(f) for f in k), v)
                                          for k, v in sorted(k1sig.items(), key=lambda u: -u[1])])
    print("    PEEL crux  sigma_x(y) = lam_Q(x,y)  on every such window : %d ok / %d fail"
          % (k1ok, k1bad))
    print("\nK2  V3 windows whose chain bottom is below all of C : %d ; peel gives an"
          " exact 2-antichain window : %d" % (k2n, k2ok))
    print("wall %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 7)