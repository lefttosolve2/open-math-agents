"""Desk GAMMA (20261207) -- structure faces for the 3-antichain window.

Faces:
  H1  the sigma=2/3 core: every 3-antichain window (|D| = 3, C != 0) at |P| <= PMAX
      with sigma(a)=sigma(b)=sigma(c)=2/3 : count, and:
        - are a,b,c literal twins w.r.t. C  (U_a = U_b = U_c, U_x = up(x) cap C)?
        - are the D-pairs at 1/2 (the 3-antichain corner balance)?
        - is p = lam_P(a,b) = 1/2 and q = lam_{P\\c}(a,b) = 1/2 ?
  H2  the kappa structure:  sigma(a)=sigma(b)=sigma(c)=2/3  <=>  e = 2E+12c  AND
      A_a - 2E_bc = A_b - 2E_ac = A_c - 2E_ab =: kappa   (checked both ways)
  H3  twins vs sigma: over ALL 3-antichain windows, cross-tab
      (U_a=U_b=U_c) x (sigma symmetric / sigma all 2/3 / grid)
  H4  the sigma vector symmetry: how often is sigma(a)=sigma(b)=sigma(c)?
  H5  arithmetic obstruction: enumerate integer tuples (kappa,u,v,w,c) with
      A_x = kappa + 2*E(other two) >= E_xy >= c >= 1, e = 2E+12c,
      and ask whether the pair equation  lam_Q(a,b) = 2/3  has a solution
      with p,q in (0,1)  ->  if yes, the balance is NOT a consequence of the
      corner arithmetic (the analogue of TO WER-ALPHA1 sec 5.3).
Usage: python w17b_faces.py [PMAX]
"""
import sys, time
from fractions import Fraction
import w15r2_quant2 as W
import w17_gamma as G

ONE3 = Fraction(1, 3)
TWO3 = Fraction(2, 3)


def uppermask(rows, C, x):
    n = len(rows)
    u = 0
    for j in range(n):
        if (C >> j & 1) and (rows[j] >> x & 1):
            u |= 1 << j
    return u


def H1(PMAX=7):
    tot23 = twins = bal = pq = 0
    rows_out = []
    for n in range(1, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3 or G.rel_within(rows, D)[1] != 0:
                    continue
                sig, mu = W.sigma_vector(rows, C, idl, e)
                sv = tuple(sig[i] for i in sorted(sig))
                if sv != (TWO3, TWO3, TWO3):
                    continue
                tot23 += 1
                x, A, E, cc, eP, mm = G.masses3(rows, C, idl, e)
                a, b, c3 = x
                U = [uppermask(rows, C, t) for t in x]
                tw = (U[0] == U[1] == U[2])
                twins += tw
                kappa = [A[0] - 2 * E[2], A[1] - 2 * E[1], A[2] - 2 * E[0]]
                Q = W.insert_below(rows, C)
                Eq, Nq = W.pair_counts_scatter(Q)
                lam_ab = Fraction(Nq[a][b] if a < b else Nq[b][a], Eq)
                if a < b:
                    lam_ab = Fraction(Nq[a][b], Eq)
                else:
                    lam_ab = Fraction(Nq[b][a], Eq)
                bal += (lam_ab == Fraction(1, 2))
                # p, q
                Ep, Np = W.pair_counts_scatter(rows)
                p = Fraction(Np[min(a, b)][max(a, b)], Ep)
                rows_c = W.strip(rows, {c3})
                Ec, Nc = W.pair_counts_scatter(rows_c)
                kept = [i for i in range(n) if i != c3]
                idx = {v: k for k, v in enumerate(kept)}
                ia, ib = idx[min(a, b)], idx[max(a, b)]
                q = Fraction(Nc[ia][ib], Ec)
                pq += (p == Fraction(1, 2) and q == Fraction(1, 2))
                rows_out.append((n, rows, C, tuple(U), tuple(A), tuple(E), cc,
                                 kappa, str(lam_ab), str(p), str(q), tw))
    print("H1  sigma all = 2/3 on 3-antichain windows |P| <= %d : %d" % (PMAX, tot23))
    print("    a,b,c literal twins (U_a=U_b=U_c)                    : %d" % twins)
    print("    lam_Q(a,b) = 1/2                                      : %d" % bal)
    print("    p = lam_P(a,b) = 1/2 AND q = lam_{P\\c}(a,b) = 1/2     : %d" % pq)
    print("    e = 2E+12c   : %d / %d" % (sum(1 for r in rows_out
                                          if r[5] is not None and
                                          G.e_sub(r[1], [i for i in range(r[0]) if (r[2] >> i & 1)]) is not None),
                                       tot23))
    for r in rows_out:
        n, rows, C, U, A, E, cc, kappa, lam, p, q, tw = r
        print("    n=%d P=%s C=%d U=%s A=%s E=%s c=%d kappa=%s lam_ab=%s p=%s q=%s twin=%s"
              % (n, rows, C, U, A, E, cc, kappa, lam, p, q, tw))
    return tot23, twins, bal


def H2(PMAX=7):
    """sigma all 2/3  <=>  e = 2E+12c and the kappa equalities"""
    a1 = a2 = bad1 = bad2 = 0
    for n in range(1, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3 or G.rel_within(rows, D)[1] != 0:
                    continue
                sig, mu = W.sigma_vector(rows, C, idl, e)
                sv = tuple(sig[i] for i in sorted(sig))
                s23 = (sv == (TWO3, TWO3, TWO3))
                x, A, E, cc, eP, mm = G.masses3(rows, C, idl, e)
                k1 = A[0] - 2 * E[2]
                k2 = A[1] - 2 * E[1]
                k3 = A[2] - 2 * E[0]
                condA = (eP == 2 * (E[0] + E[1] + E[2]) + 12 * cc)
                condB = (k1 == k2 == k3)
                pred = condA and condB
                if s23:
                    a1 += 1
                    if not pred:
                        bad1 += 1
                        print("    H2 counterexample? P=%s C=%d sigma=%s e=%d 2E+12c=%d k=%s"
                              % (rows, C, [str(v) for v in sv], eP,
                                 2 * (E[0] + E[1] + E[2]) + 12 * cc, (k1, k2, k3)))
                else:
                    a2 += 1
                    if pred:
                        bad2 += 1
                        print("    H2 converse counterexample? P=%s C=%d sigma=%s"
                              % (rows, C, [str(v) for v in sv]))
    print("H2  sigma=(2/3,2/3,2/3)  <=>  [e = 2E+12c  and  A_a-2E_bc = A_b-2E_ac = A_c-2E_ab]")
    print("    windows with sigma=(2/3)^3 : %d ; of these without the arithmetic predicate : %d"
          % (a1, bad1))
    print("    windows without             : %d ; of these WITH  the arithmetic predicate : %d"
          % (a2, bad2))
    return bad1 + bad2


def H3(PMAX=7):
    """cross-tab: twins x sigma-symmetric x sigma-all-2/3"""
    ct = {}
    for n in range(1, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3 or G.rel_within(rows, D)[1] != 0:
                    continue
                sig, mu = W.sigma_vector(rows, C, idl, e)
                sv = tuple(sig[i] for i in sorted(sig))
                x = [i for i in range(n) if D >> i & 1]
                U = [uppermask(rows, C, t) for t in x]
                tw = (U[0] == U[1] == U[2])
                sym = (sv[0] == sv[1] == sv[2])
                all23 = (sv == (TWO3, TWO3, TWO3))
                key = ("twin" if tw else "nontwin",
                       "sym" if sym else "asym",
                       "all2/3" if all23 else "-")
                ct[key] = ct.get(key, 0) + 1
    print("H3  cross-tab on all 3-antichain windows |P| <= %d" % PMAX)
    for k in sorted(ct, key=lambda k: -ct[k]):
        print("    %-8s %-5s %-7s : %d" % (k[0], k[1], k[2], ct[k]))
    return ct


def H5(KMAX=6):
    """arithmetic obstruction to closing the D-pair in a 3-antichain window from the
       sigma-system alone.  Admissible tuples: integers c>=1, u,v,w >= c,
       kappa with A_x = kappa+2E >= E >= c,  e = 2E+12c,  mu = 3(kappa+2E+6c).
       Under that system the pair equation is
         (2E+12c) p + (kappa+2u) q = RHS,   p = lam_P(a,b), q = lam_{P\\c}(a,b),
       with RHS = kappa+3u+2v+2w+9c for lam_Q(a,b) = 2/3, and RHS = u+3c for 1/3,
       and RHS = (kappa+4u+2v+2w+12c)/2 for the balance lam_Q(a,b) = 1/2.
       Count tuples on which each equation is solvable with p,q in (0,1)."""
    n_sol = {TWO3: 0, ONE3: 0, Fraction(1, 2): 0}
    n_tot = 0
    ex = {TWO3: [], ONE3: [], Fraction(1, 2): []}
    for c in range(1, KMAX + 1):
        for u in range(c, KMAX + 1):
            for v in range(c, KMAX + 1):
                for w in range(c, KMAX + 1):
                    E = u + v + w
                    for kappa in range(-2 * KMAX, 4 * KMAX + 1):
                        A = [kappa + 2 * w, kappa + 2 * v, kappa + 2 * u]
                        if min(A) < max(u, v, w):
                            continue                    # A_x >= E_xy
                        e = 2 * E + 12 * c
                        mu = 3 * (kappa + 2 * E + 6 * c)
                        if mu <= 0:
                            continue
                        n_tot += 1
                        rhs = {TWO3: kappa + 3 * u + 2 * v + 2 * w + 9 * c,
                               ONE3: u + 3 * c,
                               Fraction(1, 2): Fraction(kappa + 4 * u + 2 * v + 2 * w + 12 * c, 2)}
                        for tgt in (TWO3, ONE3, Fraction(1, 2)):
                            found = False
                            for pnum in range(1, 60):
                                p = Fraction(pnum, 60)
                                if kappa + 2 * u == 0:
                                    continue
                                q = (rhs[tgt] - e * p) / (kappa + 2 * u)
                                if 0 < q < 1:
                                    found = True
                                    break
                            if found:
                                n_sol[tgt] += 1
                                if len(ex[tgt]) < 3:
                                    ex[tgt].append((c, u, v, w, kappa, A, e, mu,
                                                    str(p), str(q)))
    print("H5  arithmetic obstruction (3-antichain sigma-system), admissible tuples : %d" % n_tot)
    for tgt in (TWO3, ONE3, Fraction(1, 2)):
        print("    equation for lam_Q(a,b) = %-4s solvable with p,q in (0,1) : %d / %d"
              % (tgt, n_sol[tgt], n_tot))
    for tgt in (TWO3, ONE3, Fraction(1, 2)):
        for z in ex[tgt]:
            print("    witness lam=%s c=%d u=%d v=%d w=%d kappa=%d A=%s e=%d mu=%d p=%s q=%s"
                  % ((str(tgt),) + z))
    return n_sol


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    t0 = time.time()
    H1(PMAX)
    print()
    H2(PMAX)
    print()
    H3(PMAX)
    print()
    H5(6)
    print("wall %.1fs" % (time.time() - t0))