"""Desk GAMMA (20261207) -- identity faces for the 3-antichain window (|D| = 3,
D an antichain ideal, C = P\\D != 0).  Every identity below is checked on EVERY
such window at |P| <= NMAX, with Fractions, against INDEPENDENT pair counts of Q.

  I1  mu = e + A_a+A_b+A_c + 2(E_ab+E_ac+E_bc) + 6c   ==  e(Q)  (direct DP)
  I2  sigma(a) = (e + A_b + A_c + 2E_bc)/mu            ==  lam_Q(z,a) (direct)
      (the three-ideal form of the star formula; equivalently Lemma M3 in x = z)
  I3  Lemma M3: mu*lam_Q(a,b) = e*p + A_c*q + A_a + 2E_ac + E_ab + 3c
  I4  [sigma(a)=2/3, given e = 2E+12c]  <=>  2A_a = A_b+A_c+4E_bc-2E_ab-2E_ac
  I5  sigma(a)=sigma(b)=sigma(c)  <=>  A_a-2E_bc = A_b-2E_ac = A_c-2E_ab
      (the kappa equalities), given e = 2E+12c
  I6  A0-3 face: sigma(x) > 1/3 for every x in D   (count of violations)
  I7  the balance: sigma=(2/3)^3  =>  every D-pair at 1/2  (count)
Usage: python w17e_ident.py [NMAX]
"""
import sys, time
from fractions import Fraction
import w15r2_quant2 as W
import w17_gamma as G

ONE3 = Fraction(1, 3)
TWO3 = Fraction(2, 3)


def run(NMAX=8):
    t0 = time.time()
    n_win = 0
    bad = {k: 0 for k in ("I1", "I2", "I3", "I4", "I5")}
    a0 = 0
    n23 = 0
    bal = 0
    nq = 0
    for n in range(1, NMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count("1") != 3 or G.rel_within(rows, D)[1] != 0:
                    continue
                x, A, E, cc, eP, mu = G.masses3(rows, C, idl, e)
                a, b, c3 = x
                n_win += 1
                Q = W.insert_below(rows, C)
                EQ, NQ = W.pair_counts_scatter(Q)
                # I1
                if mu != EQ:
                    bad["I1"] += 1
                # I2 : sigma from the three-ideal sum vs direct
                s_a = Fraction(eP + A[1] + A[2] + 2 * E[2], mu)
                    # sigma(a) = (e + A_b + A_c + 2E_bc)/mu
                lam_za = Fraction(NQ[n][a], EQ)   # lam_Q(z,a) ; z has index n in Q
                if s_a != lam_za:
                    bad["I2"] += 1
                # I3
                Ep, Np = W.pair_counts_scatter(rows)
                p = Fraction(Np[min(a, b)][max(a, b)], Ep)
                rows_c = W.strip(rows, {c3})
                Ec, Nc = W.pair_counts_scatter(rows_c)
                kept = [k for k in range(n) if k != c3]
                idx = {v: k for k, v in enumerate(kept)}
                q = Fraction(Nc[idx[min(a, b)]][idx[max(a, b)]], Ec)
                lhs = mu * Fraction(NQ[min(a, b)][max(a, b)], EQ)
                rhs = eP * p + A[2] * q + A[0] + 2 * E[1] + E[0] + 3 * cc
                if lhs != rhs:
                    bad["I3"] += 1
                # I4, I5
                e_eq = (eP == 2 * sum(E) + 12 * cc)
                s23_a = (3 * (eP + A[1] + A[2] + 2 * E[2]) == 2 * mu)
                pred4 = (2 * A[0] == A[1] + A[2] + 4 * E[2] - 2 * E[0] - 2 * E[1])
                if e_eq and (s23_a != pred4):
                    bad["I4"] += 1
                k1 = A[0] - 2 * E[2]
                k2 = A[1] - 2 * E[1]
                k3 = A[2] - 2 * E[0]
                sig = [Fraction(eP + A[1] + A[2] + 2 * E[2], mu),
                       Fraction(eP + A[0] + A[2] + 2 * E[1], mu),
                       Fraction(eP + A[0] + A[1] + 2 * E[0], mu)]
                sym = (sig[0] == sig[1] == sig[2])
                if e_eq and (sym != (k1 == k2 == k3)):
                    bad["I5"] += 1
                # I6
                if any(s <= ONE3 for s in sig):
                    a0 += 1
                qz = all(s in (ONE3, TWO3) for s in sig)
                if qz:
                    nq += 1
                if sig == [TWO3, TWO3, TWO3]:
                    n23 += 1
                    if Fraction(NQ[min(a, b)][max(a, b)], EQ) * 2 == 1:
                        bal += 1
        print("   ... n=%d  %d windows  %.1fs" % (n, n_win, time.time() - t0))
    print("\nI-CENSUS 3-antichain windows |P| <= %d : %d" % (NMAX, n_win))
    print("    I1 mu = e(Q)                        failures %d" % bad["I1"])
    print("    I2 sigma(a) = 3-ideal sum = lam_Q    failures %d" % bad["I2"])
    print("    I3 Lemma M3 mixture identity        failures %d" % bad["I3"])
    print("    I4 sigma(a)=2/3 <=> the A-equation  failures %d" % bad["I4"])
    print("    I5 sigma symmetric <=> kappa equal  failures %d" % bad["I5"])
    print("    I6 A0-3  sigma(x) <= 1/3            occurrences %d" % a0)
    print("    quantized sigma %d ; sigma=(2/3)^3 %d ; of those D-pair at 1/2 %d"
          % (nq, n23, bal))
    print("wall %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)