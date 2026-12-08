r"""Desk A0K, face Z5 (2026-12-07): the general-k pair mixture (Lemma M-k-pair).

For D a k-element antichain ideal of P, C = P\D nonempty filter, Q = P + z,
m(S) = |S|! e(P\S) over S <= D, mu = sum m = e(Q).  For an incomparable pair (u,v) of D:
  mu * lam_Q(u,v) = 1       * sum_{S: u in S, v notin S} m(S)
                  + 0       * sum_{S: v in S, u notin S} m(S)
                  + (1/2)   * sum_{S: u,v in S} m(S)
                  +         sum_{S: u,v notin S} m(S) * lam_{P\S}(u,v)
(the pair is decided inside the ideal S, inside the induced filter P\S, or by the S-side).
lam_{P\S}(u,v) = N_{P\S}[u][v]/e(P\S) via the induced-subposet DP (induced_pair_N).
Checked against DIRECT Q pair counts for every antichain window at |P| <= NMAX.
For k = 3 this is desk G's M3ab verbatim (e*lam_P + A_c*lam_{P-c} + A_a + 2E_ac + E_ab + 3c).
Usage: python w21_pairmix.py [NMAX]
"""
import sys, time
from fractions import Fraction
import w21_a0k as A


def run(NMAX=7):
    t0 = time.time()
    n_w = 0
    n_p = 0
    bad = 0
    byk = {}
    for n in range(3, NMAX + 1):
        for rows in A.read_bin(n):
            full = (1 << n) - 1
            e_tab, ideals, LO, UP, lo_of = A.tables(rows)
            idflag = bytearray(1 << n)
            for J in ideals:
                idflag[J] = 1
            for Dmask in range(1, 1 << n):
                k = bin(Dmask).count("1")
                if k < 3:
                    continue
                if any(LO[i] & Dmask for i in range(n) if (Dmask >> i) & 1):
                    continue
                if not idflag[Dmask]:
                    continue
                C = full ^ Dmask
                if C == 0:
                    continue
                el = [i for i in range(n) if (Dmask >> i) & 1]
                mass = {}
                mu = 0
                for T in A.submasks(Dmask):
                    v = A.FACT[bin(T).count("1")] * e_tab[full ^ T]
                    mass[T] = v
                    mu += v
                sig, pairs, E, Q, tbQ = A.direct_window(rows, C, want_pairs=True)
                n_w += 1
                byk[k] = byk.get(k, 0) + 1
                for (u, v), f in pairs.items():
                    n_p += 1
                    tot = 0
                    for S, m in mass.items():
                        ub = (S >> u) & 1
                        vb = (S >> v) & 1
                        if ub and not vb:
                            tot += m
                        elif vb and not ub:
                            tot += 0
                        elif ub and vb:
                            tot += Fraction(m, 2)
                        else:
                            M = full ^ S                     # induced filter P\S
                            Nuv = A.induced_pair_N(e_tab, lo_of, LO, M, u, v)
                            tot += Fraction(m * Nuv, e_tab[M])
                    if Fraction(tot, mu) != f:
                        bad += 1
                        if bad <= 5:
                            print("  MISMATCH n=%d P=%s C=%d pair=(%d,%d) mix=%s direct=%s"
                                  % (n, rows, C, u, v, Fraction(tot, mu), f))
        print("   ... n=%d  %.1fs" % (n, time.time() - t0))
    print("\nZ5  general-k pair mixture vs direct Q pair counts: %d windows, %d D-pairs,"
          " %d mismatches  (windows by k: %s)" % (n_w, n_p, bad, sorted(byk.items())))
    print("wall %.1fs" % (time.time() - t0))
    return bad


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
