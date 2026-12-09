r"""Desk 6b -- SIEVE RIGIDITY census, clean build (band criterion + pair rigidity).

For every poset P of order 2..nmax (exhaustive bins):
  band-sieved ideal D:  for all r in D:  sigma(r)=mu(D\up(r))/mu(D) NOT in (1/3,2/3).
  band_full P:          every nonempty ideal of P is band-sieved.
  (A) count band_full posets, split towers / non-towers   [S-RIG census]
  (B) for each band_full P: test EVERY insertion Q=P+z (all ideals D):
        count naive-tight Q; flag naive non-towers; count (W)-hypotheses
        (P interior) and check tower-ness.
Usage: python w6b_rig.py <nmax>
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(nmax=9):
    res = {}
    for n in range(2, nmax + 1):
        P = W.read_bin(W.LVL.format(n), n)
        st = dict(posets=len(P), towers=0, ideals=0, band_ideals=0,
                  band_full=0, band_full_tower=0, band_full_nontower=0,
                  bf_naive_ins=0, bf_hyp=0, bf_hyp_tower=0, bf_naive_nontower=0)
        bad = []
        t0 = time.time()
        for pi, rows in enumerate(P):
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            tw, _ = tl.is_tower(rows)
            st["towers"] += int(tw)
            band_full = True
            band_Ds = []
            for D in idl:
                if D == 0:
                    continue
                st["ideals"] += 1
                M = mu[D]
                sv = True
                t = D
                while t:
                    b = t & -t
                    r = b.bit_length() - 1
                    t ^= b
                    num = mu[D & ~upc[r]]
                    if 3 * num > M and 3 * num < 2 * M:
                        sv = False
                        break
                if sv:
                    st["band_ideals"] += 1
                    band_Ds.append(D)
                else:
                    band_full = False
            if band_full:
                st["band_full"] += 1
                st["band_full_tower"] += int(tw)
                if not tw:
                    st["band_full_nontower"] += 1
                    if len(bad) < 40:
                        bad.append(("BANDFULL-NONTOWER", n, tuple(rows)))
                pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
                for D in band_Ds:
                    C = full ^ D
                    Q = W.insert_below(rows, C)
                    nv, _ip, _T, _N = F.fast_has_interior(Q, want_pairs=False)
                    if not nv:
                        continue
                    st["bf_naive_ins"] += 1
                    twq, _ = tl.is_tower(Q)
                    if not twq:
                        st["bf_naive_nontower"] += 1
                        if len(bad) < 60:
                            bad.append(("BF-NAIVE-NONTOWER", n, tuple(rows), bin(D)))
                    if pint:
                        st["bf_hyp"] += 1
                        st["bf_hyp_tower"] += int(twq)
            if (pi + 1) % 40000 == 0:
                print("  n=%d %d/%d %.0fs bandfull=%d nontower=%d naiveIns=%d hyp=%d"
                      % (n, pi + 1, len(P), time.time() - t0, st["band_full"],
                         st["band_full_nontower"], st["bf_naive_ins"], st["bf_hyp"]),
                      flush=True)
        print("n=%d %s  %.0fs" % (n, json.dumps(st, sort_keys=True), time.time() - t0), flush=True)
        if bad:
            print("   BAD:", bad[:10], flush=True)
        res[n] = dict(st=st, bad=bad[:40])
        json.dump(res, open(os.path.join(OUT, "w6b-rig.json"), "w"))
    return res


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
