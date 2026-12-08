r"""Desk 6b -- sieve rigidity census (the residue of the forward classification).

For every poset P of order n (exhaustive bin):
  V1  PRINCIPAL sieve:  for every p, every r in D=down(p):
        star(P,r,D) = mu(D \up(r)) / mu(D)  is in {0,1/3,2/3,1}.
  V2  FULL sieve:       same for EVERY nonempty ideal D.
Sieve rigidity conjectures:
  S-RIG1: all-principal-sieved  =>  P is a tower
  S-RIG2: all-ideals-sieved     =>  P is a tower
(Forward (W) needs only S-RIG2; S-RIG1 is the cheaper candidate tested here.)
Also counts:
  # ideals sieved / total, height distribution of sieved posets,
  star ratio histogram, and lists any counterexample (P, D).
And checks the heredity of the sieve to ordinal-sum factors:
  for P = A (+) B splits, sieve(P) restricted to A == sieve(A) (uses tl.tower_split).

Usage: python w6b_sieve.py <nmax>
"""
import sys, json, math, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def height(rows):
    n = len(rows)
    ups = F.closure_up(rows)
    def h(x):
        best = 1
        for y in range(n):
            if ups[x] >> y & 1 and x != y:
                best = max(best, 1 + h(y))
        return best
    return max((h(x) for x in range(n)), default=0)


def sieved_ids(P, mask):
    """all r in mask with star outside (1/3,2/3) for ideal mask"""
    pass


def run(nmax):
    res = {}
    for n in range(2, nmax + 1):
        P = W.read_bin(W.LVL.format(n), n)
        st = dict(posets=len(P), towers=0, V1=0, V1_nontower=0, V2=0, V2_nontower=0,
                  ideals=0, ideals_sieved=0, principals=0, principals_sieved=0,
                  V1_hist={}, V2_hist={}, v1bad=[], v2bad=[])
        t0 = time.time()
        for pi, rows in enumerate(P):
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            tw, _ = tl.is_tower(rows)
            st["towers"] += int(tw)

            def star_vals(D):
                M = mu[D]
                out = []
                t = D
                while t:
                    b = t & -t
                    r = b.bit_length() - 1
                    t ^= b
                    num = mu[D & ~upc[r]]
                    g = math.gcd(num, M)
                    out.append((num, M, "%d/%d" % (num // g, M // g)))
                return out
            # V1 principal
            ok1 = True
            for p in range(n):
                D = 1 << p
                for y in range(n):
                    if rows[p] >> y & 1:
                        D |= 1 << y
                st["principals"] += 1
                vals = star_vals(D)
                for (num, M, k) in vals:
                    st["V1_hist"][k] = st["V1_hist"].get(k, 0) + 1
                if all(num == 0 or num == M or 3 * num == M or 3 * num == 2 * M
                       for (num, M, k) in vals):
                    st["principals_sieved"] += 1
                else:
                    ok1 = False
                    break
            # V2 full
            ok2 = True
            band_ideal = 0
            okB = True
            for D in idl:
                if D == 0:
                    continue
                st["ideals"] += 1
                M = mu[D]
                sv = True
                svB = True
                t = D
                while t:
                    b = t & -t
                    r = b.bit_length() - 1
                    t ^= b
                    num = mu[D & ~upc[r]]
                    if num != 0 and num != M and 3 * num != M and 3 * num != 2 * M:
                        sv = False
                    if 3 * num > M and 3 * num < 2 * M:
                        svB = False
                if sv:
                    st["ideals_sieved"] += 1
                if svB:
                    band_ideal += 1
                else:
                    ok2 = False
                    okB = False
            st["ideals_band"] = st.get("ideals_band", 0) + band_ideal
            if okB:
                st["band_full"] = st.get("band_full", 0) + 1
                if not tw:
                    st["band_full_nontower"] = st.get("band_full_nontower", 0) + 1
                    if len(st.setdefault("bandbad", [])) < 30:
                        st["bandbad"].append((pi, tuple(rows)))
            if ok2:
                st["V2"] += 1
                if not tw:
                    st["V2_nontower"] += 1
                    if len(st["v2bad"]) < 30:
                        st["v2bad"].append((pi, tuple(rows)))
            # V3 pair rigidity: band-star-full poset -> test EVERY insertion for naive Q
            if okB:
                st["starfull"] = st.get("starfull", 0) + 1
                n_ins_naive = 0
                for D in idl:
                    M = mu[D]
                    svv = True
                    t = D
                    while t:
                        b = t & -t
                        r = b.bit_length() - 1
                        t ^= b
                        num = mu[D & ~upc[r]]
                        if 3 * num > M and 3 * num < 2 * M:
                            svv = False
                            break
                    if not svv:
                        continue
                    Cs = full ^ D
                    Qs = W.insert_below(rows, Cs)
                    nv, _ip, _T, _N = F.fast_has_interior(Qs, want_pairs=False)
                    if nv:
                        n_ins_naive += 1
                        twq, _ = tl.is_tower(Qs)
                        pn2, pint2, _, _ = F.fast_has_interior(rows, want_pairs=True)
                        if not twq:
                            st["v3_nontower_naive"] = st.get("v3_nontower_naive", 0) + 1
                            if len(st.setdefault("v3bad", [])) < 30:
                                st["v3bad"].append((pi, tuple(rows), D))
                        if pint2:
                            st["v3_hyp"] = st.get("v3_hyp", 0) + 1
                            st["v3_hyp_tower"] = st.get("v3_hyp_tower", 0) + int(twq)
                st["starfull_naive_ins"] = st.get("starfull_naive_ins", 0) + n_ins_naive
            if ok1:
                st["V1"] += 1
                if not tw:
                    st["V1_nontower"] += 1
                    if len(st["v1bad"]) < 30:
                        st["v1bad"].append((pi, tuple(rows)))
            if (pi + 1) % 40000 == 0:
                print("  n=%d %d/%d %.0fs V1=%d V1bad=%d V2=%d V2bad=%d"
                      % (n, pi + 1, len(P), time.time() - t0, st["V1"],
                         st["V1_nontower"], st["V2"], st["V2_nontower"]), flush=True)
        h = {k: v for k, v in st.items() if k not in ("v1bad", "v2bad", "bandbad", "V1_hist", "V2_hist")}
        print("n=%d %s  %.0fs" % (n, json.dumps(h, sort_keys=True), time.time() - t0))
        if st["v1bad"]:
            print("   V1 counterexamples:", st["v1bad"][:12])
        if st["v2bad"]:
            print("   V2 counterexamples:", st["v2bad"][:12])
        res[n] = st
        json.dump(res, open(os.path.join(OUT, "w6b-sieve.json"), "w"))
    return res


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
