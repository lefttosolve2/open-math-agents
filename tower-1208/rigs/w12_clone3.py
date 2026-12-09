"""Desk 12 -- W12 clone3: clone-peel census of the 83 uncovered faces,
census-INDEPENDENT: for every twin-clone peel (P0, D0) compute the parent
window's star-sieve status, the mapped pair's margins/(BP)/twin/C6-coverage,
and the mu-ladder ratio.  Answers route 2: are the uncovered faces
clone-reducible to covered parents?
Usage: python w12_clone3.py
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub
from w7_shape import in_band
from w12_clone2 import audit, pair_stats
from fractions import Fraction as FR

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def star_ok(rows, D):
    s = prep(rows)
    mu, upc = s["mu"], s["upc"]
    M = mu[D]
    for r in [i for i in range(len(rows)) if D >> i & 1]:
        if in_band(mu[D & ~upc[r]], M):
            return False
    return True


def main():
    tw = time.time()
    unc = json.load(open(os.path.join(OUT,
                                      "w12-faces-OUTPUT.json")))["uncovered"]
    res = dict(uncovered=len(unc), peels=0, parent_star=0, parent_naive=0,
               parent_pair_band=0, parent_pair_covered=0, parent_pair_bp=0,
               parent_pair_bpfail=0, parent_k2=0, parent_k1=0,
               parent_k3=0, equal_thirds=0, mu_ratios={}, faces_all_peel=[],
               faces_ct_parent=0, faces_no_ct_parent=0, per_face={})
    seen = set()
    for u in unc:
        rows = tuple(u["rows"])
        Dbin = u["Dbin"]
        n = u["n"]
        D = int(Dbin, 2)
        full = (1 << n) - 1
        C = full ^ D
        x, y = u["pair"]
        cidx = [i for i in range(n) if C >> i & 1]
        clones = [(cidx[a], cidx[b])
                  for a in range(len(cidx)) for b in range(a + 1, len(cidx))
                  if rows[cidx[a]] == rows[cidx[b]]
                  and not (rows[cidx[a]] >> cidx[b] & 1)
                  and not (rows[cidx[b]] >> cidx[a] & 1)]
        fk = (u["fn"], u["fi"])
        seen.add(fk)
        ok_ct = False
        recs = []
        for (w, w2) in clones:
            for drop in (w, w2):
                if drop in (x, y):
                    continue
                res["peels"] += 1
                mask = full ^ (1 << drop)
                keep = [i for i in range(n) if mask >> i & 1]
                pos = {e2: q for q, e2 in enumerate(keep)}
                r0 = sub(rows, mask)
                D0 = sum(1 << pos[i] for i in range(n) if D >> i & 1)
                d0 = audit(r0, bin(D0))
                k0 = d0["k"]
                res["parent_k%d" % (k0 if k0 <= 3 else 3)] += 1
                st = star_ok(r0, D0)
                if st:
                    res["parent_star"] += 1
                Q0 = W.insert_below(r0, d0["C"])
                naive0, _, _, _ = F.fast_has_interior(Q0)
                if naive0:
                    res["parent_naive"] += 1
                if k0 == 2 and 3 * d0["e"] == d0["M"] \
                        and 3 * d0["inc"][1] == d0["M"]:
                    res["equal_thirds"] += 1
                ps = pair_stats(d0, pos[x], pos[y])
                if ps["ct"]:
                    res["parent_pair_band"] += 1
                    ok_ct = True
                if ps["twin"] or ps["cert"]:
                    res["parent_pair_covered"] += 1
                if ps["bp"]:
                    res["parent_pair_bp"] += 1
                else:
                    res["parent_pair_bpfail"] += 1
                r = FR(u["M"], d0["M"])
                res["mu_ratios"][str(r)] = res["mu_ratios"].get(str(r), 0) + 1
                recs.append(dict(drop=drop, k0=k0, star=st, naive=naive0,
                                 mu0=d0["M"], mu=u["M"], ratio=str(r),
                                 stats={k2: v for k2, v in ps.items()
                                        if k2 != "lamP"},
                                 lamP0=ps["lamP"]))
        res["per_face"]["%s#%d" % (fk[0], fk[1])] = recs
        key = fk
        if key not in [t for t in res["faces_all_peel"]]:
            res["faces_all_peel"].append(key)
        if ok_ct:
            res["faces_ct_parent"] += 1
        else:
            res["faces_no_ct_parent"] += 1
    print(json.dumps({k2: v for k2, v in res.items()
                      if not isinstance(v, (list, dict))}, indent=1))
    print("mu ratios:", json.dumps(res["mu_ratios"], sort_keys=True))
    print("distinct faces:", len(seen))
    json.dump(res, open(os.path.join(OUT, "w12-clone3-OUTPUT.json"), "w"),
              default=str)
    print("elapsed %.2f s  door %d" % (time.time() - tw, int(time.time())))


if __name__ == "__main__":
    main()
