"""Desk 7 -- SHAPE LAW census rig (seed 2 + seed 1 machine checks).

For every poset P of order 2..N (lvl bins), every nonzero ideal D:
  * classify D iso-shape (|D|<=4 by relation-count signature)
  * STAR sieve: sigma(r) = mu(D\\up(r))/mu(D) not in (1/3,2/3) for all r in D
  * CHAIN squeeze census: star-pass for chain D with |D|>=3   (expect 0)
  * ANTI2 census: star-pass for D = 2-antichain with C != 0    (expect 0)
  * PD lemma check on every naive Q: for every incomparable a,b in D:
        max(sigma(a),sigma(b)) > 2/3                            (expect 0 fails)
  * full Q naive test for star-pass D with |D|<=4, record shape + invariants
  * (W)-context: flag naive Q whose P has an interior pair

Prints the EXHAUSTIVE SHAPE TABLE for |D|<=4 + sieve census counts.
Usage: python w7_shape.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def d_shape(rows, D, up):
    el = [i for i in range(len(rows)) if D >> i & 1]
    k = len(el)
    if k == 0:
        return "empty"
    if k == 1:
        return "pt"
    rel = sum(1 for ii, a in enumerate(el) for b in el[ii + 1:]
              if (up[a] >> b & 1) or (up[b] >> a & 1))
    if k == 2:
        return "chain2" if rel == 1 else "antichain2"
    if k == 3:
        return {0: "antichain3", 1: "pt+pair3", 2: "V3shape3", 3: "chain3"}.get(rel, "?3")
    if k == 4:
        return {0: "antichain4", 6: "chain4"}.get(rel, "d4-rel%d" % rel)
    return "d%d-rel%d" % (k, rel)


def is_chain(D, rows, up):
    el = [i for i in range(len(rows)) if D >> i & 1]
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if not ((up[a] >> b & 1) or (up[b] >> a & 1)):
                return False
    return True


def in_band(num, den):
    return 3 * num > den and 3 * num < 2 * den


def main(N=8):
    t0 = time.time()
    tab = {}          # (|P|, shape) -> dict(starpass, naive, naive_Pint)
    census = dict(posets=0, ideals=0, starpass=0, starpass_chain3=0,
                  starpass_anti2C=0, naiveQ=0, naiveQ_Pint=0,
                  naive_d3=0, naive_anti2C=0,
                  PD_fails=[], chain3_stars=[], anti2_stars=[])
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        rec = 2 * n
        data = open(path, "rb").read()
        for off in range(0, len(data), rec):
            rows = struct.unpack("<%dH" % n, data[off:off + rec])
            rows = tuple(rows)
            census["posets"] += 1
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
            up = F.closure_up(rows)
            for D in idl:
                if D == 0:
                    continue
                census["ideals"] += 1
                M = mu[D]
                k = bin(D).count("1")
                sh = d_shape(rows, D, up)
                sv = True
                stars = {}
                t = D
                while t:
                    b = t & -t
                    r = b.bit_length() - 1
                    t ^= b
                    num = mu[D & ~upc[r]]
                    stars[r] = num
                    if in_band(num, M):
                        sv = False
                if sv:
                    census["starpass"] += 1
                    if is_chain(D, rows, up) and k >= 3:
                        census["starpass_chain3"] += 1
                        if len(census["chain3_stars"]) < 20:
                            census["chain3_stars"].append(
                                (n, tuple(rows), bin(D), {r: "%d/%d" % (v, M)
                                 for r, v in stars.items()}))
                    el = [i for i in range(n) if D >> i & 1]
                    if k == 2 and sh == "antichain2" and (full ^ D):
                        census["starpass_anti2C"] += 1
                        if len(census["anti2_stars"]) < 20:
                            census["anti2_stars"].append(
                                (n, tuple(rows), bin(D),
                                 {r: "%d/%d" % (v, M) for r, v in stars.items()}))
                    key = (n, sh)
                    d = tab.setdefault(key, dict(starpass=0, naive=0, naive_Pint=0))
                    d["starpass"] += 1
                    C = full ^ D
                    Q = W.insert_below(rows, C)
                    naive, qint, Tq, qN = F.fast_has_interior(Q, want_pairs=False)
                    if naive:
                        census["naiveQ"] += 1
                        d["naive"] += 1
                        if pint:
                            census["naiveQ_Pint"] += 1
                            d["naive_Pint"] += 1
                        if k >= 3:
                            census["naive_d3"] += 1
                            print("NAIVE |D|>=3", n, rows, bin(D), sh, flush=True)
                        if k == 2 and sh == "antichain2" and C:
                            census["naive_anti2C"] += 1
                            print("NAIVE anti2 C!=0", n, rows, bin(D), flush=True)
                        # PD lemma check on naive Q
                        for ii, a in enumerate(el):
                            for b in el[ii + 1:]:
                                if (up[a] >> b & 1) or (up[b] >> a & 1):
                                    continue
                                sa, sb = stars[a] / M, stars[b] / M
                                if max(sa, sb) <= 2 / 3 + 1e-12:
                                    census["PD_fails"].append(
                                        (n, tuple(rows), bin(D), a, b,
                                         "%d/%d" % (stars[a], M),
                                         "%d/%d" % (stars[b], M)))
    print("== SHAPE TABLE (n=|P|, shape) starpass/naive/naivePint ==")
    for key in sorted(tab):
        print("  n=%2d %-12s starpass=%6d naive=%4d naivePint=%4d"
              % (key[0], key[1], tab[key]["starpass"], tab[key]["naive"],
                 tab[key]["naive_Pint"]))
    print("== CENSUS n<=%d ==" % N)
    for key in ("posets", "ideals", "starpass", "starpass_chain3",
                "starpass_anti2C", "naiveQ", "naiveQ_Pint", "naive_d3",
                "naive_anti2C"):
        print("  %-16s %s" % (key, census[key]))
    print("  PD_fails:", len(census["PD_fails"]))
    for f in census["PD_fails"][:10]:
        print("   ", f)
    print("  chain3 star-pass samples:", json.dumps(census["chain3_stars"][:6]))
    print("  anti2C star-pass samples:", json.dumps(census["anti2_stars"][:6]))
    json.dump(dict(tab={str(k): v for k, v in tab.items()}, census=dict(
        {k: v for k, v in census.items() if k != "PD_fails"},
        PD_fails=census["PD_fails"][:50])),
        open(os.path.join(OUT, "w7-shape-table.json"), "w"))
    print("elapsed %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
