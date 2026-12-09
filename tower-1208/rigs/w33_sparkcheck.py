"""Desk T cross-check door (20261208): SPARK's hard-core rows, re-derived at my own door.

Input (READ-ONLY): C:/Users/user/1f916-contribution/muse-share/hardcore-search-relabeled.json
(11 kappa-balanced real-boundary windows, |P| <= 8, with twin_pair conventions and residuals).
GP841: every number printed here comes from my own rig: w18.dp_all on his `down` rows, my own
C1/kappa machinery (w33_stroke functions).  Checks per row:
  - D = the 3 minima of P, ascending; twin pair equal up-masks on C; the middle element
  - kappa_a = kappa_b = kappa_c (his ka,kb,kc)
  - residual = e - 2E - 12c (his residual)
  - real boundary minima count (his n_min_cp)
  - my stroke book: |A|,|B|,|C'|,|OUT|, Min&A, Min&OUT, m0..m3, P2, MB, MC2/MB2, G = 12c - F
Writes only w33_sparkcheck.py + w33-sparkcheck-OUTPUT.txt.
"""
import sys, os, json
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w33_stroke as T
import w29_census as W

SPARK = "C:/Users/user/1f916-contribution/muse-share/hardcore-search-relabeled.json"


def bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def main():
    d = json.load(open(SPARK))
    print("SPARK hard-core rows: %d   his residuals %s   (memo residuals %s ; extras %s)"
          % (len(d["hardcore"]), sorted(set(h["residual"] for h in d["hardcore"])),
             d["memo_residuals"], d["found_not_in_memo"]))
    print("his totals: %s" % json.dumps(d["totals"]))
    ok = Counter()
    for h in d["hardcore"]:
        rows = tuple(h["down"])
        n = h["n"]
        e, idl, up = w18.dp_all(rows)
        full = (1 << n) - 1
        C = full ^ (1 << h["D"][0] | 1 << h["D"][1] | 1 << h["D"][2])
        x, y, mid = h["twin_pair"][0], h["twin_pair"][1], h["odd"]
        # label mapping: my convention is twin = (pos0,pos2), asymmetry pair (pos0,pos1);
        # map (x, y, mid) -> my (a', c', b') so twin_ac sees x==y
        tri = (x, mid, y)
        ux, uy = up[x] & C, up[y] & C
        twin = (ux == uy)
        cc = e[C]
        eP = e[full]
        Ax, Ay, Am = e[full ^ (1 << x)], e[full ^ (1 << y)], e[full ^ (1 << mid)]
        Exy, Exm, Eym = (e[full ^ (1 << x) ^ (1 << y)], e[full ^ (1 << x) ^ (1 << mid)],
                         e[full ^ (1 << y) ^ (1 << mid)])
        kap = (Ax - 2 * Eym, Ay - 2 * Exm, Am - 2 * Exy)
        res = eP - 2 * (Exy + Exm + Eym) - 12 * cc
        Mn = [i for i in range(n) if rows[i] == 0]
        rec = W.build(rows, C, tri)
        rec["cc"] = cc
        rec["e"] = eP
        rec["n"] = n
        T._EARR[rows] = e
        A, B, Cp, OUT = T.reg(rec)
        MinC, MinA, MinB, MinCp, MinOUT = T.minsets(rec)
        m = T.masses(rec)[0]
        P2 = T.P2_of(rec)
        MB1 = MC1 = MB2 = MC2 = 0
        for mm in MinA:
            LA, LB, LC = T.layers(rec, mm)
            MB1 += sum(T.eC_del(rec, [mm, z]) for z in LB)
            MC1 += sum(T.eC_del(rec, [mm, z]) for z in LC)
            MB2 += sum(T.ePm(rec, [1, 2], [mm, z]) for z in LB)
            MC2 += sum(T.ePm(rec, [0, 2], [mm, z]) for z in LC)
        book = T.ledgerbook(rec)
        print("  res=%-6d n=%d pair=%s odd=%d D=%s"
              % (h["residual"], n, tuple(h["twin_pair"]), h["odd"], tuple(h["D"])))
        print("      mine: twin %s  kap %s (his %s,%s,%s)  residual %d (his %d)  "
              "e %d (his %d)  E %d (his %d)  c %d (his %d)  |Min&Cp'| %d (his n_min_cp %d)"
              % (twin, kap, h["ka"], h["kb"], h["kc"], res, h["residual"], eP, h["e"],
                 Exy + Exm + Eym, h["E"], cc, h["c"], len(MinCp), h["n_min_cp"]))
        print("      book: |A|=%d |B|=%d |Cp|=%d |OUT|=%d  Min&A=%d Min&B=%d Min&Cp=%d Min&OUT=%d"
              "  m=%s  P2=%d MB1=%d MC1=%d MB2=%d MC2=%d  G(12c-F)=%d  |Min(P)|=%d"
              % (T.szs(A), T.szs(B), T.szs(Cp), T.szs(OUT), len(MinA), len(MinB), len(MinCp),
                 len(MinOUT), m, P2, MB1, MC1, MB2, MC2, book["G"], len(Mn)))
        ok["rows"] += 1
        ok["twin"] += twin
        ok["kap"] += (kap[0] == kap[1] == kap[2] == h["ka"])
        ok["res"] += (res == h["residual"])
        ok["eEc"] += (eP == h["e"] and Exy + Exm + Eym == h["E"] and cc == h["c"])
        ok["mincp"] += (len(MinCp) == h["n_min_cp"])
        ok["X1fail"] += (1 if MinB else 0)
        ok["MinAempty"] += (1 if not MinA else 0)
        ok["Aempty"] += (1 if T.szs(A) == 0 else 0)
        ok["Dminima"] += (tuple(Mn) == tuple(h["D"]))
        ok["law2"] += (2 * MC2 == 3 * MB2)
        ok["coexist"] += (P2 > 0 and (MB1 or MC1))
        ok["a2proper"] += (T.szs(A) >= 2 and (B or Cp))
    print("MATCH TALLY: %s" % dict(sorted(ok.items())))


if __name__ == "__main__":
    main()
