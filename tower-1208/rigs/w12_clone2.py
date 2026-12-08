"""Desk 12 -- W12 clone2: clone-peel census of the 83 uncovered CT-drift faces
against the FULL chain-window face ladder (levels 6..10 censuses).

Peel:  w' in C twin-clone (down(w')==down(w), up(w')==up(w), w,w' incomparable),
P0 = P \\ {w'} , same window Dbin.  Parent census membership is checked against
EVERY face type in w10-chain3-{6,7,8,9,10}.json (cc_nontwin_faces, delta_faces,
noband, hard_faces).  For parents found: CT-drift + coverage (twin/C6) of the
same pair in the parent, and mu0/mu ladder ratio (R-recursion factor 4).
Usage: python w12_clone2.py
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub
from w10_chain2 import le_all
from w9_chain2 import chain_mseq
from fractions import Fraction as FR

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
FILES = ["w10-chain3-6.json", "w10-chain3-7.json", "w10-chain3-8.json",
         "w10-chain3-9.json", "w10-chain3-10.json"]
KEYS = ["cc_nontwin_faces", "delta_faces", "noband", "hard_faces"]


def load_census():
    idx = {}
    for fn in FILES:
        try:
            d = json.load(open(os.path.join(OUT, fn)))
        except IOError:
            continue
        for key in KEYS:
            for fi, face in enumerate(d.get(key, []) or []):
                rows = tuple(face[1])
                Dbin = face[2]
                idx.setdefault((rows, Dbin), []).append((fn, key, fi, face))
    return idx


def audit(rows, Dbin):
    n = len(rows)
    full = (1 << n) - 1
    C = full ^ int(Dbin, 2)
    s = prep(rows)
    eP = s["eP"]
    LEv, up = le_all(rows)
    chain, _ = chain_mseq(rows, D, s["mu"]) if False else chain_mseq(
        rows, int(Dbin, 2), s["mu"])
    k = len(chain)
    inc = [LEv[full ^ sum(1 << y for y in chain[:r])] for r in range(k + 1)]
    M = sum(inc)
    _, PN, _, _ = F.pair_counts_fast(rows)
    Q = W.insert_below(rows, C)
    _, QN, _, _ = F.pair_counts_fast(Q)
    Gam = M - eP
    return dict(n=n, full=full, C=C, e=eP, M=M, inc=inc, chain=chain,
                LEv=LEv, PN=PN, QN=QN, k=k, rows=rows, Gam=Gam)


def pair_stats(d, x, y):
    M, e, inc, chain, LEv, rows, k, full = (d["M"], d["e"], d["inc"],
                                            d["chain"], d["LEv"], d["rows"],
                                            d["k"], d["full"])
    Gam = M - e
    Np, Nq = d["PN"][x][y], d["QN"][x][y]
    Ns = [Np]
    for r in range(1, k + 1):
        mask = full ^ sum(1 << z for z in chain[:r])
        sr = sub(rows, mask)
        keep = [i for i in range(d["n"]) if mask >> i & 1]
        pos = {e2: q for q, e2 in enumerate(keep)}
        _, NS, _, _ = F.pair_counts_fast(sr)
        Ns.append(NS[pos[x]][pos[y]])
    m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
    B1 = B2 = 0
    for r in range(1, k + 1):
        mask = full ^ sum(1 << z for z in chain[:r])
        b1 = LEv[rows[x] & mask] * LEv[mask & ~rows[x] & ~(1 << x)
                                          & ~(1 << y)]
        b2 = LEv[rows[y] & mask] * LEv[mask & ~rows[y] & ~(1 << x)
                                          & ~(1 << y)]
        for j in range(r + 1, k + 1):
            mj = full ^ sum(1 << z for z in chain[:j])
            b1 = max(b1, LEv[mj & ~(1 << y)])
            b2 = max(b2, LEv[mj & ~(1 << x)])
        B1 += b1
        B2 += b2
    cert = ((3 * Np - e) + 3 * B1 - Gam > 0 and
            (2 * e - 3 * Np) + 3 * B2 - Gam > 0)
    twin = FR(Np, e) == FR(1, 2)
    bpl = all(3 * Ns[r] >= inc[r] for r in range(k + 1))
    bph = all(3 * Ns[r] <= 2 * inc[r] for r in range(k + 1))
    return dict(m1=m1, m2=m2, twin=twin, cert=cert, ct=(m1 > 0 and m2 > 0),
                lamP=str(FR(Np, e)), bp=(bpl and bph), Np=Np, Nq=Nq,
                mu=M)


def main():
    tw = time.time()
    census = load_census()
    unc = json.load(open(os.path.join(OUT,
                                      "w12-faces-OUTPUT.json")))["uncovered"]
    res = dict(uncovered=len(unc), faces_with_clone=0, peels=0,
               parent_found=0, parent_ct=0, parent_covered=0,
               parent_bp=0, pair_in_parent_cc=0, clone_free=[],
               ladder_ratios={}, details=[])
    seen_faces = set()
    for u in unc:
        rows = tuple(u["rows"])
        Dbin = u["Dbin"]
        n = u["n"]
        full = (1 << n) - 1
        C = full ^ int(Dbin, 2)
        x, y = u["pair"]
        cidx = [i for i in range(n) if C >> i & 1]
        clones = [(cidx[a], cidx[b])
                  for a in range(len(cidx)) for b in range(a + 1, len(cidx))
                  if rows[cidx[a]] == rows[cidx[b]]
                  and not (rows[cidx[a]] >> cidx[b] & 1)
                  and not (rows[cidx[b]] >> cidx[a] & 1)]
        fk = (u["fn"], u["fi"])
        if clones:
            seen_faces.add(fk)
        got = False
        for (w, w2) in clones:
            for drop in (w, w2):
                if drop in (x, y):
                    continue
                res["peels"] += 1
                mask = full ^ (1 << drop)
                keep = [i for i in range(n) if mask >> i & 1]
                pos = {e2: q for q, e2 in enumerate(keep)}
                r0 = sub(rows, mask)
                D0 = sum(1 << pos[i] for i in range(n)
                         if int(Dbin, 2) >> i & 1)
                Dbin0 = bin(D0)
                hit = census.get((r0, Dbin0))
                if not hit:
                    continue
                res["parent_found"] += 1
                fn0, key0, fi0, face0 = hit[0]
                d0 = audit(r0, Dbin0)
                st = pair_stats(d0, pos[x], pos[y])
                if st["ct"]:
                    res["parent_ct"] += 1
                if st["twin"] or st["cert"]:
                    res["parent_covered"] += 1
                    got = True
                if st["bp"]:
                    res["parent_bp"] += 1
                ccl0 = face0[6] if key0 == "cc_nontwin_faces" else []
                if any((a == pos[x] and b == pos[y])
                       for (a, b, *_r) in ccl0):
                    res["pair_in_parent_cc"] += 1
                ratio = FR(u["M"], d0["mu"]) if d0["mu"] else None
                rk = str(ratio) if ratio else "na"
                res["ladder_ratios"][rk] = res["ladder_ratios"].get(rk, 0) + 1
                res["details"].append(dict(
                    face=[u["fn"], u["fi"], [x, y]], drop=drop,
                    parent=[fn0, key0, fi0], mu_parent=d0["mu"],
                    mu_child=u["M"], ratio=rk, parent_stats=st))
        if clones and not got:
            res["clone_free"].append([u["fn"], u["fi"], [x, y], u["lamP"],
                                      u["m1"], u["m2"]])
    res["faces_with_clone"] = len(seen_faces)
    print(json.dumps({k2: v for k2, v in res.items()
                      if not isinstance(v, (list, dict))}, indent=1))
    print("ladder ratios mu_child/mu_parent:",
          json.dumps(res["ladder_ratios"], sort_keys=True))
    print("clone_free:", len(res["clone_free"]))
    for c in res["clone_free"][:15]:
        print("  ", json.dumps(c))
    json.dump(res, open(os.path.join(OUT, "w12-clone2-OUTPUT.json"), "w"),
              default=str)
    print("elapsed %.2f s  door %d" % (time.time() - tw, int(time.time())))


if __name__ == "__main__":
    main()
