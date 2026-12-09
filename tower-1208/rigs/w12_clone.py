"""Desk 12 -- W12 clone peel: is every CT-drift face clone-reducible to a
covered (twin/C6-certified) face?

Clone-of-top peel (R2 memo 2):  w' in C is a TOP CLONE of w in C if
  w != w',  w and w' incomparable in P,  down(w') == down(w),  up(w') == up(w)
  (twin clone: the clone lands in C, the window D is unchanged).
Peeled face P0 = P \\ {w'} (rows reindexed), same Dbin.
For each uncovered CT-drift face and each CC pair, peel every clone element
w' NOT in {x,y}; report whether (P0, Dbin) is in the face census (both json
files), whether the pair survives as a killer pair in the parent, and its
coverage class there.  Also the m-sequence shape (chain_mseq) comparison
R-shape:  mu0 -> mu  growth factor check.
Usage: python w12_clone.py
"""
import sys, json, time, os
from math import gcd
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub, pop
from w10_chain2 import le_all
from w9_chain2 import chain_mseq
from fractions import Fraction as FR

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
FILES = ["w10-chain3-9.json", "w10-chain3-10.json"]


def load_faces():
    idx = {}
    for fn in FILES:
        d = json.load(open(os.path.join(OUT, fn)))
        for fi, face in enumerate(d.get("cc_nontwin_faces", [])):
            n, rows, Dbin, mm, M, bandlist, ccl = face
            idx[(tuple(rows), Dbin)] = (fn, fi, face)
    return idx


def ct_data(rows, Dbin):
    """return (M, e, inc, chain, LEv, PN, QN, posC, eC, NC) for face audit"""
    n = len(rows)
    rows = tuple(rows)
    D = int(Dbin, 2)
    full = (1 << n) - 1
    C = full ^ D
    s = prep(rows)
    eP = s["eP"]
    LEv, up = le_all(rows)
    chain, _ = chain_mseq(rows, D, s["mu"])
    k = len(chain)
    inc = [LEv[full ^ sum(1 << y for y in chain[:r])] for r in range(k + 1)]
    _, PN, _, _ = F.pair_counts_fast(rows)
    Q = W.insert_below(rows, C)
    Qt, QN, _, _ = F.pair_counts_fast(Q)
    M = sum(inc)
    return dict(M=M, e=eP, inc=inc, chain=chain, LEv=LEv, PN=PN, QN=QN,
                C=C, full=full, k=k, n=n, rows=rows)


def cert_pair(d, x, y):
    """desk-11 C6 certificate + twin flag + margins"""
    M, e, inc, chain, LEv = d["M"], d["e"], d["inc"], d["chain"], d["LEv"]
    k, full, rows = d["k"], d["full"], d["rows"]
    Gam = M - e
    Np = d["PN"][x][y]
    Nq = d["QN"][x][y]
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
        dn1 = rows[x] & mask
        b1 = LEv[dn1] * LEv[mask & ~dn1 & ~(1 << x) & ~(1 << y)]
        dn2 = rows[y] & mask
        b2 = LEv[dn2] * LEv[mask & ~dn2 & ~(1 << x) & ~(1 << y)]
        for j in range(r + 1, k + 1):
            mj = full ^ sum(1 << z for z in chain[:j])
            b1 = max(b1, LEv[mj & ~(1 << y)])
            b2 = max(b2, LEv[mj & ~(1 << x)])
        B1 += b1
        B2 += b2
    cert1 = (3 * Np - e) + 3 * B1 - Gam
    cert2 = (2 * e - 3 * Np) + 3 * B2 - Gam
    twin = FR(Np, e) == FR(1, 2)
    return dict(m1=m1, m2=m2, twin=twin, cert=(cert1 > 0 and cert2 > 0),
                lamP=str(FR(Np, e)), Np=Np, Nq=Nq)


def main():
    tw = time.time()
    faces = load_faces()
    unc = json.load(open(os.path.join(OUT, "w12-faces-OUTPUT.json")))["uncovered"]
    res = dict(uncovered=len(unc), peels_tried=0, parent_in_census=0,
               parent_covered=0, parent_ct_ok=0, parent_pair_survives=0,
               no_clone=0, ct_fail=[], seeds=[], clone_free=[])
    seen = set()
    for u in unc:
        key = (u["fn"], u["fi"], tuple(u["pair"]))
        rows = tuple(u["rows"])
        Dbin = u["Dbin"]
        n = u["n"]
        full = (1 << n) - 1
        C = full ^ int(Dbin, 2)
        x, y = u["pair"]
        cidx = [i for i in range(n) if C >> i & 1]
        clones = []
        for a in range(len(cidx)):
            for b in range(a + 1, len(cidx)):
                p, q = cidx[a], cidx[b]
                if rows[p] == rows[q] and not (rows[p] >> q & 1) \
                        and not (rows[q] >> p & 1):
                    clones.append((p, q))
        got = False
        for (w, wprime) in clones:
            for drop in (w, wprime):
                if drop in (x, y):
                    continue
                res["peels_tried"] += 1
                mask = full ^ (1 << drop)
                keep = [i for i in range(n) if mask >> i & 1]
                pos = {e2: q2 for q2, e2 in enumerate(keep)}
                r0 = sub(rows, mask)
                D0 = int(Dbin, 2)
                key0 = (tuple(r0), Dbin)
                if key0 not in faces:
                    continue
                res["parent_in_census"] += 1
                d0 = ct_data(r0, Dbin)
                x0, y0 = pos[x], pos[y]
                cp = cert_pair(d0, x0, y0)
                if cp["m1"] > 0 and cp["m2"] > 0:
                    res["parent_ct_ok"] += 1
                if cp["twin"] or cp["cert"]:
                    res["parent_covered"] += 1
                    got = True
                # does the pair appear in the parent's CC list at all?
                _, fi0, face0 = faces[key0]
                ccl0 = face0[6]
                if any((a == x0 and b == y0) or (a == y0 and b == x0)
                       for (a, b, *_rest) in ccl0):
                    res["parent_pair_survives"] += 1
                res["seeds"].append(dict(u_key=[u["fn"], u["fi"], u["pair"]],
                                         drop=drop, twin_of=[w, wprime],
                                         parent=[faces[key0][0],
                                                 faces[key0][1],
                                                 list(r0), Dbin],
                                         cp={k2: v for k2, v in cp.items()
                                             if k2 != "lamP"},
                                         lamP0=cp["lamP"],
                                         mu0=d0["M"], mu=u["M"]))
        if not clones:
            res["no_clone"] += 1
        if not got:
            res["clone_free"].append([u["fn"], u["fi"], u["pair"], u["lamP"],
                                      u["m1"], u["m2"], len(clones)])
    print(json.dumps({k2: v for k2, v in res.items()
                      if not isinstance(v, (list, dict))}, indent=1))
    print("clone_free (no peel to a covered parent):", len(res["clone_free"]))
    for c in res["clone_free"][:20]:
        print("  ", json.dumps(c))
    json.dump(res, open(os.path.join(OUT, "w12-clone-OUTPUT.json"), "w"),
              default=str)
    print("elapsed %.2f s  door %d" % (time.time() - tw, int(time.time())))


if __name__ == "__main__":
    main()
