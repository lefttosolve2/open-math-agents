"""Desk 10 -- W1: R2.anti2-delta DESCENT rig (killer-pair legidity census).

Route (hand-off TOWER-R2FINAL-20261206 §8.1 + §8.3): a window is KILLED by a
band-landing pair of Q = P + z.  The desk-9 residue R2.anti2-delta = windows whose
only killers are CD pairs (d,c) with c NON-minimal in P, where the desk-9
prefix-legidity lemma (Thm 1.2, c minimal) does not justify the count bound.

This rig tests the DESCENT replacement.  Two all-n legidity sources exist for an
exit pair (d,c), d in D, c in C, d perp c:

  (PL1) c minimal in P          =>  N_P(c<d) >= LEs(P\{d,c})      [desk 9 Thm 1.2]
  (PL2) d isolated in P (↓d=↑d=0) =>  N_P(c<d) >= LEs(P\d) >= LEs(P\{d,c})
        proof: P = P' ⊔ {d} disjoint union; inserting d into an extension of P'
        at any of the n−pos_{P'}(c)... positions after c is legal: every extension
        of P' admits >= 1 insertion slot strictly after c, giving an injection
        LE(P') -> {extensions of P with c before d};  LEs(P') = LEs(P\d) >= L(d,c).
        (generalizes to: d minimal-and-maximal in P\X for the peel X = ↓c,
         i.e. the PEEL CHAIN: ↓c ⊆ {elements not above d}).

DESCENT census per star-sieved anti2 window (D = {a perp b}, C != 0):
  * band-landing killers of Q, labelled DD / z / CD(d,c) / CC(c,c')
  * CD killer justification: PL1 (c min in P) / PL2 (d isolated) / UNJUSTIFIED
  * exact count face: N_P(c<d) vs LEs(P\d) vs L(d,c) for every CD killer
  * peel statistic for UNJUSTIFIED ones:  |↓c ∩ D|, |↓c ∩ C|, defect
Expected:  UNJUSTIFIED = 0  (R2.anti2-delta closes: every kill is justified by
PL1+PL2, both theorems, plus CC-tilt kills counted separately).
Usage: python w10_anti2.py [N] [deepcap89] [deepcap10]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import in_band
from w9_anti2 import sub, pop
from w10_cert import les, rel_set

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def classify_window(rows, D, s, up, PNcache):
    """Return dict of kill-justification data for one star-sieved anti2 window."""
    n = len(rows)
    full = s["full"]
    mu, upc, eP = s["mu"], s["upc"], s["eP"]
    M = mu[D]
    el = [i for i in range(n) if D >> i & 1]
    a, b = el
    C = full ^ D
    Q = W.insert_below(rows, C)
    Qt, QN, _, _ = F.pair_counts_fast(Q)
    rel = rel_set(Q)
    band = []
    for x in range(len(Q)):
        for y in range(x + 1, len(Q)):
            if (x, y) in rel or (y, x) in rel:
                continue
            if in_band(QN[x][y], Qt):
                tag = lambda t: ("D" if t < n and D >> t & 1 else
                                 ("z" if t == n else "C"))
                band.append((tag(x) + tag(y), x, y, QN[x][y], Qt))
    info = dict(n=n, rows=list(rows), D=bin(D), mu=M, band=band,
                jdd=0, jz=0, jpl1=0, jpl2=0, unjust=0, cc=0, jcctwin=0,
                pl2_face=[], unjust_detail=[])
    anyjust = False
    for (cls, x, y, num, den) in band:
        if cls in ("DD", "zD", "Dz"):
            info["jdd" if cls == "DD" else "jz"] += 1
            anyjust = True
        elif cls in ("CC",):
            info["cc"] += 1
            if rows[x] == rows[y] and up[x] == up[y]:
                info["jcctwin"] += 1
        elif cls in ("CD", "DC"):
            d, cc = (x, y) if cls == "CD" else (y, x)
            L = les(rows, full & ~((1 << d) | (1 << cc)))
            Ncd = PNcache[cc][d]
            iso = (rows[d] == 0 and up[d] == 0)
            cmin = (rows[cc] == 0)
            rec = dict(d=d, c=cc, L=L, N=Ncd, cminP=cmin, iso=iso,
                       Edpred=pop(rows[cc] & D), Cdpred=pop(rows[cc] & C),
                       Nd=les(rows, full & ~(1 << d)))
            ok1 = cmin and Ncd >= L
            ok2 = iso and Ncd >= les(rows, full & ~(1 << d)) >= L
            if cmin:
                info["jpl1"] += 1
                anyjust = True
            elif iso:
                info["jpl2"] += 1
                anyjust = True
                if Ncd < les(rows, full & ~(1 << d)) or \
                        les(rows, full & ~(1 << d)) < L:
                    info["pl2_face"].append(rec)
            else:
                info["unjust"] += 1
                if len(info["unjust_detail"]) < 6:
                    info["unjust_detail"].append(rec)
    info["anyjust"] = anyjust
    info["only_cc"] = (not anyjust) and info["cc"] > 0
    info["no_killer"] = len(band) == 0
    return info


def main(N=9, cap89=12000, cap10=1500):
    t0 = time.time()
    R = dict(windows=0, deep=0, killed=0, no_killer=0,
             just_dd=0, just_z=0, just_pl1=0, just_pl2=0, cc_only=0,
             cc_twinwin=0, cc_only_nontwin=0, cc_only_faces=[],
             windows_unjust_killer=0, pl2_chain_fail=0,
             unjust_windows=[], pl2_fail=[], bandpairs=0,
             cd_killers=0, cd_pl1=0, cd_pl2=0, cd_unjust=0,
             per_level={}, iso_killer_hist={})
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec = 2 * n
        nrec = len(data) // rec
        if n >= 10 and cap10:
            nrec = min(nrec, 150000)
        cnt = 0
        lvl = dict(win=0, deep=0, killed=0, unjust=0, cc_only=0)
        for off in range(0, nrec * rec, rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
            PNcache = None
            for D in idl:
                if pop(D) != 2:
                    continue
                el = [i for i in range(n) if D >> i & 1]
                a, b = el
                if (up[a] >> b & 1) or (up[b] >> a & 1):
                    continue
                C = full ^ D
                if not C:
                    continue
                M = mu[D]
                sv = True
                for r in el:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                        break
                if not sv:
                    continue
                R["windows"] += 1
                lvl["win"] += 1
                limit = 10 ** 9 if n <= 7 else (cap10 if n >= 10 else cap89)
                if lvl["deep"] >= limit:
                    continue
                R["deep"] += 1
                lvl["deep"] += 1
                if PNcache is None:
                    _, PNcache, _, _ = F.pair_counts_fast(rows)
                info = classify_window(rows, D, s, up, PNcache)
                R["bandpairs"] += len(info["band"])
                R["cd_killers"] += info["jpl1"] + info["jpl2"] + info["unjust"]
                R["cd_pl1"] += info["jpl1"]
                R["cd_pl2"] += info["jpl2"]
                R["cd_unjust"] += info["unjust"]
                if info["jdd"]:
                    R["just_dd"] += 1
                if info["jz"]:
                    R["just_z"] += 1
                if info["jpl1"]:
                    R["just_pl1"] += 1
                if info["jpl2"]:
                    R["just_pl2"] += 1
                if info["only_cc"]:
                    R["cc_only"] += 1
                    if info["jcctwin"] == 0:
                        R["cc_only_nontwin"] += 1
                        if len(R["cc_only_faces"]) < 12:
                            R["cc_only_faces"].append(
                                (n, list(rows), bin(D), info["band"]))
                if info["jcctwin"]:
                    R["cc_twinwin"] += 1
                if info["no_killer"]:
                    R["no_killer"] += 1
                    print("ANTI2-SURVIVOR", n, rows, bin(D), flush=True)
                if info["unjust"] and not info["anyjust"] and not info["cc"]:
                    R["windows_unjust_killer"] += 1
                    if len(R["unjust_windows"]) < 20:
                        R["unjust_windows"].append(
                            (n, list(rows), bin(D), info["band"],
                             info["unjust_detail"]))
                if info["pl2_face"]:
                    R["pl2_chain_fail"] += len(info["pl2_face"])
                    if len(R["pl2_fail"]) < 12:
                        R["pl2_fail"].append((n, list(rows), bin(D),
                                              info["pl2_face"]))
                iso = 1 if (rows[a] == 0 and up[a] == 0) else 0
                iso += 1 if (rows[b] == 0 and up[b] == 0) else 0
                R["iso_killer_hist"][str(iso)] = R["iso_killer_hist"].get(
                    str(iso), 0) + 1
                if info["anyjust"] or info["cc"]:
                    R["killed"] += 1
                lvl["killed"] += 1 if (info["anyjust"] or info["cc"]) else 0
                lvl["unjust"] += 1 if info["unjust"] and not info["anyjust"] else 0
                lvl["cc_only"] += 1 if info["only_cc"] else 0
        R["per_level"][str(n)] = lvl
        print("level %d done: %s s  %s" % (n, round(time.time() - t0, 1),
                                           json.dumps(lvl)), flush=True)
    print(json.dumps({k: v for k, v in R.items() if not isinstance(v, list)},
                     indent=1))
    print("unjust_windows:", json.dumps(R["unjust_windows"][:6], default=str))
    print("pl2_fail:", json.dumps(R["pl2_fail"][:6], default=str))
    print("iso_killer_hist:", json.dumps(R["iso_killer_hist"]))
    print("per_level:", json.dumps(R["per_level"]))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w10-anti2-%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9,
         int(sys.argv[2]) if len(sys.argv) > 2 else 12000,
         int(sys.argv[3]) if len(sys.argv) > 3 else 1500)
