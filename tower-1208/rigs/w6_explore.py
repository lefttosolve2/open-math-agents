"""Desk 6 -- structure of every naive-tight one-minimum insertion Q = P + z.

For every poset P of order n (exhaustive bin) and every ideal D of P (C = P\D,
Q = P + z below C), decide naive-tightness of Q exactly and record, when Q is
naive-tight:
    |D|, D shape, Gamma/e, mu/e, star values lambda_Q(z,r),
    P's interior pairs and their movement, whether Q is a tower.

Also records, for every (P,D) with P interior, whether Q is naive at all
(the (W) hypotheses), and the *reason* for failure otherwise.

Usage: python w6_explore.py <n> [limit]
"""
import sys, time, json, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep
from fractions import Fraction

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def shape(rows, D):
    """rough isomorphism-free shape label of the induced subposet on D."""
    n = len(rows)
    el = [i for i in range(n) if D >> i & 1]
    if len(el) == 0:
        return "empty"
    if len(el) == 1:
        return "pt"
    rel = 0
    for a in el:
        for b in el:
            if rows[b] >> a & 1:
                rel += 1
    if rel == 0:
        return "antichain%d" % len(el)
    # chain?
    ups = F.closure_up(rows)
    ch = True
    for a in el:
        for b in el:
            if a < b and not (ups[a] >> b & 1):
                pass
    # count comparable pairs
    comp = 0
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if (ups[a] >> b & 1) or (ups[b] >> a & 1):
                comp += 1
    if comp == len(el) * (len(el) - 1) // 2:
        return "chain%d" % len(el)
    if len(el) == 3 and rel == 1:
        return "V3"
    return "mixed%d_%drel" % (len(el), rel)


def survey(n, limit=None):
    P = W.read_bin(W.LVL.format(n), n)
    stat = dict(pairs=0, naive=0, hyp=0, hyp_tower=0, counter=0, naive_nontower=0)
    hyp = []       # (P,D) with Q naive and P interior
    naive_all = [] # every naive Q record
    maxD_hyp = 0
    t0 = time.time()
    for pi, rows in enumerate(P):
        if limit and pi >= limit:
            break
        s = prep(rows)
        full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
        pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
        for D in idl:
            stat["pairs"] += 1
            M = mu[D]
            Gam = M - eP
            # star filter
            ok = True
            stars = {}
            t = D
            while t:
                b = t & -t
                r = b.bit_length() - 1
                t ^= b
                num = mu[D & ~upc[r]]
                stars[r] = (num, M)
                if 3 * num > M and 3 * num < 2 * M:
                    ok = False
            if not ok:
                continue
            C = full ^ D
            Q = W.insert_below(rows, C)
            naive, interior, T, Nm = F.fast_has_interior(Q, want_pairs=False)
            if not naive:
                continue
            stat["naive"] += 1
            tw, types = tl.is_tower(Q)
            if not tw:
                stat["naive_nontower"] += 1
                print("NAIVE NON-TOWER", n, tuple(rows), bin(D), flush=True)
            rec = dict(n=n, rows=list(rows), D=D, Dsz=bin(D).count("1"),
                       shape=shape(rows, D), e=eP, mu=M, Gam=Gam,
                       Gam_over_e=str(Fraction(Gam, eP)) if eP else "?",
                       stars={str(r): "%d/%d" % (a, M) for r, (a, M0) in stars.items()},
                       tower=tw, types=types,
                       Pint=[(u, v, "%d/%d" % (a, b)) for (u, v, a, b) in pint])
            naive_all.append(rec)
            if pint:
                stat["hyp"] += 1
                maxD_hyp = max(maxD_hyp, rec["Dsz"])
                if tw:
                    stat["hyp_tower"] += 1
                else:
                    stat["counter"] += 1
                    print("W COUNTEREXAMPLE", n, tuple(rows), bin(D), flush=True)
                hyp.append(rec)
        if (pi + 1) % 20000 == 0:
            print("  n=%d %d/%d  %.0fs" % (n, pi + 1, len(P), time.time() - t0), flush=True)
    dt = time.time() - t0
    print("n=%d pairs=%d naive=%d hyp=%d hyp_tower=%d counter=%d nontower=%d  maxD_hyp=%d  %.1fs"
          % (n, stat["pairs"], stat["naive"], stat["hyp"], stat["hyp_tower"],
             stat["counter"], stat["naive_nontower"], maxD_hyp, dt))
    return stat, hyp, naive_all


if __name__ == "__main__":
    n = int(sys.argv[1])
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else None
    stat, hyp, naive_all = survey(n, lim)
    json.dump(dict(stat=stat, hyp=hyp, naive=naive_all),
              open(os.path.join(OUT, "w6-explore%d.json" % n), "w"), indent=0)
    print("\n--- naive-tight Q by |D| and D shape ---")
    from collections import Counter
    cD = Counter((r["Dsz"], r["shape"]) for r in naive_all)
    for k in sorted(cD):
        print("  |D|=%d %-12s %d" % (k[0], k[1], cD[k]))
    print("\n--- (W) hypotheses (P interior) ---")
    for r in hyp:
        print("  n=%d D=%s |D|=%d shape=%s Gam/e=%s mu/e=%s tower=%s types=%s Pint=%s stars=%s"
              % (r["n"], bin(r["D"]), r["Dsz"], r["shape"], r["Gam_over_e"],
                 str(Fraction(r["mu"], r["e"])), r["tower"], r["types"], r["Pint"], r["stars"]))
