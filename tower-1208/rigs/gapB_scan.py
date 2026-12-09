"""GAP B scan: exhaustive n=3..9 (all posets), exactly two minima.

For every poset with |Min| = 2: classify; if naive (no pair strictly inside
(1/3,2/3)), check the two-minima normal form (N) of the tower memo:

  after orienting so that lambda(a,b) <= 1/2 (a = 'small' minimum):
     p = lambda(a,b) = 1/3 exactly,
     b < r for every r in R = Q - {a,b},
     there is c in R with c < r for every r in R - {c},
     a < r for every r in R - {c}, and a incomparable with c.

Also dumps the A/B/Min(R) anatomy for the naive ones and, for the non-naive
ones with |Min(R)| >= 2, the interior pair closest to 1/2 (to study why they fail).

Output: gapB-scan.json  (+ printed summary).
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter

def minR_structure(rows, a, b):
    n = len(rows); R = tl.relset(rows)
    others = [i for i in range(n) if i not in (a, b)]
    idx = {r: k for k, r in enumerate(others)}
    sub = [0] * len(others)
    for r in others:
        m = 0
        for s in others:
            if (s, r) in R:
                m |= 1 << idx[s]
        sub[idx[r]] = m
    return sub, others

def anatomy(rows, a, b):
    n = len(rows); R = tl.relset(rows)
    others = [i for i in range(n) if i not in (a, b)]
    A = [r for r in others if (a, r) in R]
    B = [r for r in others if (b, r) in R]
    sub, _ = minR_structure(rows, a, b)
    mnR, _ = tl.minmax(sub) if sub else ([], [])
    mnR = [others[k] for k in mnR]
    Ma = [r for r in mnR if (b, r) not in R]   # minima of R not above b -> minimal in Q-a
    Mb = [r for r in mnR if (a, r) not in R]
    return dict(A=A, B=B, C=[r for r in others if r in A and r in B],
                P=[r for r in others if r in A and r not in B],
                Qs=[r for r in others if r in B and r not in A],
                minR=mnR, Ma=Ma, Mb=Mb, aBelowR=all((a, r) in R for r in others),
                bBelowR=all((b, r) in R for r in others))

def normal_form(rows, a, b):
    """Check (N) with 'a' the isolated point and 'b' the chain bottom."""
    n = len(rows); R = tl.relset(rows)
    others = [i for i in range(n) if i not in (a, b)]
    bB = all((b, r) in R for r in others)
    inc = [r for r in others if (a, r) not in R and (r, a) not in R]
    below = [r for r in others if (a, r) in R]
    if not bB or len(inc) != 1 or len(below) != len(others) - 1:
        return False, dict(bB=bB, ninc=len(inc), nbelow=len(below), m=len(others))
    c = inc[0]
    cBelow = all((c, r) in R for r in others if r != c)
    return cBelow, dict(bB=bB, ninc=1, nbelow=len(below), m=len(others), c=c, cBelow=cBelow)

def main(nmax=9):
    t0 = time.time()
    out = dict(by_n={}, naive_details=[], multR_stats=Counter(), failures=[])
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        stat = dict(nposets=len(P), twomin=0, naive=0, naive_ok=0, multR=0)
        for p in P:
            mn, _ = tl.minmax(p)
            if len(mn) != 2:
                continue
            stat["twomin"] += 1
            c = tl.classify(p)
            if not c["naive"]:
                # study the failure anatomy when Min(R) >= 2
                a0, b0 = mn
                an = anatomy(p, a0, b0)
                if len(an["minR"]) >= 2:
                    out["multR_stats"][n] += 1
                continue
            stat["naive"] += 1
            a0, b0 = mn
            T, N = c["T"], c["N"]
            # orient so lam(a,b) <= 1/2
            if 2 * N[a0][b0] <= T:
                a, b = a0, b0
            else:
                a, b = b0, a0
            p_ab = N[a][b] / T
            ok, why = normal_form(p, a, b)
            an = anatomy(p, a, b)
            rec = dict(n=n, rows=list(p), T=T, N_ab=N[a][b], p=p_ab, ok_normal=ok,
                       why={k: v for k, v in why.items()},
                       anatomy={k: v for k, v in an.items()},
                       minR=len(an["minR"]), Ma=len(an["Ma"]), Mb=len(an["Mb"]))
            out["naive_details"].append(rec)
            if ok and 3 * N[a][b] == T:
                stat["naive_ok"] += 1
            else:
                out["failures"].append(rec)
        out["by_n"][n] = stat
        print(f"n={n}: posets={stat['nposets']} |Min|=2:{stat['twomin']} naive:{stat['naive']} "
              f"normal-form-ok:{stat['naive_ok']} (time {time.time()-t0:.1f}s)", flush=True)
    print("\nmultR stats (|Min|=2, NOT naive, |Min(R)|>=2), by n:", dict(sorted(out["multR_stats"].items())))
    # anatomy summary of naive ones
    cnt = Counter()
    for rec in out["naive_details"]:
        cnt[(rec["n"], rec["minR"], rec["Ma"], rec["Mb"], rec["T"], rec["N_ab"])] += 1
    print("\nnaive |Min|=2 anatomy (n, |Min R|, |Ma|, |Mb|, T, N_ab): count")
    for k, v in sorted(cnt.items()):
        print("  ", k, v)
    print("\nfailures:", len(out["failures"]))
    json.dump(out, open(r"C:\Users\user\shop4\data\tower-lemma-1206\gapB-scan.json", "w"), default=str)
    print("total time %.1fs" % (time.time() - t0))

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
