"""Desk 5 -- validation:
 (V1) fast_has_interior vs tl.classify on every poset of order <= N (naive flag + T).
 (V2) the star prefilter is exact: for every (P,C) at |P| <= N, the prefilter's prune
      decision agrees with direct classification of Q (no prefilter).
 (V3) brute-force (P,C) enumeration at |P| <= N reproduces the sweep's counts with
      NO prefilter at all.
"""
import sys, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl

LVL = W.LVL


def v1(N=8):
    bad = 0
    cnt = 0
    for n in range(2, N + 1):
        for rows in W.read_bin(LVL.format(n), n):
            c = tl.classify(rows)
            ok, inter, T, Nm = F.fast_has_interior(rows, want_pairs=True)
            cnt += 1
            if ok != c["naive"] or T != c["T"]:
                bad += 1
                print("V1 MISMATCH", n, rows, ok, c["naive"], T, c["T"])
    print("V1 fast vs tl.classify: %d posets, %d mismatches" % (cnt, bad))
    return bad


def v2(N=6):
    """star prefilter exactness on all (P,C)"""
    bad = 0
    cnt = 0
    for n in range(2, N + 1):
        for rows in W.read_bin(LVL.format(n), n):
            full = (1 << n) - 1
            idl = F.ideals(rows)
            up = F.closure_up(rows)
            upc = [up[x] | (1 << x) for x in range(n)]
            ef = F.e_of_filters(rows, [full ^ D for D in idl])
            f = {J: F.e_of_ideals(rows, idl, up)[J] * ef[full ^ J] for J in idl}
            # mu by direct sum (small n: fine)
            mu = {D: sum(f[J] for J in idl if J & ~D == 0) for D in idl}
            for D in idl:
                C = full ^ D
                Q = W.insert_below(rows, C)
                cq = tl.classify(Q)
                M = mu[D]
                star_ok = True
                t = D
                while t:
                    b = t & -t
                    r = b.bit_length() - 1
                    t ^= b
                    if 3 * (M - mu[D & ~upc[r]]) > M:
                        star_ok = False
                        break
                cnt += 1
                if star_ok != cq["naive"]:
                    # star_ok True but Q not naive is FINE (prefilter only prunes);
                    # the error would be star_ok False but Q naive.
                    if cq["naive"]:
                        bad += 1
                        print("V2 PREFILTER UNSOUND", n, rows, C)
    print("V2 star prefilter soundness: %d (P,C) pairs, %d unsound prunes" % (cnt, bad))
    return bad


def v3(N=6):
    """full direct count, no prefilter"""
    stat = dict(pairs=0, naive=0, hyp=0, hyp_tower=0)
    for n in range(2, N + 1):
        for rows in W.read_bin(LVL.format(n), n):
            full = (1 << n) - 1
            Pin = None
            for C in [full ^ D for D in F.ideals(rows)]:
                Q = W.insert_below(rows, C)
                cq = tl.classify(Q)
                stat["pairs"] += 1
                if cq["naive"]:
                    stat["naive"] += 1
                    if Pin is None:
                        Pin = len(tl.classify(rows)["interior"]) > 0
                    if Pin:
                        stat["hyp"] += 1
                        tw, _ = tl.is_tower(Q)
                        if tw:
                            stat["hyp_tower"] += 1
                        else:
                            print("V3 COUNTEREXAMPLE", n, rows, C)
        print("V3 n=%d cumulative %s" % (n, stat), flush=True)
    return stat


if __name__ == "__main__":
    t0 = time.time()
    v1(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
    v2(int(sys.argv[2]) if len(sys.argv) > 2 else 6)
    v3(int(sys.argv[3]) if len(sys.argv) > 3 else 6)
    print("done %.1fs" % (time.time() - t0))
