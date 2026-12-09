r"""Desk 6b -- |P| = 10 class-restricted sweep + forward-shape checks at |P| <= 10.

For every poset P of order 10 (2 567 284 from lvl10.bin) and every ideal D of P:
  star sieve  : all lambda_Q(z,r) = mu(D\up(r))/mu(D) outside (1/3,2/3)  [sound filter]
  Gamma sieve : budget filter of w5_sweep3 (sound)
  exact       : classify Q = P+z naive-tight; then record
     - D shape (empty / pt / chain2 / chain3+ / nonchain)   [C2/C3 check]
     - C = P\D is a tower                                   [sieve=>C tower check]
     - Q is a tower
     - the full Thm-4.1 package for every (W)-hypothesis
       (P interior): |D|=1, exactly one interior pair at 1/2, Gamma=e/2, mu=3e/2,
       star=2/3, C a tower, P = (2-antichain) (+) C' form.
Same checks are run at |P| = 9 in the same process (fast, gives the 9-row of the
faces table with the new C-side columns).

Also (all orders 2..10, in the same pass): the STAR SIEVE CENSUS --
  for every (P, nonempty ideal D): is every star mu(D\up(r))/mu(D) a member of
  {0,1/3,2/3,1} (exact integer test)?  Count sieved pairs; record the histogram
  of star ratios.  Sieve-rigidity conjecture (S-RIG):  if ALL nonempty ideals D
  of P are sieved then P is a tower.  Count counterexamples.

Usage: python w6b_order10.py <n> [chunk] [startpos]
Output: w6b-order10-partial.json (resumable), w6b-sieve<n>.json
"""
import sys, json, time, os, math
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep
from fractions import Fraction

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def chain_len(rows, D):
    n = len(rows)
    el = [i for i in range(n) if D >> i & 1]
    if not el:
        return 0
    ups = F.closure_up(rows)
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if not ((ups[a] >> b & 1) or (ups[b] >> a & 1)):
                return -1
    return len(el)


def run(n, chunk=2000, startpos=0):
    P = W.read_bin(W.LVL.format(n), n)
    stat = dict(pairs=0, star_pass=0, gamma_pass=0, naive=0, hyp=0, hyp_ok=0,
                counter=0, naive_nontower=0, naive_C_tower=0, naive_C_nontower=0,
                D_shapes={}, c2_bad=0, c3_bad=0,
                sieve_pairs=0, sieve_all_pass=0, sieve_all_pass_nontower=0,
                star_ratio_hist={})
    inst = []
    bad = []
    t0 = time.time()
    fout = os.path.join(OUT, "w6b-order10-partial%d.json" % n)
    if startpos > 0 and os.path.exists(fout):
        d = json.load(open(fout))
        stat, inst, startpos = d["stat"], d["inst"], d["cursor"]
        print("resume at", startpos, stat, flush=True)
    for pi in range(startpos, len(P)):
        rows = P[pi]
        s = prep(rows)
        full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
        pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
        # ---- sieve census for this poset: one pass over nonempty ideals
        full_sieve = True
        for D in idl:
            if D == 0:
                continue
            M = mu[D]
            sieved = True
            t = D
            while t:
                b = t & -t
                r = b.bit_length() - 1
                t ^= b
                num = mu[D & ~upc[r]]
                g = math.gcd(num, M)
                key = "%d/%d" % (num // g, M // g)
                hist = stat["star_ratio_hist"]
                hist[key] = hist.get(key, 0) + 1
                if num != 0 and num != M and 3 * num != M and 3 * num != 2 * M:
                    sieved = False
                    break
            stat["sieve_pairs"] += 1
            if sieved:
                stat["sieve_all_pass"] += 1
            else:
                full_sieve = False
        if full_sieve:
            twp, _ = tl.is_tower(rows)
            if not twp:
                stat["sieve_all_pass_nontower"] += 1
                bad.append(("SIEVE-NONTOWER", n, tuple(rows)))
        # ---- sweep
        for D in idl:
            stat["pairs"] += 1
            M = mu[D]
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
            stat["star_pass"] += 1
            if pint:
                Gam = M - eP
                survives = False
                for (u, v, num, den) in pint:
                    l = 3 * den * Gam
                    if l < (3 * num - den) * M or l < (2 * den - 3 * num) * M:
                        survives = True
                        break
                if survives:
                    continue
            stat["gamma_pass"] += 1
            C = full ^ D
            Q = W.insert_below(rows, C)
            naive, interior, T, Nm = F.fast_has_interior(Q, want_pairs=False)
            if not naive:
                continue
            stat["naive"] += 1
            tw, types = tl.is_tower(Q)
            keep = [i for i in range(n) if C >> i & 1]
            idx = {x: k for k, x in enumerate(keep)}
            Crows = tuple(sum((rows[x] >> z & 1) << idx[z] for z in keep) for x in keep)
            ctw, _ = tl.is_tower(Crows)
            k = chain_len(rows, D)
            shape = ("empty" if k == 0 else "pt" if k == 1 else
                     "chain2" if k == 2 else "chain3+" if k >= 3 else "nonchain")
            stat["D_shapes"][shape] = stat["D_shapes"].get(shape, 0) + 1
            if not tw:
                stat["naive_nontower"] += 1
                print("NAIVE NON-TOWER", n, tuple(rows), bin(D), flush=True)
            stat["naive_C_tower"] += int(ctw)
            if not ctw:
                stat["naive_C_nontower"] += 1
                print("NAIVE, C NOT TOWER", n, tuple(rows), bin(D), flush=True)
            if k >= 3:
                stat["c2_bad"] += 1
                bad.append(("C2", n, tuple(rows), bin(D)))
            if k < 0:
                stat["c3_bad"] += 1
                bad.append(("C3", n, tuple(rows), bin(D)))
            if pint:
                stat["hyp"] += 1
                okpack = (k == 1 and len(pint) == 1 and 2 * pint[0][2] == pint[0][3]
                          and 2 * (M - eP) == eP and ctw)
                if okpack and tw:
                    stat["hyp_ok"] += 1
                else:
                    print("HYPODIT", n, tuple(rows), bin(D), k, pint, M, eP, tw, flush=True)
                inst.append(dict(n=n, rows=list(rows), D=D, shape=shape,
                                 e=eP, mu=M, Gam=M - eP, tower=tw, Ctower=ctw,
                                 types=types,
                                 Pint=[(u, v, "%d/%d" % (a, b)) for (u, v, a, b) in pint],
                                 stars={str(r): "%d/%d" % (a, M) for r, (a, M) in stars.items()}))
        if (pi + 1) % chunk == 0 or pi == len(P) - 1:
            json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n,
                           bad=bad[:50]),
                      open(fout, "w"))
            dt = time.time() - t0
            print("n=%d posets %d/%d pairs=%d star=%d naive=%d hyp=%d hyp_ok=%d  %.0fs (%.2f ms/poset)"
                  % (n, pi + 1, len(P), stat["pairs"], stat["star_pass"],
                     stat["naive"], stat["hyp"], stat["hyp_ok"], dt,
                     1000.0 * dt / max(pi + 1 - startpos, 1)), flush=True)
    json.dump(dict(stat=stat, inst=inst, cursor=len(P), level=n, bad=bad[:200]),
              open(fout, "w"))
    print("LEVEL %d STATS %s" % (n, json.dumps(stat, sort_keys=True)))
    return stat, inst, bad


if __name__ == "__main__":
    n = int(sys.argv[1])
    chunk = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    startpos = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    run(n, chunk, startpos)
