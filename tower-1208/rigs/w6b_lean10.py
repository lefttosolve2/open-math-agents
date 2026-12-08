r"""Desk 6b -- lean |P|=10 sweep: full sieve census (capped hist) + forward shape.

Streamed over lvl10.bin (2 567 284 order-10 posets, 1 GB), one poset at a time.

Per poset P:
  * prep: ideals + mu via zeta (w5_sweep3.prep)
  * SIEVE CENSUS: every nonempty ideal D; star ratios (histogram capped at
    20 000 keys, overflow counted as "cap"); count sieved ideals; full-sieve
    posets tested for tower-ness (S-RIG2 census at |P| = 10).
  * SWEEP: star-pass ideals -> gamma filter (when P interior) -> build Q ->
    naive test -> record D-shape (C2/C3), C-tower, Q-tower, hyp package.

Usage: python w6b_lean10.py <n> [chunk] [startpos]
Writes w6b-lean10-partial<n>.json  (resumable).
"""
import sys, json, time, os, math, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
HIST_CAP = 20000


def stream(n):
    rec = 2 * n
    with open(os.environ.get("BIN2", W.LVL.format(n)), "rb") as f:
        while True:
            b = f.read(rec)
            if len(b) < rec:
                return
            yield struct.unpack("<%dH" % n, b)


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


def run(n, chunk=20000, startpos=0):
    stat = dict(posets=0, pairs=0, star_pass=0, gamma_pass=0, naive=0, hyp=0,
                hyp_ok=0, counter=0, naive_nontower=0, naive_C_tower=0,
                naive_C_nontower=0, c2_bad=0, c3_bad=0,
                sieve_all_pass=0, sieve_all_pass_nontower=0, sieve_all_pass_tower=0,
                hist_cap=0)
    shapes = {}
    inst = []
    bad = []
    hist = {}
    t0 = time.time()
    suffix = "_tail" if os.environ.get("TAIL") else ""
    fout = os.path.join(OUT, "w6b-lean10-partial%d%s.json" % (n, suffix))
    if startpos > 0 and os.path.exists(fout):
        d = json.load(open(fout))
        stat, inst, startpos = d["stat"], d["inst"], d["cursor"]
        print("resume at", startpos, stat, flush=True)
    pi = -1
    for rows in stream(n):
        pi += 1
        if pi < startpos:
            continue
        rows = tuple(rows)
        s = prep(rows)
        full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
        pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
        # ---- sieve census (full: every nonempty ideal)
        full_sieve = True
        for D in idl:
            if D == 0:
                continue
            stat["pairs"] += 1
            M = mu[D]
            sv = True
            t = D
            while t:
                b = t & -t
                r = b.bit_length() - 1
                t ^= b
                num = mu[D & ~upc[r]]
                if len(hist) < HIST_CAP:
                    g = math.gcd(num, M)
                    key = "%d/%d" % (num // g, M // g)
                    hist[key] = hist.get(key, 0) + 1
                else:
                    stat["hist_cap"] += 1
                if num != 0 and num != M and 3 * num != M and 3 * num != 2 * M:
                    sv = False
                    break
            if sv:
                stat["sieve_all_pass"] += 1
                # star sieve pass for the sweep too
            else:
                full_sieve = False
        if full_sieve:
            twp, _ = tl.is_tower(rows)
            stat["sieve_all_pass_tower"] += int(twp)
            if not twp:
                stat["sieve_all_pass_nontower"] += 1
                if len(bad) < 60:
                    bad.append(("SIEVE-NONTOWER", n, tuple(rows)))
        # ---- sweep over star-pass ideals
        for D in idl:
            M = mu[D]
            ok = True
            t = D
            while t:
                b = t & -t
                r = b.bit_length() - 1
                t ^= b
                num = mu[D & ~upc[r]]
                if 3 * num > M and 3 * num < 2 * M:
                    ok = False
                    break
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
            shapes[shape] = shapes.get(shape, 0) + 1
            if not tw:
                stat["naive_nontower"] += 1
                print("NAIVE NON-TOWER", n, tuple(rows), bin(D), flush=True)
            stat["naive_C_tower"] += int(ctw)
            if not ctw:
                stat["naive_C_nontower"] += 1
                print("NAIVE C-NON-TOWER", n, tuple(rows), bin(D), flush=True)
            if k >= 3:
                stat["c2_bad"] += 1
                bad.append(("C2", n, tuple(rows), bin(D)))
            if k < 0:
                stat["c3_bad"] += 1
                bad.append(("C3", n, tuple(rows), bin(D)))
            if pint:
                stat["hyp"] += 1
                okpack = (k == 1 and len(pint) == 1 and 2 * pint[0][2] == pint[0][3]
                          and 2 * (M - eP) == eP and ctw and tw)
                if okpack:
                    stat["hyp_ok"] += 1
                else:
                    print("HYPODIT", n, tuple(rows), bin(D), k, pint, M, eP, tw, flush=True)
                inst.append(dict(n=n, rows=list(rows), D=D, shape=shape, e=eP,
                                 mu=M, Gam=M - eP, tower=tw, Ctower=ctw, types=types,
                                 Pint=[(u, v, "%d/%d" % (a, b)) for (u, v, a, b) in pint]))
        stat["posets"] = pi + 1
        if (pi + 1) % chunk == 0:
            json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n,
                           shapes=shapes, bad=bad[:60]),
                      open(fout, "w"))
            dt = time.time() - t0
            print("n=%d posets %d/%d pairs=%d sieved=%d sieveNT=%d star=%d naive=%d hyp=%d  %.0fs (%.1f ms/poset)"
                  % (n, pi + 1, 2567284, stat["pairs"], stat["sieve_all_pass"],
                     stat["sieve_all_pass_nontower"], stat["star_pass"],
                     stat["naive"], stat["hyp"], dt, 1000.0 * dt / (pi + 1)), flush=True)
    stat["shapes"] = shapes
    json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n, shapes=shapes,
                   bad=bad[:200], hist=dict(sorted(hist.items(), key=lambda kv: -kv[1])[:400])),
              open(fout, "w"))
    print("DONE %s" % json.dumps(stat, sort_keys=True))


if __name__ == "__main__":
    n = int(sys.argv[1])
    chunk = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    startpos = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    run(n, chunk, startpos)
