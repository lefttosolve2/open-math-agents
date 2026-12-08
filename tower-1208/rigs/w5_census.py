"""Desk 5 -- independent Q-side census at a fixed order (the 'bin' route).

Enumerates every poset Q of order n from lvl{n}.bin, decides naive-tightness
exactly (w5_fast, early exit), and for every naive-tight Q:
   * tower?  block types
   * for every minimum z: does Q-z have a pair strictly inside (1/3,2/3)?
     (if yes, (Q,z) is a (W)-instance, and (W) demands Q be a tower)
This is an independent route to (W) at |P| = n-1: it does not use any up-set
enumeration, only the completeness of lvl{n}.bin (gate: A000112(n) records).

Usage: python w5_census.py <n> [chunk] [startpos]
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def run(n, chunk=50000, startpos=0):
    P = W.read_bin(W.LVL.format(n), n)
    stat = dict(posets=0, naive=0, naive_tower=0, naive_nontower=0,
                W_inst=0, W_inst_tower=0, W_bad=0, chains=0)
    inst = []
    t0 = time.time()
    fout = os.path.join(OUT, "w5-census%d-partial.json" % n)
    if startpos > 0 and os.path.exists(fout):
        d = json.load(open(fout))
        stat = d["stat"]
        inst = d["inst"]
        print("resume", stat, flush=True)
    for pi in range(startpos, len(P)):
        rows = P[pi]
        stat["posets"] += 1
        if (pi + 1) % chunk == 0 or pi == len(P) - 1:
            json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n), open(fout, "w"))
        naive, interior, T, Nm = F.fast_has_interior(rows, want_pairs=False)
        if not naive:
            continue
        stat["naive"] += 1
        tw, types = tl.is_tower(rows)
        if tw:
            stat["naive_tower"] += 1
        else:
            stat["naive_nontower"] += 1
            print("NAIVE NON-TOWER", n, tuple(rows), flush=True)
        mn = tl.minmax(rows)[0]
        wash = []
        for z in mn:
            Qm = list(rows)
            sub = [x for x in range(n) if x != z]
            idx = {x: k for k, x in enumerate(sub)}
            subrows = []
            for x in sub:
                r = 0
                for y in sub:
                    if rows[x] >> y & 1:
                        r |= 1 << idx[y]
                subrows.append(r)
            subnaive, subint, subT, subN = F.fast_has_interior(tuple(subrows), want_pairs=False)
            if not subnaive:
                wash.append(dict(z=z, interior=[[u, v, num, den] for (u, v, num, den) in subint]))
        if wash:
            stat["W_inst"] += len(wash)
            if tw:
                stat["W_inst_tower"] += len(wash)
            else:
                stat["W_bad"] += len(wash)
                print("W VIOLATION", n, tuple(rows), wash, flush=True)
            inst.append(dict(n=n, rows=list(rows), types=types, T=T, minQ=mn,
                             wash=wash, tower=tw))
        if (pi + 1) % chunk == 0 or pi == len(P) - 1:
            json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n), open(fout, "w"))
            print("n=%d %d/%d naive=%d tow=%d W_inst=%d bad=%d  %.0fs"
                  % (n, pi + 1, len(P), stat["naive"], stat["naive_tower"],
                     stat["W_inst"], stat["W_bad"], time.time() - t0), flush=True)
    print("CENSUS %d STATS %s" % (n, stat))
    return stat, inst


if __name__ == "__main__":
    n = int(sys.argv[1])
    chunk = int(sys.argv[2]) if len(sys.argv) > 2 else 50000
    startpos = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    run(n, chunk, startpos)
