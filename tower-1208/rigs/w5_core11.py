"""Desk 5 -- the |P| = 10 layer via bin+core.

Input: w5-core11-witness.bin, the 40 tight posets of order 11 emitted by
  desk13q_w.exe lvl10.bin 10 0 3000000 t   (parents = all 2 567 284 posets of
  order 10 = A000112(10); accepted = 46 749 427 children = A000112(11), i.e. the
  one-point-extension enumeration is complete; tight = 40 = A000930(11) - 1).

For each witness Q (order 11):
  * re-classify: is it tight, is it a tower, block types, |Min|, |Max|;
  * for every minimum z: is Q-z naive, and does it have a strictly interior pair?
    (if yes, (Q,z) is a (W)-instance at |P| = 10; (W) demands Q is a tower)
  * structural check: Q-z has an interior pair exactly when z is the chain bottom
    of the first V_3 block.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl

BIN = r"C:\Users\user\shop4\data\tower-lemma-1206\w5-core11-witness.bin"
N = 11


def sub(rows, z):
    n = len(rows)
    keep = [x for x in range(n) if x != z]
    idx = {x: k for k, x in enumerate(keep)}
    out = []
    for x in keep:
        r = 0
        for y in keep:
            if rows[x] >> y & 1:
                r |= 1 << idx[y]
        out.append(r)
    return tuple(out)


def main():
    Qs = W.read_bin(BIN, N)
    print("witnesses decoded:", len(Qs))
    stat = dict(tight=0, tower=0, naive=0, W_inst=0, W_inst_tower=0, W_bad=0,
                chainbottom_iff=0, minima_total=0)
    rows_out = []
    for qi, Q in enumerate(Qs):
        c = tl.classify(Q)
        tw, types = tl.is_tower(Q)
        mn = tl.minmax(Q)[0]
        row = dict(i=qi, T=c["T"], naive=c["naive"], tight=c["tight"],
                   tower=tw, types=types, min=mn, max=tl.minmax(Q)[1],
                   wash=[])
        stat["tight"] += int(c["tight"])
        stat["tower"] += int(tw)
        stat["naive"] += int(c["naive"])
        for z in mn:
            stat["minima_total"] += 1
            P = sub(Q, z)
            pn, pint, pT, pN = F.fast_has_interior(P, want_pairs=True)
            has = len(pint) > 0
            # is z the chain bottom of the first V3 block?  (z below something
            # inside its block, and the block is a V3)
            is_cb = (types is not None and types[0] == 3 and has)
            row["wash"].append(dict(z=z, P_naive=pn, P_interior=has,
                                    vals=[[u, v, "%d/%d" % (n_, d_)] for (u, v, n_, d_) in pint],
                                    chain_bottom_guess=is_cb))
            if has:
                stat["W_inst"] += 1
                if tw:
                    stat["W_inst_tower"] += 1
                else:
                    stat["W_bad"] += 1
                    print("W VIOLATION at order 11", qi, z, flush=True)
        rows_out.append(row)
        print("Q%02d T=%d tight=%s tower=%s types=%s min=%s max=%s wash=%s"
              % (qi, c["T"], c["tight"], tw, types, mn, row["max"],
                 [(w["z"], w["P_interior"], w["vals"]) for w in row["wash"]]))
    print("\nSTATS", stat)
    json.dump(dict(stat=stat, rows=rows_out), open(
        r"C:\Users\user\shop4\data\tower-lemma-1206\w5-core11.json", "w"))
    # how many minima per witness, and how many wash
    print("minima per witness:", sorted({len(r["min"]) for r in rows_out}))
    print("wash counts per witness:", sorted({len([w for w in r['wash'] if w['P_interior']])
                                              for r in rows_out}))


if __name__ == "__main__":
    main()
