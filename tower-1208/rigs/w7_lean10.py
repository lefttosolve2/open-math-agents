"""Desk 7 -- RESUMED |P|=10 middle sweep (bases 380000 .. 2400000).

Copy of w6b_lean10.py with checkpoint file w7-lean10-mid.json and added
per-naive invariants (shape, star fractions, m-sequence, PD sieve data,
P-interior flag) recorded for the shape-law audit.

Usage: python w7_lean10.py <n> [chunk] [startpos] [stoppos]
"""
import sys, json, time, os, math, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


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


def d_shape(rows, D):
    """coarse iso-shape label of the induced poset D."""
    n = len(rows)
    el = [i for i in range(n) if D >> i & 1]
    k = len(el)
    if k == 0:
        return "empty"
    if k == 1:
        return "pt"
    ups = F.closure_up(rows)
    rel = sum(1 for ii, a in enumerate(el) for b in el[ii+1:]
             if (ups[a] >> b & 1) or (ups[b] >> a & 1))
    if k == 2:
        return "chain2" if rel == 1 else "antichain2"
    if k == 3:
        return {0: "antichain3", 1: "pt+pair", 2: "V3", 3: "chain3"}.get(rel, "d3?")
    if k == 4:
        return {0: "antichain4", 6: "chain4"}.get(rel, "d4%d" % rel)
    return "d%d%d" % (k, rel)


def run(n, chunk=20000, startpos=0, stoppos=None):
    stat = dict(posets=0, pairs=0, star_pass=0, naive=0, hyp=0,
                counter=0, naive_nontower=0, c2_bad=0, c3_bad=0,
                starpass_chain3=0, starpass_anti2=0, starpass_big=0,
                naive_Pinterior=0, done=0)
    shapes = {}          # shape -> naive Q count
    sshapes = {}         # shape -> star-sieve-pass count
    inst = []
    bad = []
    t0 = time.time()
    fout = os.path.join(OUT, "w7-lean10-mid.json")
    if startpos > 0 and os.path.exists(fout):
        d = json.load(open(fout))
        stat, inst, startpos = d["stat"], d["inst"], d["cursor"]
        shapes, sshapes = d["shapes"], d["sshapes"]
        print("resume at", startpos, stat, flush=True)
    pi = -1
    for rows in stream(n):
        pi += 1
        if pi < startpos:
            continue
        if stoppos and pi >= stoppos:
            break
        rows = tuple(rows)
        s = prep(rows)
        full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
        pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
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
                if 3 * num > M and 3 * num < 2 * M:
                    sv = False
                    break
            k = chain_len(rows, D)
            sh = d_shape(rows, D)
            if sv and k != 2:
                sshapes[sh] = sshapes.get(sh, 0) + 1
                if k >= 3:
                    stat["starpass_chain3"] += 1
                elif sh == "antichain2":
                    stat["starpass_anti2"] += 1
                else:
                    stat["starpass_big"] += 1
                    if len(bad) < 40:
                        bad.append(("STARPASS", n, tuple(rows), bin(D), sh))
            if not sv:
                continue
            C = full ^ D
            Q = W.insert_below(rows, C)
            naive, qint, Tq, qN = F.fast_has_interior(Q, want_pairs=False)
            if not naive:
                continue
            stat["naive"] += 1
            shapes[sh] = shapes.get(sh, 0) + 1
            tw, types = tl.is_tower(Q)
            if pint:
                stat["naive_Pinterior"] += 1
            if k >= 3:
                stat["c2_bad"] += 1
                bad.append(("C2", n, tuple(rows), bin(D), sh))
            elif sh in ("antichain2",) and C:
                stat["c3_bad"] += 1
                bad.append(("C3", n, tuple(rows), bin(D), sh))
            if not tw:
                stat["naive_nontower"] += 1
                bad.append(("NONTOWER", n, tuple(rows), bin(D), sh,
                            [x[:4] for x in qint]))
            inst.append(dict(n=n, rows=list(rows), D=D, shape=sh, e=eP, mu=M,
                             tower=tw, Pinterior=bool(pint)))
        stat["posets"] = pi + 1
        if (pi + 1) % chunk == 0:
            json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n,
                           shapes=shapes, sshapes=sshapes, bad=bad[:80]),
                      open(fout, "w"))
            dt = time.time() - t0
            print("n=%d posets %d pairs=%d starpassbig=%d naive=%d shapes=%s %.0fs"
                  % (n, pi + 1, stat["pairs"],
                     stat["starpass_chain3"] + stat["starpass_anti2"] + stat["starpass_big"],
                     stat["naive"], shapes, dt), flush=True)
    stat["done"] = 1
    json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n, shapes=shapes,
                   sshapes=sshapes, bad=bad[:200]), open(fout, "w"))
    print("DONE %s" % json.dumps(stat, sort_keys=True))
    print("SHAPES naive: %s" % shapes)
    print("SHAPES starpass: %s" % sshapes)


if __name__ == "__main__":
    n = int(sys.argv[1])
    chunk = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    startpos = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    stoppos = int(sys.argv[4]) if len(sys.argv) > 4 else None
    run(n, chunk, startpos, stoppos)
