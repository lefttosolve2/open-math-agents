"""Desk 9 -- W1: R2.anti2 structural parametrization + exit-system rig.

STRUCTURAL THEOREM (insertion-slot counting; machine-verified here on ALL
anti2 windows at |P|<=N): for D = {a perp b}, C = P\\D != 0 (a,b minimal in P),
with nC=|C|, c=LEs(C), u = nC+2-|up(a)|, v = nC+2-|up(b)|:
    e = c*(u*v - min(u,v))   A = c*(v-1)   B = c*(u-1)
    mu = c*(u*v - min(u,v) + u + v + 1)
    sigma(a) = 1 - (v+2)/Dn   sigma(b) = 1 - (u+2)/Dn   (Dn = mu/c)
so the star sieve + desk8 Thm3.3 dichotomy force (u,v) in {(2,2) dead,
(3,3) corner, (6,3), (3,6)}:  corner killed all n (Thm3.2); the residue is
the (6,3) family (e=15c, A=2c, B=5c, mu=22c, sigma(a)=10/11, sigma(b)=17/22,
|C\\up(a)| = 4, |C\\up(b)| = 1)  =: R2.anti2-(6,3).

Deep exit-system checks (necessary conditions; expect 0 failures):
  (5')   down-exit(a,c) => 2A + 3L + 7c <= e + B      L = LEs(P\\{a,c})
  (5b')  down-exit(b,c) => 2B + 3L + 7c <= e + A
  (6')   up-exit(d,c)   => 3L + 3*LEs(C\\c) <= 2e + 2A + 2B + 4c
         (uses prefix-legidity N_P(c<d) >= L -- the live step, censused below)
  (ab)   (a,b)-exits: down => 5A + c <= e + B ; up => 2e >= A + B + c
  (7)    N_{P\\b}(a<c) >= c ; N_{P\\a}(b<c) >= c   (gap-0, desk8 Thm3.4)
  (Lid)  L = (v-2+[c in up(b)]) * LEs(C\\c)   (resp. u-2 on the b-side)
  (Cfirst) N_P(c<d) >= LEs(P\\{d,c}) -- valid for c in Min(C) (c-first
         injection); violation census split Min(C) / non-Min(C).

Usage: python w9_anti2.py [N] [deepcap]
  N = max |P|; deepcap = max number of star-pass windows given the FULL deep
  exit-system treatment (pair counts on Q, P\\b, P\\{a,c}).  |P|<=7 always deep.
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def sub(rows, mask):
    """induced subposet on `mask`, reindexed 0..k-1 in element order"""
    keep = [i for i in range(len(rows)) if mask >> i & 1]
    pos = {e: t for t, e in enumerate(keep)}
    out = []
    for e in keep:
        m = 0
        r = rows[e] & mask
        while r:
            b = r & -r
            m |= 1 << pos[b.bit_length() - 1]
            r ^= b
        out.append(m)
    return tuple(out)


def pop(x):
    return bin(x).count("1")


def pl_split(rows, D, interior, n):
    """PL-free kills: DD, CC, z-pairs, CD with c minimal IN P.
       PL-dependent kills: CD pairs whose C-element has a predecessor in P
       (c-first injection unavailable) -- the prefix-defect class."""
    plfree = False
    pldep = False
    for (x, y, num, den) in interior:
        xd = x < n and D >> x & 1
        yd = y < n and D >> y & 1
        if xd and yd:
            plfree = True
        elif x >= n and y >= n:
            plfree = True
        elif (xd and y < n and not yd) or (yd and x < n and not xd):
            cidx = y if xd else x
            if rows[cidx] == 0:
                plfree = True
            else:
                pldep = True
    return plfree, pldep


def gapsum_defect(rows, up, d, cc):
    """GAP-SUM IDENTITY:  N_P(c<d) = sum over LE L of P\\c of
         max(0, min(pos_d(L), firstpos_up(c)(L)) - lastpos_down(c)(L))
       (number of legal c-gaps strictly before d).
       defect = #LE with zero contribution  (prefix-legidity loss).
       Returns (Nsum, defect, #LE)."""
    n = len(rows)
    full = (1 << n) - 1
    mask = full & ~(1 << cc)
    srows = sub(rows, mask)
    keep = [i for i in range(n) if mask >> i & 1]
    pos = {e: t for t, e in enumerate(keep)}
    di = pos[d]
    dn = [pos[i] for i in range(n) if rows[cc] >> i & 1]
    uP = [pos[i] for i in range(n) if up[cc] >> i & 1]
    dset, uset = set(dn), set(uP)
    tot = 0
    defect = 0
    cnt = 0
    for L in W.lin_exts(srows):
        cnt += 1
        last_dn = -1
        first_up = len(L)
        pd = -1
        for t, x in enumerate(L):
            if x in dset and t > last_dn:
                last_dn = t
            if x in uset and t < first_up:
                first_up = t
            if x == di:
                pd = t
        g = min(pd, first_up) - last_dn
        if g > 0:
            tot += g
        else:
            defect += 1
    return tot, defect, cnt


def main(N=9, deepcap=6000):
    t0 = time.time()
    R = dict(posets=0, anti2=0, starpass=0, naive=0,
             para_fail=[], uv_hist={}, sieve_class={},
             bound_bad=0, bound_bad_uv={},
             deep=0, paircount=0,
             d5_fail=[], d6_fail=[], d5b_fail=[], d6b_fail=[],
             d7_fail=[], lid_fail=[], ab_fail=[],
             para_ok=0, para_fail_iso=0, gapsum_fail=[], defect_pairs=0, defect0_pairs=0,
             kill_CDmin=0, kill_CDnon=0, pl_critical=[],
             cfirst_viol_minC=[], cfirst_viol_nonminC=[],
             cfirst_pairs_minC=0, cfirst_pairs_nonminC=0,
             killer_class={}, six3=0, six3_killed=0,
             six3_margin=[], hardest=[])
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec = 2 * n
        for off in range(0, len(data), rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            R["posets"] += 1
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
            Ncache = {}

            def les(mask):
                if mask not in Ncache:
                    Ncache[mask] = prep(sub(rows, mask))["eP"]
                return Ncache[mask]

            PN = None
            for D in idl:
                if pop(D) != 2:
                    continue
                el = [i for i in range(n) if D >> i & 1]
                a, b = el
                if (up[a] >> b & 1) or (up[b] >> a & 1):
                    continue                    # chain2, not anti2
                C = full ^ D
                if not C:
                    continue
                R["anti2"] += 1
                M = mu[D]
                sv = True
                for r in el:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                        break
                if not sv:
                    continue
                R["starpass"] += 1
                e = eP
                A = mu[1 << a] - e
                B = mu[1 << b] - e
                nC = pop(C)
                c = (M - e - A - B) // 2
                u = nC + 2 - pop(up[a])
                v = nC + 2 - pop(up[b])
                ok = (e == c * (u * v - min(u, v)) and A == c * (v - 1)
                      and B == c * (u - 1)
                      and M == c * (u * v - min(u, v) + u + v)
                      and 2 * c == M - e - A - B)
                if not ok:
                    if pop(up[a]) == 0 and pop(up[b]) == 0:
                        R["para_fail_iso"] += 1
                    if len(R["para_fail"]) < 12:
                        R["para_fail"].append((n, list(rows), bin(D),
                                               e, A, B, c, u, v, M))
                else:
                    R["para_ok"] += 1
                key = (min(u, v), max(u, v))
                R["uv_hist"][str(key)] = R["uv_hist"].get(str(key), 0) + 1
                if not (2 * e > A + B + 8 * c):
                    R["bound_bad"] += 1
                    R["bound_bad_uv"][str(key)] = R["bound_bad_uv"].get(str(key), 0) + 1
                if key not in [(2, 2), (3, 3), (3, 6)]:
                    R["sieve_class"][str(key)] = R["sieve_class"].get(str(key), 0) + 1
                deep_limit = 10 ** 9 if (n <= 7 or key == (3, 6)) else deepcap
                if R["deep"] >= deep_limit:
                    continue
                R["deep"] += 1
                if PN is None:
                    _, PN, _, _ = F.pair_counts_fast(rows)
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                naive, interior, _, _ = F.fast_has_interior(Q, want_pairs=True)
                if naive:
                    R["naive"] += 1
                    print("ANTI2-NAIVE", n, rows, bin(D), (u, v), flush=True)
                cls = "?"
                if interior:
                    x, y = interior[0][0], interior[0][1]
                    xd = "D" if x < n and D >> x & 1 else ("z" if x == n else "C")
                    yd = "D" if y < n and D >> y & 1 else ("z" if y == n else "C")
                    cls = "".join(sorted([xd, yd]))
                R["killer_class"][cls] = R["killer_class"].get(cls, 0) + 1
                # PL-free kills: DD, CC, z-pairs, CD with c minimal IN P.
                # PL-dependent kills: CD pairs whose C-element has a predecessor
                # in P (c-first injection unavailable) -- the prefix-defect class.
                plfree, pldep = pl_split(rows, D, interior, n)
                if plfree:
                    R["kill_CDmin"] += 1
                if pldep and not plfree:
                    R["kill_CDnon"] += 1
                    if len(R["pl_critical"]) < 20:
                        R["pl_critical"].append((n, list(rows), bin(D), [u, v], c))
                is63 = key == (3, 6)
                if is63:
                    R["six3"] += 1
                    if not naive:
                        R["six3_killed"] += 1
                    rel = set()
                    for i in range(len(Q)):
                        r = Q[i]
                        while r:
                            bb = r & -r
                            rel.add((bb.bit_length() - 1, i))
                            r ^= bb
                    mgn = 10 ** 9
                    for x in range(len(Q)):
                        for y in range(x + 1, len(Q)):
                            if (x, y) in rel or (y, x) in rel:
                                continue
                            t = 3 * QN[x][y]
                            mgn = min(mgn, abs(t - Qt), abs(t - 2 * Qt))
                    R["six3_margin"].append((mgn, Qt, n, list(rows), bin(D),
                                             [u, v], c))
                cmins = set(i for i in range(n) if C >> i & 1 and rows[i] == 0)
                # cmins = C-elements minimal IN P (rows[i]==0): exact c-first domain
                cDpred = set(i for i in range(n)
                             if C >> i & 1 and rows[i] & D)
                # ---- (a,b)-pair exits
                t = 3 * QN[a][b]
                if t <= Qt and not (5 * A + c <= e + B):
                    if len(R["ab_fail"]) < 12:
                        R["ab_fail"].append((n, list(rows), bin(D), "ab-dn",
                                             e, A, B, c))
                if t >= 2 * Qt and not (2 * e >= A + B + c):
                    if len(R["ab_fail"]) < 12:
                        R["ab_fail"].append((n, list(rows), bin(D), "ab-up",
                                             e, A, B, c))
                # ---- (d,c) pairs, d in {a,b}
                for cidx in range(n):
                    if not (C >> cidx & 1):
                        continue
                    if not ((up[a] >> cidx & 1) or (up[cidx] >> a & 1)):
                        tag, d = "a", a
                    elif not ((up[b] >> cidx & 1) or (up[cidx] >> b & 1)):
                        tag, d = "b", b
                    else:
                        continue
                    R["paircount"] += 1
                    cc = cidx
                    L = les(full & ~((1 << d) | (1 << cc)))
                    LeC = les(C & ~(1 << cc))
                    t = 3 * QN[d][cc]
                    down = t <= Qt
                    upx = t >= 2 * Qt
                    if tag == "a":
                        if down and not (2 * A + 3 * L + 7 * c <= e + B):
                            if len(R["d5_fail"]) < 12:
                                R["d5_fail"].append((n, list(rows), bin(D), cc,
                                                     e, A, B, c, L))
                        predL = (v - 2 + (1 if (up[b] >> cc & 1) else 0)) * LeC
                        srows = sub(rows, full & ~(1 << b))
                        amap = [i for i in range(n) if (full & ~(1 << b)) >> i & 1]
                        _, SN, _, _ = F.pair_counts_fast(srows)
                        ai, ci = amap.index(a), amap.index(cc)
                        if SN[ai][ci] < c:
                            if len(R["d7_fail"]) < 12:
                                R["d7_fail"].append((n, list(rows), bin(D), cc,
                                                     SN[ai][ci], c))
                    else:
                        if down and not (2 * B + 3 * L + 7 * c <= e + A):
                            if len(R["d5b_fail"]) < 12:
                                R["d5b_fail"].append((n, list(rows), bin(D), cc,
                                                      e, A, B, c, L))
                        predL = (u - 2 + (1 if (up[a] >> cc & 1) else 0)) * LeC
                        srows = sub(rows, full & ~(1 << a))
                        amap = [i for i in range(n) if (full & ~(1 << a)) >> i & 1]
                        _, SN, _, _ = F.pair_counts_fast(srows)
                        bi, ci = amap.index(b), amap.index(cc)
                        if SN[bi][ci] < c:
                            if len(R["d7_fail"]) < 12:
                                R["d7_fail"].append((n, list(rows), bin(D), cc,
                                                     SN[bi][ci], c))
                    if L != predL:
                        if len(R["lid_fail"]) < 12:
                            R["lid_fail"].append((n, list(rows), bin(D), cc,
                                                  tag, L, predL))
                    if upx and not (3 * L + 3 * LeC <= 2 * e + 2 * A
                                     + 2 * B + 4 * c):
                        tgt = R["d6_fail"] if tag == "a" else R["d6b_fail"]
                        if len(tgt) < 12:
                            tgt.append((n, list(rows), bin(D), cc, tag, e, A,
                                        B, c, L, LeC))
                    # prefix-legidity census (c-first): N_P(c<d) >= L
                    if PN[cc][d] < L:
                        rec_ = (n, list(rows), bin(D), cc, d, PN[cc][d], L)
                        if cc in cmins:
                            R["cfirst_viol_minC"].append(rec_)
                        else:
                            R["cfirst_viol_nonminC"].append(rec_)
                    if cc in cmins:
                        R["cfirst_pairs_minC"] += 1
                    else:
                        R["cfirst_pairs_nonminC"] += 1
                    # GAP-SUM IDENTITY + prefix-defect census (|P|<=7)
                    if n <= 7:
                        Ns, defc, cntL = gapsum_defect(rows, up, d, cc)
                        if Ns != PN[cc][d]:
                            if len(R["gapsum_fail"]) < 12:
                                R["gapsum_fail"].append((n, list(rows), bin(D),
                                                         cc, d, Ns, PN[cc][d]))
                        if defc:
                            R["defect_pairs"] += 1
                            if cc in cmins:
                                R["cfirst_viol_minC"].append(("DEF", n, list(rows),
                                                              bin(D), cc, d, defc))
                        else:
                            R["defect0_pairs"] += 1
        print("level %d done: %s s" % (n, round(time.time() - t0, 1)), flush=True)

    R["six3_margin"].sort()
    R["hardest"] = R["six3_margin"][-8:]
    print(json.dumps({k: v for k, v in R.items()
                      if not isinstance(v, (list, dict))}, indent=1))
    print("para_fail:", json.dumps(R["para_fail"][:6], default=str))
    print("uv_hist:", json.dumps(R["uv_hist"]))
    print("sieve_class outside {(2,2),(3,3),(3,6)}:", json.dumps(R["sieve_class"]))
    print("bound_bad_uv:", json.dumps(R["bound_bad_uv"]))
    print("d5_fail:", json.dumps(R["d5_fail"][:6], default=str))
    print("d6_fail:", json.dumps(R["d6_fail"][:6], default=str))
    print("d5b_fail:", json.dumps(R["d5b_fail"][:6], default=str))
    print("d6b_fail:", json.dumps(R["d6b_fail"][:6], default=str))
    print("ab_fail:", json.dumps(R["ab_fail"][:6], default=str))
    print("d7_fail:", json.dumps(R["d7_fail"][:6], default=str))
    print("lid_fail:", json.dumps(R["lid_fail"][:6], default=str))
    print("para_ok:", R["para_ok"], "para_fail:", R["para_fail"] and len(R["para_fail"]))
    print("gapsum_fail:", json.dumps(R["gapsum_fail"][:6], default=str))
    print("defect: pairs0 %d pairs>0 %d" % (R["defect0_pairs"], R["defect_pairs"]))
    print("PL-free kills %d ; PL-critical (only nonminimal-c CD killers) %d"
          % (R["kill_CDmin"], R["kill_CDnon"]))
    print("pl_critical samples:", json.dumps(R["pl_critical"][:6], default=str))
    print("cfirst: minC pairs %d viol %d ; nonminC pairs %d viol %d"
          % (R["cfirst_pairs_minC"], len(R["cfirst_viol_minC"]),
             R["cfirst_pairs_nonminC"], len(R["cfirst_viol_nonminC"])))
    print("cfirst viol minC samples:", json.dumps(R["cfirst_viol_minC"][:4],
                                                   default=str))
    print("cfirst viol nonminC samples:", json.dumps(R["cfirst_viol_nonminC"][:4],
                                                      default=str))
    print("killer_class:", json.dumps(R["killer_class"]))
    print("six3:", R["six3"], "killed", R["six3_killed"])
    print("hardest (6,3) margins:", json.dumps(R["hardest"], default=str))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w9-anti2-%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9,
         int(sys.argv[2]) if len(sys.argv) > 2 else 6000)
