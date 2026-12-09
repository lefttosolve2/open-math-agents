"""Desk 14 -- W14 pos1: direct machine verification of the ptMinCSingleton /
ptTailLaw COUNTING IDENTITY on REAL posets (|P| <= N, naive point windows +
capped quantized x-perp-min windows).

Identities checked (proof of Lemma 13.1b/c, w14-LEMMA-PROOFS memo):
  S1  gap-sum        : e = sum_{L in LE(C)} s(L)          (s = pos1, Lemma 12.6)
  S2  mean-2 dichotomy: naive Q => s(L) = 2 for EVERY L in LE(C)
                       (uniform; A = {s=1} empty; Min(C)={y}, x perp y)
  S3  core counting  : N_P(x,c) = sum_L min(s(L), p_L(c))  for every c in C
  S4  z-slot law     : N_Q(x,c) = N_P(x,c) + eC  and  N_Q(c,x) = N_P(c,x)
                       (x perp c; the x-above-c branch: N_Q(x,c) = mu,
                       N_P(x,c) = e)
  S5  y-class budgets: N_P(x,y) = eC and N_P(y,x) = sum_{L}(s - min(s,p_L(y)))
                       = eC  (the 13.1a value law from slot counting)
  S6  tail-law census: naive Q: x < c for every c in C\{y}  (ptTailLaw face)
  S7  tail census    : naive Q: c in C\{y} never opens an extension of C
                       (B_c = empty) and the cone value N_P(x,c) = e
  S8  dichotomy      : quantized x-perp-min windows (non-naive): N_P(x,m) = eC
                       and s == 1 on every L not m-first (the sieve collapse)
Usage: python w14_pos1.py [N] [cap]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub, pop
from w10_chain2 import le_all
from w7_shape import in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def le_list(rows, mask):
    """All LE sequences (as tuples) of the induced subposet rows[mask]."""
    n = len(rows)
    els = [i for i in range(n) if mask >> i & 1]
    k = len(els)
    out = []
    # iterative: (prefix_mask, seq)
    stack = [(0, ())]
    # availability via rows restricted to mask
    while stack:
        pm, seq = stack.pop()
        if len(seq) == k:
            out.append(seq)
            continue
        rem = mask ^ pm
        m = rem
        while m:
            b = m & -m
            x = b.bit_length() - 1
            m ^= b
            if rows[x] & (mask ^ pm) == 0:  # all predecessors placed
                stack.append((pm | b, seq + (x,)))
    return out


def s_pos1(rows, L, x, up):
    """s(L) = 1-based index of earliest element of up[x] in L, else |L|+1."""
    for i, c in enumerate(L):
        if up[x] >> c & 1:
            return i + 1
    return len(L) + 1


def main(N=8, cap=1500):
    tw = time.time()
    R = dict(naive_windows=0, quant_xperp_windows=0, checked_windows=0,
             S1_fail=[], S2_fail=[], S3_fail=[], S4_fail=[], S5_fail=[],
             S6_fail=[], S7_fail=[], S8_fail=[],
             naive_s_hist={}, s1_count=0, sum_s_fail=0,
             sum_min_check=0, pairs_checked=0)

    def rec(key, item, cap_=8):
        if len(R[key]) < cap_:
            R[key].append(item)

    for n in range(3, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec_ = 2 * n
        nrec = len(data) // rec_
        for idx in range(nrec):
            off = idx * rec_
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec_]))
            s = prep(rows)
            full, idl, mu, upc, eP = (s["full"], s["idl"], s["mu"],
                                      s["upc"], s["eP"])
            up = F.closure_up(rows)
            LEv = None
            for D in idl:
                if pop(D) != 1:
                    continue
                x = D.bit_length() - 1
                if rows[x]:
                    continue
                M = mu[D]
                if in_band(mu[D & ~upc[x]], M):      # star sieve on (z,x)
                    continue
                C = full ^ D
                if not C:
                    continue
                if LEv is None:
                    LEv, _ = le_all(rows)
                inc1 = LEv[C]
                if inc1 + eP != M:
                    continue
                Q = W.insert_below(rows, C)
                naive, ipQ, _, _ = F.fast_has_interior(Q)
                quant = 3 * eP == 2 * M
                minC = [i for i in range(n)
                        if C >> i & 1 and (rows[i] & C) == 0]
                xperp = [m for m in minC if not (rows[m] >> x & 1)]
                if not naive and not (quant and xperp):
                    continue
                if R["checked_windows"] >= cap + 400:
                    continue
                if naive:
                    R["naive_windows"] += 1
                else:
                    R["quant_xperp_windows"] += 1
                R["checked_windows"] += 1
                rowsC = sub(rows, C)
                eC, NC, _, _ = F.pair_counts_fast(rowsC)
                _, PN, _, _ = F.pair_counts_fast(rows)
                QN = F.pair_counts_fast(Q)[1]
                posC = {e2: q for q, e2 in
                        enumerate([i for i in range(n) if C >> i & 1])}
                Ls = le_list(rows, C)
                S = [s_pos1(rows, L, x, up) for L in Ls]
                if len(Ls) != eC:
                    rec("S1_fail", ("len", n, list(rows), bin(D), len(Ls), eC))
                    continue
                # S1 gap-sum
                if sum(S) != eP:
                    rec("S1_fail", ("sum", n, list(rows), bin(D),
                                    sum(S), eP))
                if naive:
                    # S2 mean-2 dichotomy: s == 2 on every L
                    if any(v != 2 for v in S):
                        rec("S2_fail", (n, list(rows), bin(D),
                                        sorted(set(S)), eC))
                    h = tuple(sorted(set(S)))
                    R["naive_s_hist"][str(h)] = R["naive_s_hist"].get(
                        str(h), 0) + 1
                    R["s1_count"] += sum(1 for v in S if v == 1)
                    # S6 tail law: x < every c in C\{y}; Min(C)={y}, x perp y
                    if len(minC) != 1:
                        rec("S6_fail", ("minC", n, list(rows), bin(D), minC))
                    else:
                        y = minC[0]
                        if (rows[y] >> x & 1) or (rows[x] >> y & 1):
                            rec("S6_fail", ("ycomp", n, list(rows), bin(D), y))
                        bad = [c for c in range(n) if (C >> c & 1)
                               and c != y and not (rows[c] >> x & 1)]
                        if bad:
                            rec("S6_fail", ("tail", n, list(rows), bin(D),
                                            y, bad))
                # S3 core counting identity, every c in C
                for c in range(n):
                    if not (C >> c & 1):
                        continue
                    sm = 0
                    for L, sv in zip(Ls, S):
                        p = L.index(c) + 1
                        sm += min(sv, p)
                    R["pairs_checked"] += 1
                    if sm != PN[x][c]:
                        rec("S3_fail", (n, list(rows), bin(D), c,
                                        sm, PN[x][c], eP, eC, M, naive))
                    R["sum_min_check"] += 1
                    # S4 z-slot law (rig U2 form, general for x perp c)
                    if not (rows[c] >> x & 1):     # x perp c
                        if PN[x][c] + eC != QN[x][c]:
                            rec("S4_fail", ("perp", n, list(rows), bin(D),
                                            c, PN[x][c], QN[x][c], eC, M))
                        if PN[c][x] != QN[c][x]:
                            rec("S4_fail", ("rev", n, list(rows), bin(D),
                                            c, PN[c][x], QN[c][x]))
                    else:                           # x < c cone
                        if QN[x][c] != M:
                            rec("S4_fail", ("cone", n, list(rows), bin(D),
                                            c, QN[x][c], M))
                        if PN[x][c] != eP:
                            rec("S4_fail", ("coneN", n, list(rows), bin(D),
                                            c, PN[x][c], eP))
                    # S7 tail census: c in C\{y} never opens + sieve budget
                    if naive and len(minC) == 1 and c != minC[0]:
                        opens = sum(1 for L in Ls if L[0] == c)
                        if opens != 0:
                            rec("S7_fail", ("opens", n, list(rows), bin(D),
                                            c, opens, eC))
                        if sm != eP:      # cone value N_P(x,c) = e
                            rec("S7_fail", ("coneval", n, list(rows),
                                            bin(D), c, sm, eP))
                    # S5 y-class budget (naive: Min(C)={y})
                    if naive and len(minC) == 1 and c == minC[0]:
                        sy = 0
                        for L, sv in zip(Ls, S):
                            p = L.index(c) + 1
                            sy += sv - min(sv, p)
                        if sy != PN[c][x]:
                            rec("S5_fail", (n, list(rows), bin(D), sy,
                                            PN[c][x], eC))
                        if PN[x][c] != eC:
                            rec("S5_fail", ("xy", n, list(rows), bin(D),
                                            PN[x][c], eC))
                    # S8 dichotomy on quantized x-perp-min windows (non-naive):
                    # sieve N_P(x,m) = eC forces s == 1 on every L not m-first
                    if naive:
                        continue
                    if c in minC and not (rows[c] >> x & 1):
                        if sm == eC:
                            R["s8_checked"] = R.get("s8_checked", 0) + 1
                            off = [i for i, (L, sv) in enumerate(zip(Ls, S))
                                   if L[0] != c and sv != 1]
                            if off:
                                rec("S8_fail", ("dich", n, list(rows),
                                                bin(D), c, len(off), eC))
    print(json.dumps(R, indent=1, default=str))
    json.dump(R, open(os.path.join(OUT, "w14-pos1-%d.json" % N), "w"),
              default=str)
    print("elapsed %.1f s  door %d" % (time.time() - tw, int(time.time())))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8,
         int(sys.argv[2]) if len(sys.argv) > 2 else 1500)
