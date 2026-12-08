"""Desk 11 -- W11: CT (CovTiltRigidity) on tower C with chain windows D.

Family: C = ordinal-sum tower of blocks • (1 pt), K2 (2-antichain), V3 ({x, y<z});
D = chain x_1<...<x_k ideal; each c in C attached to the chain prefix I_t(c)
(monotone in the block order, t(y)<=t(z) in V3).  P = D uu C, C = P\D up-set.

Checks per window (all exact integer arithmetic):
  X1  e(Q) = mu(D) = e+Gamma ; inc_r = LEs(P\I_r) ; Gamma = sum_{r>=1} inc_r (Thm 2.2)
  X2  gap enumeration  N_Q(c,c') = N_P(c<c') + sum_r N_{P\I_r}(c<c')      (desk 9 Thm 4.1)
  X3  locality  pairs inside blocks >=2: N_Q == N_P (tilt 0) and lambda_P == lambda_C
  X4  IH census: lambda_r in [1/3,2/3] (CT domain); boundary pairs outside IH counted
  X5  CT margins with the exact formulas:
        lambda_P=1/3:  m1 = 3*sum_r N_r - Gamma   (strict iff exists r: lambda_r>1/3)
                       m2 = e + 2*Gamma - 3*sum_r N_r >= e
        lambda_P=2/3:  m1 = e + 3*sum_r N_r - Gamma >= e
                       m2 = 2*Gamma - 3*sum_r N_r  (strict iff exists r: lambda_r<2/3)
        lambda_P=1/2:  m1 = e/2 + 3*sum N_r - Gamma >= e/2 ; m2 = e/2 + 2*Gamma - 3*sum N_r >= e/2
      (m1 = 3N_Q - mu, m2 = 2mu - 3N_Q in 3N-units)
  X6  band landing == (m1>0 and m2>0); CT coverage census of CC band pairs
  X7  no-drift (boundary pair with margin 0) => window carries a Min(C) DC band pair
Usage: python w11_ct.py [maxC] [maxK]
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub, pop
from w10_chain2 import le_all
from w7_shape import in_band
from w11_faces import tower_decomp
from fractions import Fraction as FR

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def tower_rows(comp):
    m = sum(comp)
    rows = [0] * m
    blocks, idx = [], 0
    for s in comp:
        blk = list(range(idx, idx + s))
        blocks.append(blk)
        for j in blk:
            for i in range(idx):
                rows[j] |= 1 << i
        idx += s
    for blk in blocks:
        if len(blk) == 3:
            x, y, z = blk
            rows[z] |= 1 << y
    return tuple(rows), blocks


def compositions(m, parts=(1, 2, 3)):
    if m == 0:
        return [()]
    out = []
    for p in parts:
        if p <= m:
            for rest in compositions(m - p, parts):
                out.append((p,) + rest)
    return out


def labelings(blocks, k):
    nb = len(blocks)
    out = []

    def rec(bi, lo, acc):
        if bi == nb:
            out.append(tuple(acc))
            return
        s = len(blocks[bi])
        if s == 1:
            for t0 in range(lo, k + 1):
                rec(bi + 1, t0, acc + (t0,))
        elif s == 2:
            for t0 in range(lo, k + 1):
                for t1 in range(t0, k + 1):
                    rec(bi + 1, t1, acc + (t0, t1))
        else:
            for tx in range(lo, k + 1):
                for ty in range(lo, k + 1):
                    for tz in range(ty, k + 1):
                        rec(bi + 1, max(tx, ty, tz), acc + (tx, ty, tz))
    rec(0, 0, ())
    return out


def build_P(k, rowsC, t):
    m = len(rowsC)
    n = k + m
    rows = [0] * n
    for i in range(k):
        rows[i] = (1 << i) - 1
    for j in range(m):
        rows[k + j] = (rowsC[j] << k) | ((1 << t[j]) - 1)
    return tuple(rows)


def block_of(blocks, j):
    for bi, blk in enumerate(blocks):
        if j in blk:
            return bi
    return -1


def rel_set(rows):
    rel = set()
    for i in range(len(rows)):
        r = rows[i]
        while r:
            b = r & -r
            rel.add((b.bit_length() - 1, i))
            r ^= b
    return rel


def main(maxC=6, maxK=3):
    t0 = time.time()
    R = dict(posets=0, pairs=0,
             X1_fail=0, X2_fail=0, X3_fail=0, X4_boundary_fail=0,
             X5_fail=0, X7_fail=0,
             ih_pairs=0, ih_band=0,
             boundary_IH=0, boundary_IH_band=0, boundary_nodrift=0,
             nodrift_minC=0,
             twin=0, twin_band=0, twin_exact_half=0, twin_lamC_not_half=0,
             tilt0=0, tilt0_band=0,
             lam_out=0, lam_out_band=0, ih_nonboundary_out=0,
             band_pairs=0, band_covered=0,
             band_uncovered=[], nodrift_faces=[], twin_faces=[],
             Gt_e=0, maxTilt=FR(0), maxTiltFace=None,
             margin1_hist={}, minmargin_pos=10 ** 9)
    for m in range(1, maxC + 1):
        for comp in compositions(m):
            rowsC, blocks = tower_rows(comp)
            eC, NCM, _, _ = F.pair_counts_fast(rowsC)
            for k in range(1, maxK + 1):
                if m + k > 10:
                    continue
                for t in labelings(blocks, k):
                    R["posets"] += 1
                    rows = build_P(k, rowsC, t)
                    n = k + m
                    full = (1 << n) - 1
                    D = (1 << k) - 1
                    C = full ^ D
                    s = prep(rows)
                    mu, eP = s["mu"], s["eP"]
                    M = mu[D]
                    Gam = M - eP
                    LEv, up = le_all(rows)
                    inc = [LEv[full ^ ((1 << r) - 1)] for r in range(k + 1)]
                    Q = W.insert_below(rows, C)
                    Qt, QN, _, _ = F.pair_counts_fast(Q)
                    _, PN, _, _ = F.pair_counts_fast(rows)
                    naiveQ, _, _, _ = F.fast_has_interior(Q)
                    decQ = tower_decomp(Q)
                    star_band = any(in_band(QN[n][j], M) for j in range(k))
                    if Qt != M or sum(inc[1:]) != Gam:
                        R["X1_fail"] += 1
                    if Gam > eP:
                        R["Gt_e"] += 1
                    relP = rel_set(rows)
                    subN = []
                    for r in range(1, k + 1):
                        mask = full ^ ((1 << r) - 1)
                        sr = sub(rows, mask)
                        keep = [i for i in range(n) if mask >> i & 1]
                        pos = {e: q for q, e in enumerate(keep)}
                        eS, NS, _, _ = F.pair_counts_fast(sr)
                        if eS != inc[r]:
                            R["X1_fail"] += 1
                        subN.append((NS, pos))
                    minC_band = 0
                    for a in range(k):
                        for c in range(k, n):
                            if (rows[c] & C) == 0:
                                if (a, c) in relP or (c, a) in relP:
                                    continue
                                if in_band(QN[a][c], M):
                                    minC_band += 1
                    for a in range(k, n):
                        if not (C >> a & 1):
                            continue
                        for b in range(a + 1, n):
                            if not (C >> b & 1):
                                continue
                            if (a, b) in relP or (b, a) in relP:
                                continue
                            R["pairs"] += 1
                            Nq, Np = QN[a][b], PN[a][b]
                            Ns = [Np] + [NS[pos[a]][pos[b]] for NS, pos in subN]
                            m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
                            band = m1 > 0 and m2 > 0
                            if Nq != Np + sum(Ns[1:]):
                                R["X2_fail"] += 1
                            ba, bb = block_of(blocks, a - k), block_of(blocks, b - k)
                            lamC = FR(NCM[a - k][b - k], eC)
                            lamP = FR(Np, eP)
                            tilt = FR(Nq, M) - lamP
                            if abs(tilt) > R["maxTilt"]:
                                R["maxTilt"] = abs(tilt)
                                R["maxTiltFace"] = (n, list(rows), bin(D),
                                                    (a, b), str(tilt))
                            if ba >= 1 and ba == bb:
                                R["tilt0"] += 1
                                st = sum(len(b) for b in blocks[:ba])
                                sym = len(set(t[st:])) == 1
                                if sym:
                                    R["tilt0_sym"] = \
                                        R.get("tilt0_sym", 0) + 1
                                    if lamP != lamC:
                                        R["X3_fail"] += 1
                                        if len(R.get("x3_faces", [])) < 10:
                                            R.setdefault("x3_faces", []).append(
                                                (n, comp, k, list(t), a, b,
                                                 Nq, Np, M, eP, str(lamP),
                                                 str(lamC)))
                                    if FR(Nq, M) != lamP:
                                        R["X3b_fail"] = \
                                            R.get("X3b_fail", 0) + 1
                                if band:
                                    R["tilt0_band"] += 1
                                continue
                            lam_r = [FR(Ns[r], inc[r]) for r in range(k + 1)]
                            ih = all(FR(1, 3) <= L <= FR(2, 3) for L in lam_r)
                            Sm = sum(Ns[1:])
                            covered = False
                            if ih:
                                R["ih_pairs"] += 1
                                if band:
                                    R["ih_band"] += 1
                                if lamP == FR(1, 3) or lamP == FR(2, 3):
                                    R["boundary_IH"] += 1
                                    if lamP == FR(1, 3):
                                        ok = (m1 == 3 * Sm - Gam and
                                              m2 == eP + 2 * Gam - 3 * Sm and
                                              m2 >= eP)
                                        strict = any(3 * Ns[r] > inc[r]
                                                     for r in range(1, k + 1))
                                    else:
                                        ok = (m2 == 2 * Gam - 3 * Sm and
                                              m1 == eP + 3 * Sm - Gam and
                                              m1 >= eP)
                                        strict = any(3 * Ns[r] < 2 * inc[r]
                                                     for r in range(1, k + 1))
                                    if not ok:
                                        R["X5_fail"] += 1
                                    if band != (m1 > 0 and m2 > 0):
                                        R["X5_fail"] += 1
                                    near = m1 if lamP == FR(1, 3) else m2
                                    if (near > 0) != strict:
                                        R["X5_fail"] += 1
                                    if band:
                                        R["boundary_IH_band"] += 1
                                        covered = True
                                        R["minmargin_pos"] = min(
                                            R["minmargin_pos"], min(m1, m2))
                                        key = str(lamP)
                                        R["margin1_hist"][key] = min(
                                            R["margin1_hist"].get(key, 10 ** 9),
                                            min(m1, m2))
                                    else:
                                        R["boundary_nodrift"] += 1
                                        zz = (k == 1 and
                                              all(tc >= 1 for tc in t) and
                                              in_band(QN[n][0], M))
                                        towerQ = bool(decQ) and \
                                            2 not in (decQ or [])
                                        cov7 = (minC_band > 0) or zz or \
                                            star_band or (naiveQ and towerQ) \
                                            or (not naiveQ)
                                        R["nodrift_faces"].append(
                                            (n, comp, k, list(t), a, b,
                                             str(lamP), m1, m2, M, eP,
                                             list(rows), bin(D), minC_band,
                                             zz, naiveQ, decQ, star_band))
                                        if minC_band > 0:
                                            R["nodrift_minC"] += 1
                                        elif zz:
                                            R["nodrift_twin"] = \
                                                R.get("nodrift_twin", 0) + 1
                                        elif star_band:
                                            R["nodrift_star"] = \
                                                R.get("nodrift_star", 0) + 1
                                        elif naiveQ and towerQ:
                                            R["nodrift_towerQ"] = \
                                                R.get("nodrift_towerQ", 0) + 1
                                        elif not naiveQ:
                                            R["nodrift_other"] = \
                                                R.get("nodrift_other", 0) + 1
                                        if not cov7:
                                            R["X7_fail"] += 1
                                            R.setdefault("x7_faces", []).append(
                                                (n, comp, k, list(t), a, b,
                                                 str(lamP), m1, m2, M, eP,
                                                 list(rows), bin(D),
                                                 minC_band, zz, naiveQ, decQ,
                                                 star_band))
                                elif lamP == FR(1, 2):
                                    R["twin"] += 1
                                    if 2 * m1 < eP or 2 * m2 < eP:
                                        R["X5_fail"] += 1
                                    if band:
                                        R["twin_band"] += 1
                                        covered = True
                                    if Nq * 2 == M:
                                        R["twin_exact_half"] += 1
                                    if lamC != FR(1, 2):
                                        R["twin_lamC_not_half"] += 1
                                        if len(R["twin_faces"]) < 12:
                                            R["twin_faces"].append(
                                                (n, comp, k, list(t), a, b,
                                                 str(lamC), str(lamP), Nq, M,
                                                 list(rows), bin(D)))
                                else:
                                    if not band:
                                        R["ih_nonboundary_out"] += 1
                            else:
                                if lamP in (FR(1, 3), FR(2, 3), FR(1, 2)):
                                    R["X4_boundary_fail"] += 1
                                    if len(R.get("x4_faces", [])) < 12:
                                        R.setdefault("x4_faces", []).append(
                                            (n, comp, k, list(t), a, b,
                                             str(lamP), str(lamC),
                                             [str(x) for x in lam_r],
                                             inc, Ns, list(rows), bin(D)))
                            if lamP not in (FR(1, 3), FR(2, 3), FR(1, 2)):
                                R["lam_out"] += 1
                                if band:
                                    R["lam_out_band"] += 1
                                    covered = True
                            if band:
                                R["band_pairs"] += 1
                                if covered:
                                    R["band_covered"] += 1
                                elif len(R["band_uncovered"]) < 20:
                                    R["band_uncovered"].append(
                                        (n, comp, k, list(t), a, b, str(lamP),
                                         str(lamC), m1, m2, M, eP, list(rows),
                                         bin(D)))
    print(json.dumps({k: v for k, v in R.items()
                      if not isinstance(v, list)}, indent=1, default=str))
    print("maxTilt:", R["maxTilt"], R["maxTiltFace"])
    print("no-drift faces (first 8):")
    for f in R["nodrift_faces"][:8]:
        print("  ", json.dumps(f, default=str))
    print("lambda_P=1/2 with lambda_C!=1/2 faces (first 6):")
    for f in R["twin_faces"][:6]:
        print("  ", json.dumps(f, default=str))
    print("band pairs NOT CT-covered (first 10):")
    for f in R["band_uncovered"][:10]:
        print("  ", json.dumps(f, default=str))
    print("X4 boundary-pairs outside IH (first 12):")
    for f in R.get("x4_faces", [])[:12]:
        print("  ", json.dumps(f, default=str))
    print("X3 locality faces (first 6):")
    for f in R.get("x3_faces", [])[:6]:
        print("  ", json.dumps(f, default=str))
    print("X7 drift-free uncovered faces (first 12):")
    for f in R.get("x7_faces", [])[:12]:
        print("  ", json.dumps(f, default=str))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w11-ct-%d.json" % maxC), "w"),
              default=str)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6,
         int(sys.argv[2]) if len(sys.argv) > 2 else 3)
