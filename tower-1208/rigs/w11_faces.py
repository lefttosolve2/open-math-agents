"""Desk 11 -- W11 faces: CT coverage audit on the REAL R2.chain-ddcc faces
(desk 10 cc_nontwin_faces, w10-chain3-9.json + w10-chain3-10.json slice).

For every face (P, D chain window, M=mu) and every CC band pair (x,y) of Q:
  * tower decomposition of C = P\\D (blocks 1 •, 2 K2, 3 V3) when it exists
  * lambda_C, lambda_P, prefix-peel fractions lambda_r = N_{P\\I_r}/LEs(P\\I_r)
  * gap-enumeration identity N_Q = N_P + sum N_r                (desk 9 Thm 4.1)
  * oriented margins m1 = 3N_Q - M, m2 = 2M - 3N_Q and the CT formulas
        lam=1/3: m1 = sum inc_r (3 lam_r - 1),  m2 = e + sum inc_r (2 - 3 lam_r) >= e
        lam=2/3: m2 = sum inc_r (2 - 3 lam_r),  m1 = e + sum inc_r (3 lam_r - 1) >= e
        lam=1/2: m1 = e/2 + sum inc_r(3lam_r-1) >= e/2, m2 = e/2 + sum inc_r(2-3lam_r) >= e/2
  * CT coverage flags: twin (lam_P=1/2), boundary+sign+drift, tilt0 (blocks>=2)
Usage: python w11_faces.py [file ...]
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub, pop
from w10_chain2 import le_all
from w9_chain2 import chain_mseq
from w7_shape import in_band
from fractions import Fraction as FR

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def tower_decomp(rows):
    n = len(rows)
    if n == 0:
        return []
    full = (1 << n) - 1
    mins = [i for i in range(n) if rows[i] == 0]
    if len(mins) == 1:
        m = mins[0]
        if all(rows[j] >> m & 1 for j in range(n) if j != m):
            r = tower_decomp(sub(rows, full ^ (1 << m)))
            if r is not None:
                return [1] + r
        return None
    if len(mins) == 2:
        a, b = mins
        res = None
        if all((rows[j] >> a & 1) and (rows[j] >> b & 1)
               for j in range(n) if j not in (a, b)):
            r = tower_decomp(sub(rows, full ^ ((1 << a) | (1 << b))))
            if r is not None:
                return [2] + r
        for (y, x) in ((a, b), (b, a)):
            above = [j for j in range(n) if rows[j] >> y & 1]
            if not above:
                continue
            minim = [j for j in above
                     if all(not (rows[j] >> k & 1) for k in above if k != j)]
            if len(minim) != 1:
                continue
            z = minim[0]
            if rows[z] >> x & 1:
                continue
            rest = [j for j in range(n) if j not in (x, y, z)]
            if all((rows[j] >> x & 1) and (rows[j] >> z & 1) for j in rest):
                r = tower_decomp(sub(rows, full ^ ((1 << x) | (1 << y) |
                                                   (1 << z))))
                if r is not None:
                    return [3] + r
        return None
    return None


def block_of_pos(blocks, pos):
    s = 0
    for i, b in enumerate(blocks):
        if s <= pos < s + b:
            return i
        s += b
    return -1


def main(files):
    t0 = time.time()
    R = dict(faces=0, cc_pairs=0, towerC=0, nontowerC=0,
             ident_fail=0, margin_fail=0, covered=0, uncovered=[],
             cls_twin=0, cls_twin_half=0, cls_bound=0, cls_bound_band=0,
             cls_lamout=0, cls_tilt0=0, cls_tilt0_band=0,
             ih_sign_fail=0, margins=[], band_pairs=0)
    for fn in files:
        d = json.load(open(os.path.join(OUT, fn)))
        faces = d.get("cc_nontwin_faces", [])
        for fi, face in enumerate(faces):
            n, rows, Dbin, mm, M, bandlist, ccl = face
            rows = tuple(rows)
            D = int(Dbin, 2)
            full = (1 << n) - 1
            C = full ^ D
            s = prep(rows)
            eP = s["eP"]
            Gam = M - eP
            LEv, up = le_all(rows)
            chain, _ = chain_mseq(rows, D, s["mu"])
            k = len(chain)
            inc = [LEv[full ^ sum(1 << y for y in chain[:r])]
                   for r in range(k + 1)]
            if sum(inc[1:]) != Gam:
                R["inc_fail"] = R.get("inc_fail", 0) + 1
                continue
            _, PN, _, _ = F.pair_counts_fast(rows)
            Q = W.insert_below(rows, C)
            Qt, QN, _, _ = F.pair_counts_fast(Q)
            rowsC = sub(rows, C)
            posC = {e: q for q, e in enumerate([i for i in range(n)
                                                if C >> i & 1])}
            eC, NC, _, _ = F.pair_counts_fast(rowsC)
            dec = tower_decomp(rowsC)
            relP = set()
            for i in range(n):
                r = rows[i]
                while r:
                    b = r & -r
                    relP.add((b.bit_length() - 1, i))
                    r ^= b
            subN = []
            for r in range(1, k + 1):
                mask = full ^ sum(1 << y for y in chain[:r])
                sr = sub(rows, mask)
                keep = [i for i in range(n) if mask >> i & 1]
                pos = {e: q for q, e in enumerate(keep)}
                _, NS, _, _ = F.pair_counts_fast(sr)
                subN.append((NS, pos))
            R["faces"] += 1
            if dec:
                R["towerC"] += 1
            else:
                R["nontowerC"] += 1
            for (x, y, N, Mc, rows_eq, up_eq) in ccl:
                R["cc_pairs"] += 1
                Nq, Np = QN[x][y], PN[x][y]
                Ns = [Np]
                for NS, pos in subN:
                    Ns.append(NS[pos[x]][pos[y]])
                m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
                if Nq != Np + sum(Ns[1:]):
                    R["ident_fail"] += 1
                # CT-cert via Lemma 11.2 prefix-peel legidity on the CC pair:
                #   N_{P\I_r}(c<c') >= LEs(down_R c) * LEs(R \ down_R c \ c')
                # plus the chain-prefix injection (Lemma 11.3 form for CC pairs):
                #   N_{P\I_r}(c<c') >= LEs(P \ I_j \ c')  for every j > r
                #   (prepend x_{r+1}..x_j in front of any extension of P\I_j\c')
                B1 = 0
                B2 = 0
                for r in range(1, k + 1):
                    mask = full ^ sum(1 << y for y in chain[:r])
                    dn1 = rows[x] & mask
                    b1 = LEv[dn1] * LEv[mask & ~dn1 & ~(1 << x) & ~(1 << y)]
                    dn2 = rows[y] & mask
                    b2 = LEv[dn2] * LEv[mask & ~dn2 & ~(1 << x) & ~(1 << y)]
                    for j in range(r + 1, k + 1):
                        mj = full ^ sum(1 << y for y in chain[:j])
                        b1 = max(b1, LEv[mj & ~(1 << y)])
                        b2 = max(b2, LEv[mj & ~(1 << x)])
                    B1 += b1
                    B2 += b2
                cert1 = (3 * Np - eP) + 3 * B1 - Gam
                cert2 = (2 * eP - 3 * Np) + 3 * B2 - Gam
                if m1 < cert1 or m2 < cert2:
                    R["cert_sound_fail"] = R.get("cert_sound_fail", 0) + 1
                certok = cert1 > 0 and cert2 > 0
                if certok:
                    R["cert_pairs"] = R.get("cert_pairs", 0) + 1
                lamP = FR(Np, eP)
                lamC = FR(NC[posC[x]][posC[y]], eC)
                lam_r = [FR(Ns[r], inc[r]) for r in range(k + 1)]
                Sm = sum(Ns[1:])
                covered = False
                cls = None
                bl = -1
                if dec:
                    bl = block_of_pos(dec, posC[x])
                    if bl >= 1 and bl == block_of_pos(dec, posC[y]):
                        R["cls_tilt0"] += 1
                        cls = "tilt0"
                        if Nq == Np:
                            R["cls_tilt0_band"] += 1
                if cls is None:
                    if lamP == FR(1, 2):
                        R["cls_twin"] += 1
                        cls = "twin"
                        if 2 * m1 < eP or 2 * m2 < eP:
                            R["margin_fail"] += 1
                        covered = True
                        if 2 * Nq == M:
                            R["cls_twin_half"] += 1
                    elif lamP in (FR(1, 3), FR(2, 3)):
                        R["cls_bound"] += 1
                        cls = "bound"
                        near = m1 if lamP == FR(1, 3) else m2
                        far = m2 if lamP == FR(1, 3) else m1
                        if lamP == FR(1, 3):
                            ok1 = m1 == 3 * Sm - Gam
                            ok2 = m2 == eP + 2 * Gam - 3 * Sm
                        else:
                            ok1 = m2 == 2 * Gam - 3 * Sm
                            ok2 = m1 == eP + 3 * Sm - Gam
                        if not (ok1 and ok2):
                            R["margin_fail"] += 1
                        signs = all(3 * Ns[r] >= inc[r] for r in range(1, k + 1))
                        drift = any(3 * Ns[r] > inc[r] for r in range(1, k + 1))
                        if lamP == FR(2, 3):
                            signs = all(3 * Ns[r] <= 2 * inc[r]
                                        for r in range(1, k + 1))
                            drift = any(3 * Ns[r] < 2 * inc[r]
                                        for r in range(1, k + 1))
                        if not signs:
                            R["ih_sign_fail"] += 1
                        if m1 > 0 and m2 > 0:
                            R["cls_bound_band"] += 1
                            covered = True
                        R["margins"].append((fn, fi, x, y, str(lamP),
                                             str(lamC), bl, m1, m2, M, eP,
                                             signs, drift, rows_eq, up_eq))
                    else:
                        R["cls_lamout"] += 1
                        cls = "lamout"
                if m1 > 0 and m2 > 0:
                    R["band_pairs"] += 1
                if certok:
                    covered = True
                    R["cls_cert"] = R.get("cls_cert", 0) + 1
                if covered:
                    R["covered"] += 1
                elif len(R["uncovered"]) < 30:
                    R["uncovered"].append((fn, fi, n, list(rows), Dbin,
                                           mm, M, (x, y, Nq), str(lamP),
                                           str(lamC), cls, m1, m2, dec))
    print(json.dumps({k2: v for k2, v in R.items()
                      if not isinstance(v, list)}, indent=1, default=str))
    print("margins (per CC band pair, first 30):")
    for m in R["margins"][:30]:
        print("  ", json.dumps(m, default=str))
    print("uncovered (first 12):")
    for u in R["uncovered"][:12]:
        print("  ", json.dumps(u, default=str))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w11-faces-OUTPUT.json"), "w"),
              default=str)


if __name__ == "__main__":
    main(sys.argv[1:] or ["w10-chain3-9.json", "w10-chain3-10.json"])
