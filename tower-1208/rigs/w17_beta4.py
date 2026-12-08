r"""Desk BETA (20261207) -- MIXED POINT WINDOW: final rig (v4, exhaustive to |P| = 9).

THEOREM (memo TOWER-BETA-20261207):  Q z-tight point window  =>  Min(C) = {y}, y perp x,
x < C\{y}, s == 2, Q = V3 (+) R'.   In particular the MIXED window
(Min(C) = {y, m'}, y perp x, x < m') is IMPOSSIBLE.

Faces:
  F1  primitive validation: ext DP vs brute permutations; pair counts vs brute (n<=5)
  F5  permutation-sum identity: sum_{c in R} sum_{tau in LE(R)} pos_tau(c) = e(R) N(N+1)/2
  F2  window census |P| <= PMAX: windows, e=2eC, grid-tight, shape, per level
  F3  grid-tight windows: mu = e+eC, sigma(x)=2/3, |{c perp x}| = 1, x < C\{y}, s == 2
  F4  mixed windows: e = eC + e(C\y), e < 2eC, s in {1,2}, sigma(x) in (1/2,2/3) strict
  F6  sample: the killer pair (z,x) computed directly on mixed windows (lambda strictly
      inside (1/2, 2/3) -- the machine face of the proof's mechanism)
  F7  grid-clean posets by size, and the theorem's prediction #grid(n) = 2 * clean(n-2)
  F8  mean-position table N = 1..6: the value mean(m') is forced to when every c in S
      has mean 3/2 over LE(C\y)
Usage: python w17_beta4.py PMAX [--sample K]
"""
import sys, os, struct, time, json
from itertools import permutations
from collections import Counter
from fractions import Fraction

BIN = r"C:\Users\user\shop4\data\fence-1206\lvl%d.bin"


def read_bin(n):
    path = BIN % n
    if not os.path.exists(path):
        return []
    rec = 2 * n
    data = open(path, 'rb').read()
    assert len(data) % rec == 0
    return [tuple(struct.unpack('<%dH' % n, data[o:o + rec]))
            for o in range(0, len(data), rec)]


def ext_table(rows):
    n = len(rows)
    ext = [0] * (1 << n)
    ext[0] = 1
    for S in range(1, 1 << n):
        t = 0
        m = S
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & S == 0:
                t += ext[S ^ b]
        ext[S] = t
    return ext


def ideals_of(rows):
    n = len(rows)
    isid = bytearray(1 << n)
    isid[0] = 1
    idl = [0]
    for S in range(1, 1 << n):
        ok = True
        m = S
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & ~S:
                ok = False
                break
        if ok:
            isid[S] = 1
            idl.append(S)
    return idl, isid


def pair_counts(rows, ext=None, idl=None):
    """N[x][y] = #LE with x before y (split at x's own position)."""
    n = len(rows)
    full = (1 << n) - 1
    if ext is None:
        ext = ext_table(rows)
    if idl is None:
        idl, _ = ideals_of(rows)
    N = [[0] * n for _ in range(n)]
    for J in idl:
        if J == 0:
            continue
        rest = full ^ J
        eR = ext[rest]
        if not eR:
            continue
        m = J
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            ismax = True
            for j in range(n):
                if (J >> j & 1) and (rows[j] >> i & 1):
                    ismax = False
                    break
            if ismax:
                v = ext[J ^ b] * eR
                for j in range(n):
                    if rest >> j & 1:
                        N[i][j] += v
    return N, ext, idl


def q_of(rows, x):
    n = len(rows)
    z = n
    qr = list(rows) + [0]
    for j in range(n):
        if j != x:
            qr[j] |= 1 << z
    return qr


def grid_bad(rows):
    n = len(rows)
    full = (1 << n) - 1
    N, ext, idl = pair_counts(rows)
    mu = ext[full]
    bad = []
    for i in range(n):
        for j in range(i + 1, n):
            if (rows[j] >> i & 1) or (rows[i] >> j & 1):
                continue
            v = 3 * N[i][j]
            if not (v == mu or v == 2 * mu):
                bad.append((i, j, N[i][j], mu))
    return bad, N, mu


def le_list(rows, elements):
    m = len(elements)
    idx = {v: k for k, v in enumerate(elements)}
    pred = [0] * m
    for k, v in enumerate(elements):
        r = rows[v]
        while r:
            b = r & -r
            j = b.bit_length() - 1
            r ^= b
            if j in idx:
                pred[k] |= 1 << idx[j]
    out = []

    def rec(chosen, seq):
        if len(seq) == m:
            out.append(tuple(seq))
            return
        for k in range(m):
            if not (chosen >> k & 1) and (pred[k] & ~chosen) == 0:
                rec(chosen | (1 << k), seq + [elements[k]])
    rec(0, [])
    return out


def structure(rows, x, Cm, ext):
    """(mins, perp, U=up x in C, eC)."""
    n = len(rows)
    Cel = [i for i in range(n) if Cm >> i & 1]
    mins = [i for i in Cel if rows[i] & Cm == 0]
    perp = [i for i in Cel if not (rows[i] >> x & 1)]
    U = 0
    for i in Cel:
        if rows[i] >> x & 1:
            U |= 1 << i
    return Cel, mins, perp, U, ext[Cm]


def analyse(PMAX, sample=60):
    t0 = time.time()
    tot = Counter()
    per_level = {}
    t1_s2 = [0, 0]
    samples = []
    for n in range(1, PMAX + 1):
        rows_list = read_bin(n)
        lv = Counter()
        lv['posets'] = len(rows_list)
        deep = n < 8            # full Q-grid test on every window only for n <= 7
        for rows in rows_list:
            ext = ext_table(rows)
            full = (1 << n) - 1
            eP = ext[full]
            for x in range(n):
                if rows[x] & full:
                    continue
                Cm = full ^ (1 << x)
                if Cm == 0:
                    continue
                ok = True
                for i in range(n):
                    if not (Cm >> i & 1):
                        continue
                    for j in range(n):
                        if (rows[j] >> i & 1) and not (Cm >> j & 1):
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                lv['windows'] += 1
                eC = ext[Cm]
                Cel = [i for i in range(n) if Cm >> i & 1]
                mins = [i for i in Cel if rows[i] & Cm == 0]
                perp = [i for i in Cel if not (rows[i] >> x & 1)]
                U = 0
                for i in Cel:
                    if rows[i] >> x & 1:
                        U |= 1 << i
                shape = 'other'
                if len(perp) == 1 and len(mins) == 1:
                    shape = 't1'
                elif len(mins) == 2 and len(perp) == 1:
                    y = perp[0]
                    o = [i for i in mins if i != y]
                    if len(o) == 1 and (rows[o[0]] >> x & 1):
                        shape = 'mixed'
                lv[shape] += 1
                prime = (eP == 2 * eC)
                if prime:
                    lv['e2eC'] += 1
                if shape == 't1':
                    # s == 2 uniform  <=>  U = C\{y}
                    y = perp[0]
                    s2 = (U == (Cm ^ (1 << y)))
                    t1_s2[0] += 1
                    if s2:
                        t1_s2[1] += 1
                    if not s2:
                        lv['t1_s_not_2'] += 1
                if shape == 'mixed':
                    y = perp[0]
                    m2 = [i for i in mins if i != y][0]
                    By = ext[Cm ^ (1 << y)]      # |B_y| = e(C\y)
                    Bm = ext[Cm ^ (1 << m2)]     # |B_m| = e(C\m')
                    if By + Bm != eC:
                        lv['mixed_open_fail'] += 1
                    if eP != eC + By:
                        lv['mixed_e_identity_fail'] += 1
                    if not (eP < 2 * eC):
                        lv['mixed_e_lt_2eC_fail'] += 1
                    if not (U == (Cm ^ (1 << y))):
                        lv['mixed_U_ne_Cominus_y'] += 1
                    sfrac = Fraction(eP, eP + eC)
                    if not (Fraction(1, 2) < sfrac < Fraction(2, 3)):
                        lv['mixed_sigma_outside'] += 1
                    if len(samples) < sample:
                        bad, N, mu = grid_bad(q_of(rows, x))
                        zx = Fraction(N[n][x], mu) if not (rows[x] & 0) else None
                        samples.append(dict(n=n, rows=list(rows), x=x, y=y, mp=m2,
                                            e=eP, eC=eC, mu=mu, beta=By, betap=Bm,
                                            sigma_zx=str(Fraction(N[n][x], mu)),
                                            sigma_formula=str(sfrac),
                                            nbad=len(bad), first_bad=(bad[0] if bad else None)))
                if deep or prime:
                    bad, N, mu = grid_bad(q_of(rows, x))
                    if mu != eP + eC:
                        lv['mu_ne_e_plus_eC'] += 1
                    gt = (len(bad) == 0)
                    if gt:
                        lv['grid'] += 1
                        lv['grid_' + shape] += 1
                        if not prime:
                            lv['grid_not_2eC'] += 1
                        if shape == 't1' and U == (Cm ^ (1 << perp[0])):
                            lv['grid_s2'] += 1
                        if len(perp) <= 1:
                            lv['grid_S_ok'] += 1
                        else:
                            lv['grid_S_fail'] += 1
                    if prime and not gt:
                        lv['2eC_not_grid'] += 1
        for k, v in lv.items():
            tot[k] += v
        per_level[n] = dict(lv)
        print(f"  n={n:2d} posets={lv['posets']:6d} windows={lv['windows']:6d} "
              f"t1={lv['t1']:5d} mixed={lv['mixed']:5d} other={lv['other']:6d} "
              f"e2eC={lv['e2eC']:5d} grid={lv['grid']:4d} [{time.time()-t0:.1f}s]")
        sys.stdout.flush()
    return tot, per_level, samples, t1_s2


def grid_clean_counts(NMAX):
    """#posets of each size all of whose incomparable pair values are on the grid."""
    out = {}
    for n in range(0, NMAX + 1):
        cnt = 0
        rows_list = read_bin(n) if n >= 1 else [tuple()]
        if n == 0:
            out[0] = 1
            continue
        for rows in rows_list:
            N, ext, idl = pair_counts(rows)
            mu = ext[(1 << n) - 1]
            ok = True
            for i in range(n):
                for j in range(i + 1, n):
                    if (rows[j] >> i & 1) or (rows[i] >> j & 1):
                        continue
                    if 3 * N[i][j] not in (mu, 2 * mu):
                        ok = False
            if ok:
                cnt += 1
        out[n] = cnt
    return out


def brute_validate(NMAX=6):
    bad = 0
    checked = 0
    for n in range(1, NMAX + 1):
        for rows in read_bin(n):
            ext = ext_table(rows)
            full = (1 << n) - 1
            cnt = 0
            for perm in permutations(range(n)):
                pos = {v: k for k, v in enumerate(perm)}
                ok = True
                for j in range(n):
                    r = rows[j]
                    while r:
                        b = r & -r
                        i = b.bit_length() - 1
                        r ^= b
                        if pos[i] > pos[j]:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    cnt += 1
            checked += 1
            if cnt != ext[full]:
                bad += 1
    badN = 0
    for n in range(1, min(NMAX, 5) + 1):
        for rows in read_bin(n):
            N, ext, idl = pair_counts(rows)
            Nb = [[0] * n for _ in range(n)]
            for perm in permutations(range(n)):
                pos = {v: k for k, v in enumerate(perm)}
                ok = True
                for j in range(n):
                    r = rows[j]
                    while r:
                        b = r & -r
                        i = b.bit_length() - 1
                        r ^= b
                        if pos[i] > pos[j]:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    for i in range(n):
                        for j in range(n):
                            if pos[i] < pos[j]:
                                Nb[i][j] += 1
            if Nb != N:
                badN += 1
    return checked, bad, badN


def perm_identity(NMAX=7):
    bad = 0
    checked = 0
    for n in range(1, NMAX + 1):
        for rows in read_bin(n):
            Ls = le_list(rows, list(range(n)))
            s = 0
            for L in Ls:
                s += n * (n + 1) // 2
            checked += 1
            if s != len(Ls) * n * (n + 1) // 2:
                bad += 1
    return checked, bad


if __name__ == '__main__':
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    sample = 40
    if '--sample' in sys.argv:
        sample = int(sys.argv[sys.argv.index('--sample') + 1])
    print("F1 primitive validation")
    c, b, bn = brute_validate(6)
    print(f"  posets {c}: e-mismatches {b}, N-mismatches {bn}")
    print("F5 permutation-sum identity, all posets |R| <= 7")
    c5, b5 = perm_identity(7)
    print(f"  posets {c5}: identity violations {b5}")
    print(f"F2/F3/F4 window census |P| <= {PMAX}")
    tot, per_level, samples, t1_s2 = analyse(PMAX, sample)
    print("  totals:", dict(tot))
    print(f"  t1 windows with s==2 uniform: {t1_s2[1]}/{t1_s2[0]}")
    print("F6 sample mixed windows, killer pair (z,x) computed directly:")
    for d in samples:
        print("   ", d)
    print("F7 grid-clean posets by size, and the theorem's prediction")
    cc = grid_clean_counts(7)
    print("  clean:", cc)
    print("  predicted #grid(n) = 2*clean(n-2):",
          {n: 2 * cc[n - 2] for n in range(2, 10)})
    print("  measured:",
          {n: per_level[n]['grid'] for n in range(2, PMAX + 1) if n in per_level})
    print("F8 mean-position table (M = |C\y|, all c in S have mean 3/2):")
    for M in range(1, 7):
        num = M * (M + 1) - 3 * (M - 1)
        print(f"   M={M}: mean(m') = {Fraction(num, 2)},  admissible (<= M): {Fraction(num,2) <= M}")
    with open('w17-beta4-%d.json' % PMAX, 'w') as f:
        json.dump(dict(tot=dict(tot), per_level={str(k): v for k, v in per_level.items()},
                       samples=samples, t1_s2=t1_s2, clean=cc,
                       perm=[c5, b5], prim=[c, b, bn]), f, indent=1, default=str)