r"""Desk BETA (20261207) -- the MIXED POINT WINDOW residue: proof rig (v2).

THEOREM UNDER TEST (memo TOWER-BETA-20261207):
  Point window:  D = {x} an ideal of P (x minimal), C = P\x a nonempty up-set,
                 Q = P + z with z < c for all c in C, z perp x, Q z-tight
                 (every pair value of Q on the grid {0,1/3,2/3,1}).
  Lemma S (desk F):  |{c in C : c perp x}| <= 1.
  T1-form:           Min(C) = {y}, y perp x.
  MIXED (beta):      Min(C) = {y, m'}, y perp x, x < m'.   <-- the residue.
  TARGET: no mixed window is z-tight, all n.

Faces:
  B5  primitive validation: ext DP vs brute permutations (e and every N), n <= 6
  B1  window census |P| <= PMAX: shapes, grid-tight per shape, per-level table
  B2  prime filter: grid-tight => e(P) = 2 e(C)  (sigma(x) = e/mu <= 1/2)
  B3  mixed windows: structural profile + the grid-violating pair family
  B4  T1-form windows: s == 2 uniform
Usage: python w17_beta2.py [PMAX]
"""
import sys, os, struct, time, json
from itertools import permutations
from collections import Counter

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
        eJ = ext[J]
        if not eJ:
            continue
        rest = full ^ J
        eR = ext[rest]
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
                for j in range(n):
                    if rest >> j & 1:
                        N[i][j] += eJ * eR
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


def s_list(rows, Cel, x):
    U = set(j for j in Cel if rows[j] >> x & 1)
    out = []
    for L in le_list(rows, Cel):
        s = len(Cel) + 1
        for i, v in enumerate(L):
            if v in U:
                s = i + 1
                break
        out.append(s)
    return out, U


def analyse(PMAX):
    t0 = time.time()
    tot = Counter()
    per_level = {}
    mixed_rows = []
    t1_s2 = [0, 0]
    grid_examples = []
    hist = Counter()
    for n in range(1, PMAX + 1):
        rows_list = read_bin(n)
        lv = Counter()
        lv['posets'] = len(rows_list)
        for rows in rows_list:
            ext = ext_table(rows)
            full = (1 << n) - 1
            eP = ext[full]
            for x in range(n):
                if rows[x] & full:
                    continue
                Cm = full ^ (1 << x)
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
                if not ok or Cm == 0:
                    continue
                tot['windows'] += 1
                lv['windows'] += 1
                eC = ext[Cm]
                Cel = [i for i in range(n) if Cm >> i & 1]
                mins = [i for i in Cel if rows[i] & Cm == 0]
                perp = [i for i in Cel if not (rows[i] >> x & 1)]
                shape = 'other'
                if len(perp) == 1 and len(mins) == 1:
                    shape = 't1'
                elif len(mins) == 2 and len(perp) == 1:
                    y = perp[0]
                    o = [i for i in mins if i != y]
                    if len(o) == 1 and (rows[o[0]] >> x & 1):
                        shape = 'mixed'
                tot[shape] += 1
                lv[shape] += 1
                prime = (eP == 2 * eC)
                if prime:
                    tot['e2eC'] += 1
                    lv['e2eC'] += 1
                bad, N, mu = grid_bad(q_of(rows, x))
                gt = (len(bad) == 0)
                if gt:
                    tot['grid'] += 1
                    lv['grid'] += 1
                    tot['grid_' + shape] += 1
                    lv['grid_' + shape] += 1
                    if not prime:
                        tot['grid_not_2eC'] += 1
                    if len(grid_examples) < 8:
                        grid_examples.append([n, list(rows), x, shape, eP, eC, mu])
                if prime and not gt:
                    tot['2eC_not_grid'] += 1
                if shape == 't1':
                    ss, U = s_list(rows, Cel, x)
                    t1_s2[0] += 1
                    if all(s == 2 for s in ss):
                        t1_s2[1] += 1
                if shape == 'mixed':
                    for (i, j, Nv, muv) in bad:
                        fam = ('z' if (i == n or j == n) else 'c') + \
                              ('x' if (i == x or j == x) else 'c')
                        hist[fam] += 1
                    if len(mixed_rows) < 25:
                        ss, U = s_list(rows, Cel, x)
                        y = perp[0]
                        m2 = [i for i in mins if i != y][0]
                        Ls = le_list(rows, Cel)
                        By = sum(1 for L in Ls if L[0] == y)
                        Bm = sum(1 for L in Ls if L[0] == m2)
                        mixed_rows.append(dict(
                            n=n, rows=list(rows), x=x, y=y, mp=m2, e=eP, eC=eC, mu=mu,
                            prime=prime, gt=gt, bad=bad, beta=By, betap=Bm,
                            s=sorted(set(ss)),
                            posm=sorted(set(next(i + 1 for i, v in enumerate(L) if v == m2)
                                            for L in Ls))))
        per_level[n] = dict(lv)
        print(f"  n={n:2d} posets={len(rows_list):6d} windows={lv['windows']:5d} "
              f"t1={lv['t1']:4d} mixed={lv['mixed']:4d} other={lv['other']:5d} "
              f"e2eC={lv['e2eC']:5d} grid={lv['grid']:4d} "
              f"(t1 {lv['grid_t1']}, mixed {lv['grid_mixed']}) [{time.time()-t0:.1f}s]")
        sys.stdout.flush()
    print("  totals:", dict(tot))
    print(f"  t1 windows with s==2 uniform: {t1_s2[1]}/{t1_s2[0]}")
    print("  mixed bad-pair family histogram:", dict(hist))
    print("  grid examples (n, rows, x, shape, e, eC, mu):")
    for g in grid_examples:
        print("   ", g)
    print("  first mixed windows:")
    for d in mixed_rows:
        print("   ", d)
    return tot, per_level, mixed_rows, t1_s2, hist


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


if __name__ == '__main__':
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print("B5 primitive validation (ext DP vs brute permutations; pair counts n<=5)")
    c, b, bn = brute_validate(6)
    print(f"  posets checked {c}: e-mismatches {b}, N-mismatches {bn}")
    print(f"B1/B2/B3 window census |P| <= {PMAX}")
    tot, per_level, mixed_rows, t1_s2, hist = analyse(PMAX)
    with open('w17-beta-%d.json' % PMAX, 'w') as f:
        json.dump(dict(tot=dict(tot), per_level={str(k): v for k, v in per_level.items()},
                       mixed=mixed_rows, t1_s2=t1_s2, hist=dict(hist)), f, indent=1, default=str)