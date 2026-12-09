"""Desk BETA (20261207) -- the MIXED POINT WINDOW residue: proof rig.

THEOREM UNDER TEST (memo TOWER-BETA-20261207):
  Point window:  D = {x} an ideal of P (x minimal), C = P\{x} a nonempty up-set,
                 Q = P + z with z < c for all c in C, z perp x, and Q z-tight
                 (every pair value of Q on the grid {0,1/3,2/3,1}).
  Lemma S (desk F):  |{c in C : c perp x}| <= 1.
  T1-form:           Min(C) = {y}, y perp x  (then s == 2, Q = V3 (+) R').
  MIXED (beta):      Min(C) = {y, m'}, y perp x, x < m'.   <-- the residue.
  TARGET: no mixed window is z-tight, all n.

Faces (every number printed here):
  B1  point-window census |P| <= PMAX: windows, shapes (t1/mixed/other),
      grid-tight counts per shape, per-level table
  B2  prime filter: sigma(x) = e/mu <= 1/2 forces e = 2eC -- check it prunes to the
      same windows as the full grid test (i.e. grid-tight => e = 2eC)
  B3  mixed windows: structural profile (S_x, beta, beta', s-vector, position of m'),
      the grid-violating pairs, and the 3N/mu values there
  B4  (v) T1-form windows: s == 2 uniform, on the same census
  B5  primitive validation: ext[] DP vs brute-force permutations, all posets n <= 6
Usage: python w17_beta.py [PMAX]
"""
import sys, os, struct, time, json
from fractions import Fraction
from itertools import permutations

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


def closure(rows, S):
    n = len(rows)
    full = (1 << n) - 1
    c = 0
    m = S
    while m:
        b = m & -m
        i = b.bit_length() - 1
        m ^= b
        c |= rows[i]
    return c


def ext_table(rows):
    """ext[mask] = #linear extensions of the induced subposet on mask (all masks)."""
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
            if rows[i] & S == 0:      # i minimal in S
                t += ext[S ^ b]
        ext[S] = t
    return ext


def ideals_of(rows, ext=None):
    n = len(rows)
    isid = bytearray(1 << n)
    isid[0] = 1
    idl = [0]
    for S in range(1, 1 << n):
        # S ideal iff closed under predecessors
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


def pair_counts(rows):
    """N[x][y] = #LE with x before y, via the prefix-split identity
       N(x<y) = sum over ideals J with x in Max(J), y notin J of ext(J)*ext(full\\J)."""
    n = len(rows)
    full = (1 << n) - 1
    ext = ext_table(rows)
    idl, isid = ideals_of(rows)
    N = [[0] * n for _ in range(n)]
    for J in idl:
        if J == 0:
            continue
        eJ = ext[J]
        if not eJ:
            continue
        rest = full ^ J
        eR = ext[rest]
        # maxima of J
        mx = []
        m = J
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            up_in_J = 0
            for j in range(n):
                if (J >> j & 1) and (rows[j] >> i & 1):
                    up_in_J = 1
                    break
            if not up_in_J:
                mx.append(i)
        for i in mx:
            # x = i before every j in rest
            for j in range(n):
                if rest >> j & 1:
                    N[i][j] += eJ * eR
    return N, ext, idl


def q_of(rows, x):
    """Q = P + z: z fresh index n, z < every c in C=P\{x}, z perp x."""
    n = len(rows)
    z = n
    qr = list(rows) + [0]
    for j in range(n):
        if j != x:
            qr[j] |= 1 << z
    return qr


def grid_violations(rows, mu=None):
    n = len(rows)
    full = (1 << n) - 1
    N, ext, idl = pair_counts(rows)
    if mu is None:
        mu = ext[full]
    bad = []
    for i in range(n):
        for j in range(i + 1, n):
            comp = (rows[j] >> i & 1) or (rows[i] >> j & 1)
            if comp:
                continue
            v = 3 * N[i][j]
            if not (v == mu or v == 2 * mu or v == 0 or v == 3 * mu):
                bad.append((i, j, N[i][j], Fraction(N[i][j], mu)))
    return bad, N, ext, mu


def le_list(rows, elements):
    m = len(elements)
    pos = {v: k for k, v in enumerate(elements)}
    pred = [0] * m
    for k, v in enumerate(elements):
        r = rows[v]
        while r:
            b = r & -r
            j = b.bit_length() - 1
            r ^= b
            if j in pos:
                pred[k] |= 1 << pos[j]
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


def s_of(rows, C_elements, x):
    """s(L) = 1-based first position of an element above x; |C|+1 if none."""
    U = set(j for j in C_elements if rows[j] >> x & 1)
    out = []
    for L in le_list(rows, C_elements):
        s = len(C_elements) + 1
        for idx, v in enumerate(L):
            if v in U:
                s = idx + 1
                break
        out.append(s)
    return out, U


def analyse(PMAX, verbose=True):
    t0 = time.time()
    tot = dict(windows=0, t1=0, mixed=0, other=0, grid_tight=0,
               t1_grid=0, mixed_grid=0, other_grid=0, eq2eC=0)
    per_level = {}
    fails = []
    mixed_detail = []
    t1_s2 = [0, 0]          # [windows checked, windows with s==2 uniform]
    for n in range(1, PMAX + 1):
        rows_list = read_bin(n)
        lv = dict(posets=len(rows_list), windows=0, t1=0, mixed=0, other=0,
                  grid_tight=0, t1_grid=0, mixed_grid=0)
        for rows in rows_list:
            ext = ext_table(rows)
            full = (1 << n) - 1
            eP = ext[full]
            for x in range(n):
                if rows[x] & full:      # not minimal
                    continue
                Cm = full ^ (1 << x)
                # C must be an up-set: closed under successors
                ok = True
                m = Cm
                while m:
                    b = m & -m
                    i = b.bit_length() - 1
                    m ^= b
                    if closure(rows, 1 << i) & ~Cm:
                        ok = False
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
                    # mixed iff the other min is above x
                    y = perp[0]
                    m2 = [i for i in mins if i != y]
                    if len(m2) == 1 and (rows[m2[0]] >> x & 1):
                        shape = 'mixed'
                tot[shape] += 1
                lv[shape] += 1
                prime = (eC == 2 * eP)
                if prime:
                    tot['eq2eC'] += 1
                qr = q_of(rows, x)
                bad, N, extq, mu = grid_violations(qr)
                gt = (len(bad) == 0)
                if gt:
                    tot['grid_tight'] += 1
                    lv['grid_tight'] += 1
                    tot[shape + '_grid'] += 1
                    lv[shape + '_grid'] += 1
                    if not prime:
                        fails.append(('grid-but-not-2eC', n, rows, x))
                if shape == 't1':
                    ss, U = s_of(rows, Cel, x)
                    t1_s2[0] += 1
                    if all(s == 2 for s in ss):
                        t1_s2[1] += 1
                if shape == 'mixed' and len(mixed_detail) < 40:
                    ss, U = s_of(rows, Cel, x)
                    y = perp[0]
                    m2 = [i for i in mins if i != y][0]
                    Bm = sum(1 for L in le_list(rows, Cel) if L[0] == m2)
                    By = sum(1 for L in le_list(rows, Cel) if L[0] == y)
                    mixed_detail.append(dict(
                        n=n, rows=rows, x=x, y=y, mp=m2, gt=gt,
                        e=eP, eC=eC, mu=mu, bad=bad,
                        beta=By, betap=Bm, s=sorted(set(ss)),
                        posm=sorted(set(
                            next(i + 1 for i, v in enumerate(L) if v == m2)
                            for L in le_list(rows, Cel)))))
            if verbose and n >= 3:
                print(f"  n={n:2d} posets={len(rows_list):6d} windows={lv['windows']:5d} "
                      f"t1={lv['t1']:4d} mixed={lv['mixed']:4d} other={lv['other']:4d} "
                      f"grid={lv['grid_tight']:4d} (t1 {lv['t1_grid']}, mixed {lv['mixed_grid']}) "
                      f"[{time.time()-t0:.1f}s]")
                sys.stdout.flush()
        per_level[n] = lv
    return tot, per_level, fails, mixed_detail, t1_s2


def brute_validate(NMAX=6):
    """ext[] DP vs brute-force permutation enumeration, all posets n<=NMAX."""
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
    # pair counts vs brute force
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
    print("B5 primitive validation (ext DP vs brute permutations, and pair counts)")
    c, b, bn = brute_validate(6)
    print(f"  posets checked {c}, e-mismatches {b}, N-mismatches {bn}")
    print(f"B1 point-window census |P| <= {PMAX}")
    tot, per_level, fails, mixed_detail, t1_s2 = analyse(PMAX)
    print("  totals:", json.dumps(tot))
    print(f"  t1 windows with s==2 uniform: {t1_s2[1]}/{t1_s2[0]}")
    print(f"  grid-but-not-2eC: {len(fails)}")
    print("B3 mixed windows (first 40):")
    for d in mixed_detail:
        print("  ", {k: v for k, v in d.items() if k != 'rows'})
    with open('w17-beta-%d.json' % PMAX, 'w') as f:
        json.dump(dict(tot=tot, per_level={str(k): v for k, v in per_level.items()},
                       mixed=[{k: v for k, v in d.items() if k != 'rows'} for d in mixed_detail],
                       t1_s2=t1_s2, grid_but_not_2eC=len(fails)), f, indent=1)