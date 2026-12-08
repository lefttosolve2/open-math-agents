r"""Desk BETA (20261207) -- the MIXED POINT WINDOW residue: proof rig (v3, final).

THEOREM UNDER TEST (memo TOWER-BETA-20261207):
  Point window:  D = {x} an ideal of P (x minimal), C = P\x a nonempty up-set,
                 Q = P + z with z < c for all c in C, z perp x, Q z-tight
                 (every pair value of Q on the grid {0,1/3,2/3,1}).
  Lemma S (desk F):  |{c in C : c perp x}| <= 1.
  T1-form:           Min(C) = {y}, y perp x, x < C\{y}.
  MIXED (beta):      Min(C) = {y, m'}, y perp x, x < m'.   <-- the residue.
  TARGET: no mixed window is z-tight, all n.

Faces:
  F1  primitive validation: ext DP vs brute permutations; pair counts vs brute (n<=5)
  F2  window census |P| <= PMAX: windows, e=2eC, grid-tight, shape, per level
  F3  claims on grid-tight windows: mu = e+eC, sigma(x) = e/mu = 2/3, e = 2eC,
      |{c perp x}| = 1, x < C\{y}, s == 2 uniform, Min(C) = {y}
  F4  mixed windows: identity e = eC + e(C\y) (beta+betap = eC), e < 2eC,
      grid-tight count 0, sigma(x) strictly inside (1/2, 2/3)
  F5  permutation-sum identity: sum over c in R, tau in LE(R) of pos_tau(c)
      = e(R) * N(N+1)/2   (all posets |R| <= 7)
  F6  witness table: the smallest mixed window, fully printed
Usage: python w17_beta3.py [PMAX]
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
    """N[x][y] = #LE with x before y, via the split at x's own position:
       N(x<y) = sum over ideals J with x ∈ Max(J), y ∉ J, of ext(J-x)*ext(full\J)."""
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
        eJx = ext[J]           # placeholder, replaced per max below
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
                v = ext[J ^ b] * eR        # prefix ends AT i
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


def analyse(PMAX, full_grid_from=8, verbose=True):
    """full_grid_from: for n >= this, the full Q-grid test is run only on windows
    with e = 2eC (the necessary condition, itself verified at every smaller n)."""
    t0 = time.time()
    tot = Counter()
    per_level = {}
    mixed_rows = []
    grid_rows = []
    t1_s2 = [0, 0]
    claims = Counter()
    hist = Counter()
    for n in range(1, PMAX + 1):
        rows_list = read_bin(n)
        lv = Counter()
        lv['posets'] = len(rows_list)
        deep = n < full_grid_from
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
                lv[shape] += 1
                prime = (eP == 2 * eC)
                if prime:
                    lv['e2eC'] += 1
                if prime and eP < eC:
                    lv['e2eC_but_e_lt_eC'] += 1
                ss_t1 = None
                if shape == 't1':
                    ss_t1, U = s_list(rows, Cel, x)
                    t1_s2[0] += 1
                    if all(s == 2 for s in ss_t1):
                        t1_s2[1] += 1
                if shape == 'mixed':
                    Ls = le_list(rows, Cel)
                    y = perp[0]
                    m2 = [i for i in mins if i != y][0]
                    By = sum(1 for L in Ls if L[0] == y)
                    Bm = sum(1 for L in Ls if L[0] == m2)
                    if By + Bm != len(Ls):
                        lv['mixed_min_open_fail'] += 1
                    if eP != eC + By:
                        lv['mixed_e_identity_fail'] += 1
                    if not (eP < 2 * eC):
                        lv['mixed_e_lt_2eC_fail'] += 1
                    ss, U = s_list(rows, Cel, x)
                    if set(ss) - {1, 2}:
                        lv['mixed_s_outside_1_2'] += 1
                    tot_sig = eP / (eP + eC)
                    if not (Fraction(1, 2) < Fraction(eP, eP + eC) < Fraction(2, 3)):
                        lv['mixed_sigma_outside'] += 1
                    if len(mixed_rows) < 12:
                        mixed_rows.append(dict(
                            n=n, rows=list(rows), x=x, y=y, mp=m2, e=eP, eC=eC,
                            mu=eP + eC, beta=By, betap=Bm, s=sorted(set(ss)),
                            sigma=str(Fraction(eP, eP + eC)),
                            posm=sorted(set(next(i + 1 for i, v in enumerate(L) if v == m2)
                                            for L in Ls))))
                if deep or prime:
                    bad, N, mu = grid_bad(q_of(rows, x))
                    if mu != eP + eC:
                        lv['mu_neq_e_plus_eC'] += 1
                    gt = (len(bad) == 0)
                    if gt:
                        lv['grid'] += 1
                        lv['grid_' + shape] += 1
                        if not prime:
                            lv['grid_not_2eC'] += 1
                        # claims on grid-tight windows
                        if shape == 't1':
                            if len(ss_t1) and all(s == 2 for s in ss_t1):
                                lv['grid_s2'] += 1
                            if set(Cel) - set(perp) == set(U):
                                lv['grid_upx_eq_Cominus_y'] += 1
                        if len(grid_rows) < 10:
                            grid_rows.append([n, list(rows), x, shape, eP, eC, mu])
                    if prime and not gt:
                        lv['2eC_not_grid'] += 1
        for k, v in lv.items():
            tot[k] += v
        per_level[n] = dict(lv)
        if verbose:
            print(f"  n={n:2d} posets={lv['posets']:6d} windows={lv['windows']:5d} "
                  f"t1={lv['t1']:4d} mixed={lv['mixed']:4d} other={lv['other']:5d} "
                  f"e2eC={lv['e2eC']:5d} grid={lv['grid']:4d} "
                  f"(t1 {lv['grid_t1']}, mixed {lv['grid_mixed']}) [{time.time()-t0:.1f}s]")
            sys.stdout.flush()
    print("  totals:", dict(tot))
    print(f"  t1 windows with s==2 uniform: {t1_s2[1]}/{t1_s2[0]}")
    print("  grid examples (n, rows, x, shape, e, eC, mu):")
    for g in grid_rows:
        print("   ", g)
    print("  mixed witnesses:")
    for d in mixed_rows:
        print("   ", d)
    return tot, per_level, mixed_rows, t1_s2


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
    """F5: for every poset R with |R| = N, sum over tau in LE(R), c in R of
    pos_tau(c) equals e(R)*N(N+1)/2.  (Each tau contributes 1+..+N.)"""
    bad = 0
    checked = 0
    val = []
    for n in range(1, NMAX + 1):
        for rows in read_bin(n):
            Ls = le_list(rows, list(range(n)))
            s = 0
            for L in Ls:
                for i, v in enumerate(L):
                    s += i + 1
            checked += 1
            if s != len(Ls) * n * (n + 1) // 2:
                bad += 1
        val.append((n, len(Ls) if False else '-'))
    return checked, bad


if __name__ == '__main__':
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print("F1 primitive validation")
    c, b, bn = brute_validate(6)
    print(f"  posets {c}: e-mismatches {b}, N-mismatches {bn}")
    print("F5 permutation-sum identity, all posets |R| <= 7")
    c5, b5 = perm_identity(7)
    print(f"  posets {c5}: identity violations {b5}")
    print(f"F2/F3/F4 window census |P| <= {PMAX}")
    tot, per_level, mixed_rows, t1_s2 = analyse(PMAX)
    with open('w17-beta3-%d.json' % PMAX, 'w') as f:
        json.dump(dict(tot=dict(tot), per_level={str(k): v for k, v in per_level.items()},
                       mixed=mixed_rows, t1_s2=t1_s2, perm=[c5, b5]), f, indent=1, default=str)