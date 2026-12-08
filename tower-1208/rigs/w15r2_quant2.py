"""Desk R2A (20261207) -- quantization rig v2.  OWN CODE (independent of w5/w7/w9/w10).

THEOREM UNDER TEST (memo TO WER-R2ATTEMPT-20261207):
  LQ  (star quantization, 5 lines):  Q z-tight in the PRINTED sense (all pair values
      on the grid {0,1/3,2/3,1}) and x in the window D  =>  lam_Q(z,x) in {1/3,2/3}.
  L1  (desk 7 S2, all n):  Q naive + a perp b in D  =>  max(sigma(a),sigma(b)) > 2/3.
  R2-GRID:  under the printed hypothesis D has NO incomparable pair; D is a chain;
      sigma strictly increasing two-point-valued => |D| <= 2.

Faces:
  S0  primitive validation: brute-force linear extensions vs DP (e and every N), n<=6
  S1  star formula  sigma(x) = mu(D \\ up x)/mu  vs direct pair count of Q (all windows |P|<=5)
  F1  window census |P|<=PMAX: grid-tight windows (all pairs on grid) by window shape
  F2  window census: band-clean windows (no pair strictly inside (1/3,2/3)) by shape
  F3  QM face: posets of order n<=NMAX that are band-clean but NOT all-on-grid
  F4  star-clean windows with |D|>=2: sigma histogram + killers + L1 scope
  F5  named hard instances (desk-10 faces, scaled seed, clone ladder)
Usage: python w15r2_quant2.py [NMAX] [PMAX]
"""
import sys, os, struct, time, json
from fractions import Fraction
from itertools import permutations

BIN = r"C:\Users\user\shop4\data\fence-1206\lvl%d.bin"
A000112 = [1, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231, 2567284]
A000930 = [1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28, 41, 60, 88]


def read_bin(n):
    path = BIN % n
    if not os.path.exists(path):
        return []
    rec = 2 * n
    data = open(path, 'rb').read()
    assert len(data) % rec == 0
    return [tuple(struct.unpack('<%dH' % n, data[o:o + rec]))
            for o in range(0, len(data), rec)]


# ------------------------------------------------------------------ primitives
def up_masks(rows):
    n = len(rows)
    up = [0] * n
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            up[b.bit_length() - 1] |= 1 << i
            r ^= b
    return up


def masks_tables(rows):
    """(idl, ide, e) : ideal list, ideal flags, e[J] for every ideal J."""
    n = len(rows)
    full = (1 << n) - 1
    up = up_masks(rows)
    ordD = [0] * (1 << n)
    isid = bytearray(1 << n)
    isid[0] = 1
    idl = [0]
    for S in range(1, 1 << n):
        b = S & -S
        i = b.bit_length() - 1
        c = ordD[S ^ b] | rows[i]
        ordD[S] = c
        if c & (full ^ S) == 0:
            isid[S] = 1
            idl.append(S)
    e = {0: 1}
    for J in idl:
        if J == 0:
            continue
        t = 0
        m = J
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if up[i] & J == 0:
                t += e[J ^ b]
        e[J] = t
    return idl, isid, e, up


def pair_counts_scatter(rows, idl=None, e=None, up=None):
    """criterion.py-method: N[x][y] = #LE with x<y, one scatter pass over (ideal,filter)."""
    n = len(rows)
    full = (1 << n) - 1
    if idl is None:
        idl, isid, e, up = masks_tables(rows)
    # filters: a mask F is a filter iff its complement is an ideal; e(F) = e(full^F)
    ef = {}
    N = [[0] * n for _ in range(n)]
    for D in idl:
        C = full ^ D
        v = e[D]
        if not v:
            continue
        # e(C) : C is a filter, e(C) = e(ideal full^C ... ) -- compute by up-DP instead
        # we do the DP over filters directly
        pass
    # filter DP
    idq = [full ^ D for D in idl]
    F = {0: 1}
    for U in sorted(idq, key=lambda s: bin(s).count('1')):
        if U == 0:
            continue
        t = 0
        m = U
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & U == 0:      # i minimal in U
                t += F[U ^ b]
        F[U] = t
    for D in idl:
        C = full ^ D
        v = e[D]
        if not v:
            continue
        m = C
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & C:
                continue
            w = v * F[C ^ b]
            if not w:
                continue
            xx = D
            while xx:
                bb = xx & -xx
                x = bb.bit_length() - 1
                xx ^= bb
                N[x][i] += w
    return e[full], N


def rel_pairs(rows):
    n = len(rows)
    s = set()
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            s.add((b.bit_length() - 1, i))
            r ^= b
    return s


GRID = {Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1)}


def in_band(f):
    return 3 * f.numerator > f.denominator and 3 * f.numerator < 2 * f.denominator


def classify(rows, want_pairs=True):
    """-> dict(E, grid, band, pairs)     grid = every incomparable value on the grid"""
    idl, isid, e, up = masks_tables(rows)
    E, N = pair_counts_scatter(rows, idl, e, up)
    rel = rel_pairs(rows)
    n = len(rows)
    grid = True
    band = True
    pairs = {}
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in rel or (y, x) in rel:
                continue
            f = Fraction(N[x][y], E)
            if want_pairs:
                pairs[(x, y)] = f
            if in_band(f):
                band = False
                grid = False
            elif f not in GRID:
                grid = False
    return dict(E=E, N=N, grid=grid, band=band, pairs=pairs)


# ------------------------------------------------------------------ tower test
def strip(rows, kill):
    keep = [i for i in range(len(rows)) if i not in kill]
    idx = {i: k for k, i in enumerate(keep)}
    out = []
    for i in keep:
        r = 0
        for j in keep:
            if rows[i] >> j & 1:
                r |= 1 << idx[j]
        out.append(r)
    return tuple(out)


def is_tower(rows):
    n = len(rows)
    if n <= 1:
        return True
    mins = [i for i in range(n) if rows[i] == 0]
    if len(mins) == 1:
        i = mins[0]
        for k in range(n):
            if k != i and not (rows[k] >> i & 1):
                return False
        return is_tower(strip(rows, {i}))
    if len(mins) == 2:
        for a, b in (tuple(mins), tuple(reversed(mins))):
            cand = [k for k in range(n) if rows[k] == (1 << b)]
            if len(cand) != 1:
                continue
            c = cand[0]
            if rows[c] >> a & 1:
                continue
            ok = True
            for k in range(n):
                if k in (a, b, c):
                    continue
                if not ((rows[k] >> a & 1) and (rows[k] >> c & 1)):
                    ok = False
                    break
            if ok:
                return is_tower(strip(rows, {a, b, c}))
        return False
    return False


# ------------------------------------------------------------------ windows
def upsets(rows, up=None):
    n = len(rows)
    if up is None:
        up = up_masks(rows)
    out = []
    for S in range(1 << n):
        c = 0
        m = S
        while m:
            b = m & -m
            c |= up[b.bit_length() - 1] | b
            m ^= b
        if c == S:
            out.append(S)
    return out


def insert_below(rows, C):
    n = len(rows)
    q = list(rows)
    q.append(0)
    for i in range(n):
        if C >> i & 1:
            q[i] |= 1 << n
    return tuple(q)


def sigma_vector(rows, C, idl, e):
    """star formula (desk-5 Cor 2.4):  sigma(x) = mu(D \\ up x)/mu, D = P\\C, mu = e(Q)."""
    n = len(rows)
    full = (1 << n) - 1
    D = full ^ C
    # ideals of P contained in D  (= ideals of the sub-ideal D)
    sub = [J for J in idl if J & C == 0]
    F = efilt(rows)
    mass = {}
    mu = 0
    for J in sub:
        m = e[J] * F[full ^ J]
        mass[J] = m
        mu += m
    sig = {}
    for x in range(n):
        if not (D >> x & 1):
            continue
        tot = 0
        for J in sub:
            if J >> x & 1:
                continue
            tot += mass[J]
        sig[x] = Fraction(tot, mu)
    return sig, mu


_FILT = {}


def efilt(rows):
    key = rows
    if key in _FILT:
        return _FILT[key]
    n = len(rows)
    full = (1 << n) - 1
    idl, isid, e, up = masks_tables(rows)
    F = {0: 1}
    for U in sorted([full ^ D for D in idl], key=lambda s: bin(s).count('1')):
        if U == 0:
            continue
        t = 0
        m = U
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & U == 0:
                t += F[U ^ b]
        F[U] = t
    _FILT[key] = F
    return F


def window_shape(rows, D):
    el = [i for i in range(len(rows)) if D >> i & 1]
    k = len(el)
    if k == 0:
        return "empty"
    if k == 1:
        return "pt"
    rel = 0
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                rel += 1
    if k == 2:
        return "chain2" if rel == 1 else "antichain2"
    # antichain iff rel == 0
    if rel == 0:
        return "antichain%d" % k
    return "d%d-rel%d" % (k, rel)


# ------------------------------------------------------------------ selftest
def brute(rows):
    n = len(rows)
    rel = rel_pairs(rows)
    E = 0
    N = [[0] * n for _ in range(n)]
    for p in permutations(range(n)):
        pos = {v: i for i, v in enumerate(p)}
        if all(pos[a] < pos[b] for (a, b) in rel):
            E += 1
            for x in range(n):
                for y in range(x + 1, n):
                    if pos[x] < pos[y]:
                        N[x][y] += 1
                    else:
                        N[y][x] += 1
    return E, N


def selftest():
    bad = tot = 0
    for n in range(1, 7):
        for rows in read_bin(n):
            Eb, Nb = brute(rows)
            Ed, Nd = pair_counts_scatter(rows)
            tot += 1
            if Eb != Ed or Nb != Nd:
                bad += 1
                print("MISMATCH", n, rows)
    print("S0 brute-vs-DP: posets %d  e/pair mismatches %d" % (tot, bad))
    return bad == 0


def star_formula_test(PMAX=5):
    """S1: sigma by the star formula vs sigma by direct pair counts of Q."""
    bad = tot = 0
    for n in range(1, PMAX + 1):
        for rows in read_bin(n):
            idl, isid, e, up = masks_tables(rows)
            ups = upsets(rows, up)
            for C in ups:
                if C == 0:
                    continue
                sig, mu = sigma_vector(rows, C, idl, e)
                Q = insert_below(rows, C)
                EQ, NQ = pair_counts_scatter(Q)
                tot += 1
                if EQ != mu:
                    bad += 1
                    print("MU MISMATCH", n, rows, C, EQ, mu)
                    continue
                for x, f in sig.items():
                    if Fraction(NQ[n][x], EQ) != f:
                        bad += 1
                        print("SIGMA MISMATCH", n, rows, C, x, f, NQ[n][x], EQ)
    print("S1 star-formula vs direct Q pairs: windows %d  mismatches %d" % (tot, bad))
    return bad == 0


# ------------------------------------------------------------------ main faces
def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    PMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    t0 = time.time()
    ok = selftest() and star_formula_test(5)
    if not ok:
        print("PRIMITIVE VALIDATION FAILED -- stop")
        return

    print("\n=== F3/QM: poset spectrum census (band-clean vs all-on-grid) ===")
    print("n  reps  A000112  towers  A000930  grid  band  band&notgrid  |Min|>=3")
    for n in range(1, NMAX + 1):
        reps = read_bin(n)
        if not reps:
            continue
        nt = ng = nb = nbg = nmin3 = 0
        for rows in reps:
            if is_tower(rows):
                nt += 1
            c = classify(rows, want_pairs=False)
            if c['grid']:
                ng += 1
            if c['band']:
                nb += 1
                if not c['grid']:
                    nbg += 1
                    print("   BAND-NOT-GRID n=%d %s" % (n, rows))
            if sum(1 for i in range(n) if rows[i] == 0) >= 3:
                nmin3 += 1
        print("%d  %d  %d  %d  %d  %d  %d  %d  %d   t=%.1f" %
              (n, len(reps), A000112[n], nt, A000930[n], ng, nb, nbg, nmin3,
               time.time() - t0))

    print("\n=== F1/F2/F4: window census |P| <= %d ===" % PMAX)
    st = dict(win=0, starclean=0, gridwin=0, bandwin=0, dge3=0,
              grid_dge3=0, band_dge3=0, grid_anti=0, band_anti=0,
              naiveNontower=0, L1scope=0, L1fail=0, sigquant=0, sigbig=0,
              killers={}, shapes={})
    for n in range(1, PMAX + 1):
        reps = read_bin(n)
        for rows in reps:
            idl, isid, e, up = masks_tables(rows)
            ups = upsets(rows, up)
            for C in ups:
                if C == 0:
                    continue
                st['win'] += 1
                D = ((1 << n) - 1) ^ C
                sig, mu = sigma_vector(rows, C, idl, e)
                if any(in_band(f) for f in sig.values()):
                    continue                      # star sieve (rig test)
                st['starclean'] += 1
                kind = window_shape(rows, D)
                k = len(sig)
                c = classify(insert_below(rows, C), want_pairs=True)
                Q = insert_below(rows, C)
                if c['grid']:
                    st['gridwin'] += 1
                    if k >= 3:
                        st['grid_dge3'] += 1
                        print("   !! GRID-TIGHT |D|>=3", n, rows, "C", C, kind)
                    if kind.startswith("antichain"):
                        st['grid_anti'] += 1
                        print("   !! GRID-TIGHT D-ANTICHAIN", n, rows, "C", C, kind)
                    if not is_tower(Q):
                        print("   !! GRID-TIGHT NON-TOWER", n, rows, "C", C)
                if c['band']:
                    st['bandwin'] += 1
                    if k >= 3:
                        st['band_dge3'] += 1
                        print("   !! BAND-CLEAN |D|>=3", n, rows, "C", C, kind)
                    if kind.startswith("antichain"):
                        st['band_anti'] += 1
                        print("   !! BAND-CLEAN D-ANTICHAIN", n, rows, "C", C, kind)
                    if not is_tower(Q):
                        st['naiveNontower'] += 1
                        print("   !! BAND-CLEAN NON-TOWER", n, rows, "C", C, kind)
                    # L1 scope: incomparable pairs inside D
                    elD = [i for i in range(n) if D >> i & 1]
                    for ii, a in enumerate(elD):
                        for b in elD[ii + 1:]:
                            if (a, b) in rel_pairs(rows) or (b, a) in rel_pairs(rows):
                                continue
                            st['L1scope'] += 1
                            if not max(sig[a], sig[b]) > Fraction(2, 3):
                                st['L1fail'] += 1
                                print("   !! L1 FAIL", n, rows, C, a, b, sig[a], sig[b])
                if k >= 2:
                    if all(f in GRID for f in sig.values()):
                        st['sigquant'] += 1
                    if any(f > Fraction(2, 3) for f in sig.values()):
                        st['sigbig'] += 1
                    for (x, y), f in c['pairs'].items():
                        if in_band(f):
                            tx = 'D' if (x < n and D >> x & 1) else ('z' if x == n else 'C')
                            ty = 'D' if (y < n and D >> y & 1) else ('z' if y == n else 'C')
                            key = ''.join(sorted((tx, ty)))
                            st['killers'][key] = st['killers'].get(key, 0) + 1
                    st['shapes'][kind] = st['shapes'].get(kind, 0) + 1
        print("  |P|=%d done t=%.1f  %s" % (n, time.time() - t0,
              json.dumps({k: v for k, v in st.items() if k not in ('killers', 'shapes')},
                         sort_keys=True)))
    print("\nFACES", json.dumps({k: v for k, v in st.items() if k not in ('killers', 'shapes')},
                                sort_keys=True))
    print("KILLERS", json.dumps(st['killers'], sort_keys=True))
    print("SHAPES(star-clean,|D|>=2)", json.dumps(st['shapes'], sort_keys=True))
    print("t=%.1f" % (time.time() - t0))


if __name__ == "__main__":
    main()