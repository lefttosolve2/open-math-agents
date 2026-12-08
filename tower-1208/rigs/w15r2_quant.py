"""Desk R2A (20261207) -- quantization rig.  OWN CODE (independent of w5/w7/w9/w10).

Primitives (all my own, validated against brute-force linear-extension enumeration):
  * poset = tuple rows, rows[i] = bitmask of the down-set of i (transitive closure given)
  * ideals(rows), e[.] by the maximal-element recursion over ideals
  * N[x][y] = #LE with x before y, by a 4-state ideal DP (phase = (x placed?, y placed?))
  * lam(x,y) = Fraction(N[x][y], e)
  * in_band(lam)  = 1/3 < lam < 2/3                (the RIG's "naive"/star-sieve test)
  * on_grid(lam)  = lam in {0,1/3,2/3,1}           (the PAPER's  §1 z-tight test)
  * is_tower(rows) = recursive block stripping (bottom block • or V3)

Census faces:
  F1  class-rep counts vs A000112 (bin read)
  F2  per order n: band-clean / grid / band-clean-and-not-grid (QM counterexample count)
  F3  window census (P, up-set C) -> Q = P+z: grid-tight vs star-clean, by window shape
  F4  L1 (pair dominance) failures
  F5  sigma-census over D on star-clean windows with a D-antichain:
        #windows with EVERY sigma(x) in {1/3,2/3}   (Thm N: expect 0)
  F6  QM deep family: scaled seeds (3,3,2,1)*s and clone ladder
Usage: python w15r2_quant.py [NMAX] [PMAX]
"""
import sys, os, struct, time, json
from fractions import Fraction
from itertools import permutations

BIN = r"C:\Users\user\shop4\data\fence-1206\lvl%d.bin"
A000112 = [1, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231, 2567284]


# ---------------------------------------------------------------- bin read
def read_bin(n):
    path = BIN % n
    if not os.path.exists(path):
        return []
    rec = 2 * n
    data = open(path, 'rb').read()
    assert len(data) % rec == 0
    out = []
    for off in range(0, len(data), rec):
        out.append(tuple(struct.unpack('<%dH' % n, data[off:off + rec])))
    return out


# ---------------------------------------------------------------- primitives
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


def ideals(rows):
    """all down-closed masks, as a list ordered by popcount."""
    n = len(rows)
    full = (1 << n) - 1
    order = [0] * (1 << n)
    close = [0] * (1 << n)
    for S in range(1, 1 << n):
        b = S & -S
        i = b.bit_length() - 1
        prev = S ^ b
        c = close[prev] | rows[i]
        close[S] = c
        if c & (full ^ S) == 0:
            order[S] = 1
    return [S for S in range(1 << n) if order[S]]


def e_of(rows, idl=None):
    """e[J] for every ideal J, by the maximal-element recursion."""
    n = len(rows)
    if idl is None:
        idl = ideals(rows)
    e = {0: 1}
    for J in sorted(idl, key=lambda s: bin(s).count('1')):
        if J == 0:
            continue
        tot = 0
        # maximal elements of J: x in J with no y in J above x
        up = up_masks(rows)
        m = J
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if up[i] & J:
                continue
            tot += e.get(J ^ b, 0)
        e[J] = tot
    return e


def esup(rows):
    return e_of(rows)[(1 << len(rows)) - 1]


def pair_counts(rows, idl=None):
    """e and N[x][y] (#LE with x before y).  4-phase ideal DP."""
    n = len(rows)
    full = (1 << n) - 1
    if idl is None:
        idl = ideals(rows)
    up = up_masks(rows)
    idls = sorted(idl, key=lambda s: bin(s).count('1'))
    emask = {}
    e = {0: 1}
    for J in idls:
        if J == 0:
            continue
        tot = 0
        m = J
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if up[i] & J:
                continue
            tot += e[J ^ b]
        e[J] = tot
    E = e[full]
    N = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            if x == y:
                continue
            # phase 0 neither, 1 x only, 2 x then y, 3 y first/only
            H = [{0: 1}, {}, {}, {}]
            for J in idls:
                if J == 0:
                    continue
                a0 = a1 = a2 = a3 = 0
                m = J
                while m:
                    b = m & -m
                    i = b.bit_length() - 1
                    m ^= b
                    if up[i] & J:
                        continue
                    Jp = J ^ b
                    g0 = H[0].get(Jp, 0)
                    g1 = H[1].get(Jp, 0)
                    g2 = H[2].get(Jp, 0)
                    g3 = H[3].get(Jp, 0)
                    if i == x:
                        a1 += g0 + g1
                        a2 += g2
                        a3 += g3
                    elif i == y:
                        a3 += g0 + g3
                        a2 += g1 + g2
                    else:
                        a0 += g0
                        a1 += g1
                        a2 += g2
                        a3 += g3
                if a0:
                    H[0][J] = a0
                if a1:
                    H[1][J] = a1
                if a2:
                    H[2][J] = a2
                if a3:
                    H[3][J] = a3
            N[x][y] = H[2].get(full, 0)
    return E, N


def lam_of(N, E):
    n = len(N)
    return [[Fraction(N[x][y], E) if x != y else None for y in range(n)] for x in range(n)]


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


def spectrum(rows):
    """(E, dict (x,y)->lam for incomparable unordered pairs, worst deviation info)"""
    E, N = pair_counts(rows)
    rel = rel_pairs(rows)
    pairs = {}
    n = len(rows)
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in rel or (y, x) in rel:
                continue
            pairs[(x, y)] = Fraction(N[x][y], E)
    return E, pairs


def band_clean(rows):
    E, pr = spectrum(rows)
    if not pr:
        return E, pr, True, True
    for f in pr.values():
        if in_band(f):
            return E, pr, False, None
    grid = all(f in GRID for f in pr.values())
    return E, pr, True, grid


# ---------------------------------------------------------------- tower test
def strip(rows, kill):
    """remove the elements in kill, relabel the rest 0..m-1"""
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


# ---------------------------------------------------------------- windows
def upsets(rows):
    """all up-set masks (including empty), as a sorted list"""
    n = len(rows)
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
    """Q = P + z with z < every element of C, z perp the rest."""
    n = len(rows)
    q = []
    for i in range(n):
        r = rows[i]
        # elements of C gain nothing below; z is below C only
        q.append(r)
    zrow = 0  # nothing below z: z is minimal, incomparable to P\C
    q.append(zrow)
    # add z into the down-sets of the elements of C
    for i in range(n):
        if C >> i & 1:
            q[i] |= 1 << n
    return tuple(q)


def window_kind(rows, D):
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
    return "d%d-rel%d" % (k, rel)


# ---------------------------------------------------------------- brute force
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
                for y in range(n):
                    if x != y and pos[x] < pos[y]:
                        N[x][y] += 1
    return E, N


def selftest():
    """brute force vs DP on every class rep of order <= 6"""
    bad = 0
    tot = 0
    for n in range(1, 7):
        for rows in read_bin(n):
            Eb, Nb = brute(rows)
            Ed, Nd = pair_counts(rows)
            tot += 1
            if Eb != Ed or Nb != Nd:
                bad += 1
                print("MISMATCH", n, rows, Eb, Ed)
    print("SELFTEST brute-vs-DP: posets", tot, "mismatches", bad)
    return bad == 0


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    PMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    t0 = time.time()
    if not selftest():
        print("SELFTEST FAILED")
        return
    print("=== F1/F2: spectrum census by order")
    hdr = "n  reps  towers  grid  bandclean  bandC_not_grid"
    print(hdr)
    for n in range(1, NMAX + 1):
        reps = read_bin(n)
        nt = ng = nb = nbg = 0
        for rows in reps:
            if is_tower(rows):
                nt += 1
            E, pr, bc, grid = band_clean(rows)
            if bc:
                nb += 1
                if grid:
                    ng += 1
                else:
                    nbg += 1
                    print("   QM-COUNTEREXAMPLE band-clean not grid:", n, rows, pr)
        print("%d  %d  %d  %d  %d  %d   (A000112 %d)  t=%.1f" %
              (n, len(reps), nt, ng, nb, nbg, A000112[n], time.time() - t0))
    print()
    print("=== F3/F4/F5: window census |P| <= %d" % PMAX)
    stats = dict(win=0, gridwin=0, gridwin_dge3=0, gridwin_anti2=0,
                 starclean=0, starclean_anti2=0, naive=0, naive_dge3=0,
                 L1fail=0, SIGquant=0, SIGbig=0, killers={})
    for n in range(1, PMAX + 1):
        reps = read_bin(n)
        for rows in reps:
            ups = upsets(rows)
            idl = ideals(rows)
            for C in ups:
                if C == 0:
                    continue
                D = ((1 << n) - 1) ^ C
                Q = insert_below(rows, C)
                stats['win'] += 1
                # star values sigma(x) = lam_Q(z,x) for x in D
                EQ, NQ = pair_counts(Q)
                relQ = rel_pairs(Q)
                lamQ = lambda x, y: Fraction(NQ[x][y], EQ)
                # star sieve (rig test): sigma(x) not in open band for all x in D
                elD = [i for i in range(n) if D >> i & 1]
                sig = {}
                starok = True
                for x in elD:
                    f = lamQ(n, x)
                    sig[x] = f
                    if in_band(f):
                        starok = False
                if not starok:
                    continue
                stats['starclean'] += 1
                kind = window_kind(rows, D)
                # grid-tight test on Q (all incomparable pairs on the grid)
                grid = True
                bandclean = True
                killers = []
                for x in range(n + 1):
                    for y in range(x + 1, n + 1):
                        if (x, y) in relQ or (y, x) in relQ:
                            continue
                        f = lamQ(x, y)
                        if in_band(f):
                            bandclean = False
                            tx = 'D' if (x < n and D >> x & 1) else ('z' if x == n else 'C')
                            ty = 'D' if (y < n and D >> y & 1) else ('z' if y == n else 'C')
                            killers.append(tx + ty)
                        if f not in GRID:
                            grid = False
                if bandclean:
                    stats['naive'] += 1
                    if len(elD) >= 3:
                        stats['naive_dge3'] += 1
                        print("   NAIVE with |D|>=3 !", n, rows, "C", C, kind)
                if grid:
                    stats['gridwin'] += 1
                    if len(elD) >= 3:
                        stats['gridwin_dge3'] += 1
                        print("   GRID-TIGHT with |D|>=3 !", n, rows, "C", C, kind)
                    if kind.startswith("antichain"):
                        stats['gridwin_anti2'] += 1
                # L1 on all incomparable pairs inside D
                for ii, a in enumerate(elD):
                    for b in elD[ii + 1:]:
                        if (a, b) in relQ or (b, a) in relQ:
                            continue
                        if not (max(sig[a], sig[b]) > Fraction(2, 3)):
                            stats['L1fail'] += 1
                            print("   L1 FAIL", n, rows, C, a, b, sig[a], sig[b])
                if kind.startswith("antichain") or (len(elD) >= 3):
                    stats['starclean_anti2'] += 1
                    if all(f in GRID for f in sig.values()):
                        stats['SIGquant'] += 1
                        print("   SIG-QUANTIZED star-clean window:", n, rows, C, kind,
                              {k: str(v) for k, v in sig.items()})
                    if any(f > Fraction(2, 3) for f in sig.values()):
                        stats['SIGbig'] += 1
                    for kk in killers:
                        stats['killers'][kk] = stats['killers'].get(kk, 0) + 1
        print("  level %d done t=%.1f  %s" % (n, time.time() - t0,
              {k: v for k, v in stats.items() if k != 'killers'}))
    print()
    print("FACES:", json.dumps({k: v for k, v in stats.items() if k != 'killers'},
                               sort_keys=True))
    print("KILLERS:", json.dumps(stats['killers'], sort_keys=True))
    print("t=%.1f" % (time.time() - t0))


if __name__ == "__main__":
    main()