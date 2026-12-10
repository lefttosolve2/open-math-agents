"""Certified upper bound for the ground-state energy per site e0 of the spin-1/2 Heisenberg
antiferromagnet on the pyrochlore lattice
(https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet).

Method (details and proofs in README.md).  The lattice is tiled by translates of one cluster of
384 sites (16 "rings" of 24 sites; a ring is four hexagons joined cyclically).  The trial state is
the product over the translates of one explicit cluster vector Psi with integer coordinates in a
product basis.  Psi is invariant under the global spin flip and has total S^z = 0, so <S_i> = 0 at
every site and bonds between different translates contribute exactly 0.  Hence

        e0  <=  <Psi|H_C|Psi> / (384 <Psi|Psi>),

H_C = sum of S_i.S_j over all nearest-neighbour bonds inside the cluster.  The right-hand side is
evaluated EXACTLY (Python integers / Fractions; NumPy int64 only where a checked bound excludes
overflow).  Floating point is used only to guess good vectors and coefficients: any guess gives a
valid bound.  The lower end -3/4 is the elementary bound of the problem statement, not recomputed.

Last line printed: {"interval": ["-3/4", "<upper bound, rounded up to 9 decimals>"]}.
Python 3.12, NumPy; about 1 minute on one core, about 1 GB of memory.
"""
import os, json, time, itertools
from fractions import Fraction
# one core is available: keep the BLAS library behind NumPy from starting extra threads
# (set before NumPy is imported; this affects speed only)
for _var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_var] = "1"
import numpy as np

T0 = time.time()
def log(*a):
    print("[%6.1fs]" % (time.time() - T0), *a, flush=True)

DEPTH = 1          # number of local vectors per link end and spin component (1: no Krylov vectors)
NS = 24            # sites per ring
NB = 40            # bonds per ring
BITS = 15          # the integer vector psi0 has entries of magnitude <= 2^BITS

# ----------------------------------------------------------------------------
# 0. The cluster (found offline by a search; everything needed is re-checked below)
# ----------------------------------------------------------------------------
# Integer coordinates: the conventional cubic cell has side 4.  Pyrochlore sites are R + b with R in
# the fcc lattice F = {R in (2Z)^3 : R1+R2+R3 = 0 mod 4} and b one of the four vectors BASIS below;
# nearest neighbours are the pairs of sites at squared distance 2.
BASE_RINGS = [
    [(5,4,1), (5,5,0), (6,5,-1), (7,4,-1), (7,3,0), (6,3,1), (8,3,-1), (8,4,0), (9,5,0), (10,5,-1), (10,4,-2), (9,3,-2),
     (5,6,-1), (5,7,-2), (6,8,-2), (7,8,-1), (7,7,0), (6,6,0), (8,7,-1), (8,8,0), (9,8,1), (10,7,1), (10,6,0), (9,6,-1)],
    [(5,7,-6), (5,6,-5), (6,5,-5), (7,5,-6), (7,6,-7), (6,7,-7), (8,5,-7), (8,6,-6), (9,6,-5), (10,5,-5), (10,4,-6), (9,4,-7),
     (5,5,-4), (5,4,-3), (6,4,-2), (7,5,-2), (7,6,-3), (6,6,-4), (8,5,-3), (8,6,-2), (9,7,-2), (10,7,-3), (10,6,-4), (9,5,-4)],
    [(5,3,-2), (5,2,-1), (6,1,-1), (7,1,-2), (7,2,-3), (6,3,-3), (8,1,-3), (8,2,-2), (9,2,-1), (10,1,-1), (10,0,-2), (9,0,-3),
     (5,1,0), (5,0,1), (6,0,2), (7,1,2), (7,2,1), (6,2,0), (8,1,1), (8,2,2), (9,3,2), (10,3,1), (10,2,0), (9,1,0)],
    [(5,0,-3), (5,1,-4), (6,1,-5), (7,0,-5), (7,-1,-4), (6,-1,-3), (8,-1,-5), (8,0,-4), (9,1,-4), (10,1,-5), (10,0,-6), (9,-1,-6),
     (5,2,-5), (5,3,-6), (6,4,-6), (7,4,-5), (7,3,-4), (6,2,-4), (8,3,-5), (8,4,-4), (9,4,-3), (10,3,-3), (10,2,-4), (9,2,-5)],
]
BLOCKS = [(0, 0, 0), (0, 0, 8), (0, 8, 0), (0, 8, 8)]
RINGS = [[(p[0] + t[0], p[1] + t[1], p[2] + t[2]) for p in ring] for t in BLOCKS for ring in BASE_RINGS]
LAT = [(0, 0, 16), (0, 16, 0), (6, 4, 2)]       # translations that tile the lattice with the cluster

# ----------------------------------------------------------------------------
# 1. Geometry, in exact integer arithmetic
# ----------------------------------------------------------------------------
BASIS = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]

def in_fcc(v):
    return all(c % 2 == 0 for c in v) and sum(v) % 4 == 0

def is_site(p):
    return any(in_fcc((p[0] - b[0], p[1] - b[1], p[2] - b[2])) for b in BASIS)

def is_bond(p, q):
    return sum((a - b) ** 2 for a, b in zip(p, q)) == 2

def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

def in_lattice(d, lat):
    """Is the integer vector d an integer combination of the rows of lat?  (Cramer's rule.)"""
    D = det3(lat)
    for k in range(3):
        m = [list(r) for r in lat]
        m[k] = list(d)
        if det3(m) % D != 0:
            return False
    return True

def check_tiling(RINGS, LAT):
    """The translates of the cluster by the lattice LAT partition the set of pyrochlore sites."""
    R = len(RINGS)
    sites = [p for ring in RINGS for p in ring]
    assert all(len(ring) == NS for ring in RINGS)
    assert all(is_site(p) for p in sites) and len(set(sites)) == NS * R
    # sanity check of the model: every site has exactly 6 nearest neighbours (squared distance 2)
    nbv = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(c * c for c in v) == 2]
    for p in sites:
        assert sum(is_site((p[0] + v[0], p[1] + v[1], p[2] + v[2])) for v in nbv) == 6
    # LAT is a sublattice of the fcc translation lattice F, of index NS*R/4 (a cell of F has volume 16),
    # so there are exactly NS*R classes of sites modulo LAT
    assert all(in_fcc(g) for g in LAT)
    D = abs(det3(LAT))
    assert D % 16 == 0 and 4 * (D // 16) == NS * R
    # the NS*R cluster sites are pairwise inequivalent modulo LAT: one site in every class
    for p, q in itertools.combinations(sites, 2):
        assert not in_lattice((p[0] - q[0], p[1] - q[1], p[2] - q[2]), LAT)

def find_bonds(RINGS):
    """All nearest-neighbour bonds between sites of the cluster."""
    R = len(RINGS)
    # bonds inside each ring: the same index pairs for every ring
    def ring_bonds(ring):
        return sorted((i, j) for i in range(NS) for j in range(i + 1, NS) if is_bond(ring[i], ring[j]))
    REFB = ring_bonds(RINGS[0])
    assert len(REFB) == NB
    for ring in RINGS:
        assert ring_bonds(ring) == REFB
    # bonds between different rings: they must form complete 2x2 blocks {i1,i2} x {j1,j2} ("links"),
    # so that their sum is (S_i1 + S_i2).(S_j1 + S_j2)
    links = []          # (ring a, (i1, i2), ring b, (j1, j2)) with a < b
    for a in range(R):
        for b in range(a + 1, R):
            todo = {(i, j) for i in range(NS) for j in range(NS) if is_bond(RINGS[a][i], RINGS[b][j])}
            while todo:
                i, j = min(todo)
                I = tuple(sorted(set(x for x, y in todo if y == j)))
                J = tuple(sorted(set(y for x, y in todo if x == i)))
                assert len(I) == 2 and len(J) == 2
                block = {(x, y) for x in I for y in J}
                assert block <= todo
                todo -= block
                links.append((a, I, b, J))
    return REFB, links

# ----------------------------------------------------------------------------
# 2. One ring: Hilbert space sectors and exact integer operators
# ----------------------------------------------------------------------------
class Sector:
    """States of NS spins with k up spins (bit i = 1: site i up), in increasing order."""
    def __init__(self, k, popc, bonds):
        allst = np.arange(1 << NS, dtype=np.int32)
        self.st = allst[popc == k]
        self.dim = len(self.st)
        self.rank = np.full(1 << NS, -1, dtype=np.int32)
        self.rank[self.st] = np.arange(self.dim, dtype=np.int32)
        del allst
        self.bonds = bonds
        self.diag = None

    def build(self):
        """tables for the action of 4*H_ring on this sector"""
        self.diag = np.zeros(self.dim, dtype=np.int64)
        self.idx = []
        for (i, j) in self.bonds:
            diff = ((self.st >> i) & 1) != ((self.st >> j) & 1)
            self.diag += np.where(diff, -1, 1)
            t = self.rank[self.st ^ ((1 << i) | (1 << j))]
            assert t[diff].min() >= 0
            self.idx.append(np.where(diff, t, self.dim).astype(np.int32))   # index dim = padded zero

    def free(self):
        self.diag = None
        self.idx = None

    def h4(self, x):
        """4*H_ring x, where H_ring = sum over the ring bonds of S_i.S_j and
        4 S_i.S_j = sigma^z_i sigma^z_j + 2 (S^+_i S^-_j + S^-_i S^+_j)  (an integer matrix).
        Works for float64 (Lanczos guess) and for int64 (exact) vectors."""
        xp = np.concatenate([x, np.zeros(1, dtype=x.dtype)])
        y = self.diag.astype(x.dtype) * x
        for t in self.idx:
            y += 2 * xp[t]
        return y

    def sig(self, i):
        """diagonal of sigma^z_i = 2 S^z_i"""
        return (2 * ((self.st >> i) & 1) - 1).astype(np.int64)

def exact_dot(u, w):
    """Exact dot product of two integer vectors (as a Python int).  The bound guarantees that
    no partial sum can leave the int64 range, so np.dot (wrapping int64 arithmetic) is exact."""
    u = u.astype(np.int64, copy=False)
    w = w.astype(np.int64, copy=False)
    mu = int(np.abs(u).max()); mw = int(np.abs(w).max())
    assert mu * mw * len(u) < (1 << 62)
    return int(np.dot(u, w))

def lanczos_ground(sec, nrestart=6, K=10):
    """Floating-point guess for the ground state of the ring in the Sz=0 sector, in the
    subspace even under the global spin flip (which reverses the state order).  Only a guess:
    nothing below relies on its accuracy."""
    rng = np.random.default_rng(12345)
    v = rng.standard_normal(sec.dim)
    v = v + v[::-1]
    v /= np.linalg.norm(v)
    theta = None
    for it in range(nrestart):
        V = [v]
        al = []
        be = []
        for j in range(min(K, sec.dim)):
            w = sec.h4(V[j])
            al.append(float(w @ V[j]))
            for rep in range(2):
                for q in V:
                    w -= (w @ q) * q
            b = float(np.linalg.norm(w))
            if b < 1e-9 or j == min(K, sec.dim) - 1:
                break
            be.append(b)
            V.append(w / b)
        k = len(al)
        Tm = np.diag(al) + np.diag(be[:k - 1], 1) + np.diag(be[:k - 1], -1)
        ev, evec = np.linalg.eigh(Tm)
        v = sum(evec[j, 0] * V[j] for j in range(k))
        v = v + v[::-1]
        v /= np.linalg.norm(v)
        theta = ev[0]
        del V
        log("  Lanczos restart %d: E_ring/site ~ %.9f" % (it, theta / (4 * NS)))
    return v, theta

def to_int(x, bits):
    """round a float vector to an integer vector with entries of magnitude <= 2^bits"""
    return np.rint(x * ((1 << bits) / np.abs(x).max())).astype(np.int32)

def next_krylov(v, hv):
    """integer vector close to a multiple of (H - <H>) v, given hv = 4 H v (any integer vector would do)"""
    vf = v.astype(np.float64)
    wf = hv.astype(np.float64)
    wf -= (wf @ vf) / (vf @ vf) * vf
    return to_int(wf, BITS + 1)

def raise_map(S0, S1, e):
    """index data for T^+_e = S^+_{i1} + S^+_{i2} from the Sz=0 sector to the Sz=+1 sector:
    for a state t of the Sz=+1 sector with spin i up, (S^+_i v)[t] = v[t with spin i down]."""
    out = []
    for i in e:
        up = np.nonzero((S1.st >> i) & 1)[0]
        src = S0.rank[S1.st[up] ^ (1 << i)]
        assert src.min() >= 0
        out.append((up, src))
    return out

def raise_end(S1, rmap, v):
    out = np.zeros(S1.dim, dtype=np.int64)
    for up, src in rmap:
        out[up] += v[src]
    return out

def local_algebra(S0, S1, psi0, ends, keep=None):
    """Local vectors of the ring and their exact matrix elements.

    Local vectors (all integer vectors on the 2^NS-dimensional ring space):
      0                      psi0                              (Sz = 0, flip-even)
      ('z', e, d)            z_{e,d}                           (Sz = 0, flip-odd)
      ('p', e, d)            p_{e,d}                           (Sz = +1)
      ('m', e, d)            m_{e,d} := F p_{e,d}              (Sz = -1), F = global spin flip of the ring
    for every link end e = (i1, i2) in `ends` and d = 0..DEPTH-1, where
      z_{e,0} = 2 T^z_e psi0,  p_{e,0} = T^+_e psi0,  T_e = S_{i1} + S_{i2},
    and z_{e,d+1}, p_{e,d+1} are integer roundings of Krylov vectors.
    Returns the labels and exact integer matrices (lists of lists of Python ints)
      G = <a|b>,  H4 = <a|4 H_ring|b>,  Z[e] = <a|2 T^z_e|b>,  P[e] = <a|T^+_e|b>.
    """
    n0 = 1 + DEPTH * len(ends); n1 = DEPTH * len(ends)
    M = n0 + 2 * n1
    G = [[0] * M for _ in range(M)]
    H4 = [[0] * M for _ in range(M)]
    # --- Sz = 0 sector
    S0.build()
    V0 = []; lab0 = []; par0 = []
    def add0(v, label, parity):
        hv = S0.h4(v.astype(np.int64))                       # exact 4 H_ring v
        V0.append(v); lab0.append(label); par0.append(parity)
        b = len(V0) - 1
        for a in range(b + 1):                               # G and H4 are symmetric matrices
            G[a][b] = G[b][a] = exact_dot(V0[a], v)
            H4[a][b] = H4[b][a] = exact_dot(V0[a], hv)
        return hv
    add0(psi0, 0, 1)
    for e in ends:
        i1, i2 = e
        z = ((S0.sig(i1) + S0.sig(i2)) * psi0).astype(np.int32)        # 2 T^z_e psi0
        for d in range(DEPTH):
            hz = add0(z, ('z', e, d), -1)
            if d + 1 < DEPTH:
                z = next_krylov(z, hz)
    S0.free()
    # exact symmetry checks: F reverses the order of the Sz=0 sector
    for v, s in zip(V0, par0):
        assert np.array_equal(v[::-1], s * v)
        assert int(np.abs(v).max()) <= (1 << (BITS + 1))
    log("  Sz=0 local vectors and their Gram/Hamiltonian matrices done (%d vectors)" % n0)
    # --- Sz = +1 sector
    S1.build()
    V1 = []; lab1 = []
    def add1(v, label):
        hv = S1.h4(v.astype(np.int64))
        V1.append(v); lab1.append(label)
        b = len(V1) - 1
        for a in range(b + 1):
            g = exact_dot(V1[a], v); h = exact_dot(V1[a], hv)
            for off in (n0, n0 + n1):                        # <Fp|Fp'> = <p|p'> and <Fp|H|Fp'> = <p|H|p'>
                G[off + a][off + b] = G[off + b][off + a] = g
                H4[off + a][off + b] = H4[off + b][off + a] = h
        return hv
    for e in ends:
        p = raise_end(S1, raise_map(S0, S1, e), psi0).astype(np.int32)   # T^+_e psi0
        for d in range(DEPTH):
            hp = add1(p, ('p', e, d))
            if d + 1 < DEPTH:
                p = next_krylov(p, hp)
    S1.free()
    for v in V1:
        assert int(np.abs(v).max()) <= (1 << (BITS + 1))
    log("  Sz=+1 local vectors and their Gram/Hamiltonian matrices done (%d vectors)" % n1)
    labels = lab0 + lab1 + [('m',) + l[1:] for l in lab1]
    Z = {}; P = {}
    for e in ends:
        i1, i2 = e
        sz0 = S0.sig(i1) + S0.sig(i2)
        sz1 = S1.sig(i1) + S1.sig(i2)
        Zm = [[0] * M for _ in range(M)]
        Pm = [[0] * M for _ in range(M)]
        rmap = raise_map(S0, S1, e)
        for b in range(n0):
            zb = sz0 * V0[b]
            for a in range(b + 1):
                Zm[a][b] = Zm[b][a] = exact_dot(V0[a], zb)    # 2T^z is diagonal, hence symmetric
            tb = raise_end(S1, rmap, V0[b])                  # T^+_e V0[b], in the Sz=+1 sector
            for a in range(n1):
                x = exact_dot(V1[a], tb)
                Pm[n0 + a][b] = x                             # <p_a|T^+|v_b>
                # <v_b|T^+|m_a> = <m_a|T^-|v_b> = <p_a|F T^-|v_b> = <p_a|T^+ F|v_b> = parity(v_b) <p_a|T^+|v_b>
                Pm[b][n0 + n1 + a] = par0[b] * x
        for b in range(n1):
            zb = sz1 * V1[b]
            for a in range(b + 1):
                x = exact_dot(V1[a], zb)
                Zm[n0 + a][n0 + b] = Zm[n0 + b][n0 + a] = x
                Zm[n0 + n1 + a][n0 + n1 + b] = Zm[n0 + n1 + b][n0 + n1 + a] = -x     # F (2T^z) F = -2T^z
        Z[e] = Zm; P[e] = Pm
    log("  link-end operator matrices done (%d ends)" % len(ends))
    if keep is not None:
        keep.append((V0, V1))
    return labels, G, H4, Z, P

# ----------------------------------------------------------------------------
# 3. The cluster: trial functions and exact evaluation
# ----------------------------------------------------------------------------
# A "configuration" is a product vector over the rings of the cluster: a tuple of (ring, label),
# sorted by ring, listing the rings that are NOT in the vector psi0 together with the label of
# their local vector.  A trial function is a list of (rational coefficient, configuration).

def link_functions(links):
    """For every link (a, ea, b, eb) and depths d, d2 two functions:
       zz:  z_{ea,d} (x) z_{eb,d2}      and      pm:  p_{ea,d} (x) m_{eb,d2} + m_{ea,d} (x) p_{eb,d2},
    all other rings in psi0.  Both are invariant under the global spin flip and have total Sz = 0."""
    out = []
    for (a, ea, b, eb) in links:
        fl = []
        for d in range(DEPTH):
            for d2 in range(DEPTH):
                fl.append([(Fraction(1), ((a, ('z', ea, d)), (b, ('z', eb, d2))))])
                fl.append([(Fraction(1), ((a, ('p', ea, d)), (b, ('m', eb, d2)))),
                           (Fraction(1), ((a, ('m', ea, d)), (b, ('p', eb, d2))))])
        out.append(fl)
    return out

def make_element(R, links, alg, K):
    """Returns element(c, c2) -> (n, h): exact integers
           n = g0^(K-R) <c|c2>,     h = g0^(K-R) <c|4 H_C|c2>,       g0 = <psi0|psi0>,
    for configurations c, c2 that together involve at most K-1 rings, where
        4 H_C = sum_rings 4 H_ring + sum_links [ (2T^z_A)(2T^z_B) + 2 T^+_A T^-_B + 2 T^-_A T^+_B ]
    is 4 times the sum of S_i.S_j over ALL nearest-neighbour bonds inside the cluster."""
    labels, G, H4, Z, P = alg
    index = {l: i for i, l in enumerate(labels)}
    g0 = G[0][0]; h0 = H4[0][0]
    # A link term whose ring is in psi0 on both sides carries the factor <psi0|2T^z|psi0> or
    # <psi0|T^+-|psi0>; these vanish exactly (checked here on the exact matrices, not assumed).
    for e in Z:
        assert Z[e][0][0] == 0 and P[e][0][0] == 0
    bylink = {}
    for (a, ea, b, eb) in links:
        assert a < b
        bylink.setdefault((a, b), []).append((ea, eb))
    gpow = [g0 ** k for k in range(K + 1)]
    def element(c, c2):
        d1 = dict(c); d2 = dict(c2)
        inv = sorted(set(d1) | set(d2))                       # rings not in psi0 on at least one side
        k = len(inv)
        assert k < K
        ia = [index[d1[r]] if r in d1 else 0 for r in inv]
        ib = [index[d2[r]] if r in d2 else 0 for r in inv]
        g = [G[x][y] for x, y in zip(ia, ib)]
        nzero = [t for t in range(k) if g[t] == 0]
        if len(nzero) > 2:                                    # every term of H_C acts on at most 2 rings
            return 0, 0
        def prod_except(skip):
            p = 1
            for t in range(k):
                if t not in skip:
                    p *= g[t]
            return p
        n = 0; h = 0
        if not nzero:
            pg = prod_except(())
            n = pg * gpow[K - k]
            h = (R - k) * h0 * pg * gpow[K - k - 1]           # ring terms of the R-k rings not involved
        if len(nzero) <= 1:                                   # ring terms of the involved rings
            for t in range(k):
                if nzero and nzero[0] != t:
                    continue
                x = H4[ia[t]][ib[t]]
                if x:
                    h += x * prod_except((t,)) * gpow[K - k]
        for t in range(k):                                    # link terms between two involved rings
            for u in range(t + 1, k):
                if any(z != t and z != u for z in nzero):
                    continue
                pairs = bylink.get((inv[t], inv[u]))
                if not pairs:
                    continue
                s = 0
                for (ea, eb) in pairs:
                    s += (Z[ea][ia[t]][ib[t]] * Z[eb][ia[u]][ib[u]]
                          + 2 * P[ea][ia[t]][ib[t]] * P[eb][ib[u]][ia[u]]       # T^+_A T^-_B
                          + 2 * P[ea][ib[t]][ia[t]] * P[eb][ia[u]][ib[u]])      # T^-_A T^+_B
                if s:
                    h += s * prod_except((t, u)) * gpow[K - k]
        return n, h
    return element, gpow[K]

def solve_trial(R, alg, functions, element, gK):
    """Best combination of the trial functions.  Floating point is used only to guess the
    coefficients x; the returned Rayleigh quotient <Psi|4H_C|Psi>/<Psi|Psi> of
    Psi = sum_k x_k B_k is an exact Fraction."""
    labels, G = alg[0], alg[1]
    index = {l: i for i, l in enumerate(labels)}
    typ = [0 if l == 0 else {'z': 1, 'p': 2, 'm': 3}[l[0]] for l in labels]
    # local vectors of different types are exactly orthogonal (checked on the exact Gram matrix)
    for a in range(len(labels)):
        for b in range(len(labels)):
            if typ[a] != typ[b]:
                assert G[a][b] == 0
    cfgs = []; owner = []; coef = []
    seen = set()
    for k, f in enumerate(functions):
        for co, c in f:
            assert c not in seen and list(c) == sorted(c) and len(set(r for r, _ in c)) == len(c)
            seen.add(c)
            cfgs.append(c); owner.append(k); coef.append(co)
    nc = len(cfgs); nb = len(functions)
    T = np.zeros((nc, R), dtype=np.uint8)
    for i, c in enumerate(cfgs):
        for r, l in c:
            T[i, r] = typ[index[l]]
    # If two configurations differ in type on 3 or more rings, at least 3 Gram factors vanish and
    # the matrix elements of 1 and of H_C are zero; all other pairs are evaluated exactly.
    ent = []
    for i in range(nc):
        dist = (T[i:] != T[i]).sum(axis=1)
        for j in np.nonzero(dist <= 2)[0]:
            j = int(j) + i
            n, h = element(cfgs[i], cfgs[j])
            if n or h:
                ent.append((i, j, n, h))
    # floating-point guess of the coefficients (generalised symmetric eigenproblem)
    Nf = np.zeros((nb, nb)); Hf = np.zeros((nb, nb))
    cf = [float(x) for x in coef]
    for (i, j, n, h) in ent:
        a, b = owner[i], owner[j]
        w = cf[i] * cf[j]
        Nf[a, b] += w * (n / gK); Hf[a, b] += w * (h / gK)
        if i != j:
            Nf[b, a] += w * (n / gK); Hf[b, a] += w * (h / gK)
    s = 1.0 / np.sqrt(np.diag(Nf))
    Nf = Nf * s[:, None] * s[None, :]; Hf = Hf * s[:, None] * s[None, :]
    w, U = np.linalg.eigh(Nf)
    good = w > 1e-10 * w.max()
    X = U[:, good] / np.sqrt(w[good])
    ev, Y = np.linalg.eigh(X.T @ Hf @ X)
    y = (X @ Y[:, 0]) * s
    y = y / np.abs(y).max()
    x = [Fraction(int(round(float(v) * 2 ** 50)), 2 ** 50) for v in y]      # exact rational coefficients
    # exact Rayleigh quotient of Psi = sum_c wc |c>,  wc = coef_c * x_owner(c)
    wc = [coef[i] * x[owner[i]] for i in range(nc)]
    # Symmetry of Psi, checked on the exact weights.  (i) Every configuration has as many 'p' as 'm'
    # rings, so Psi has total S^z = 0.  (ii) The global spin flip F fixes psi0, maps z -> -z and
    # exchanges p <-> m; the weight of the flipped configuration equals (-1)^(number of z) times
    # the weight, so F Psi = Psi.  Together: <Psi|S_i|Psi> = 0 for every site i.
    weight = {c: wc[i] for i, c in enumerate(cfgs)}
    flip = {'z': 'z', 'p': 'm', 'm': 'p'}
    for c, wgt in weight.items():
        kinds = [l[0] for _, l in c]
        assert kinds.count('p') == kinds.count('m')
        fc = tuple((r, (flip[l[0]],) + l[1:]) for r, l in c)
        assert weight[fc] == (-1) ** kinds.count('z') * wgt
    den = 1
    for v in wc:
        if v.denominator > den:
            den = v.denominator
    W = []
    for v in wc:
        assert den % v.denominator == 0                      # all denominators are powers of two
        W.append(v.numerator * (den // v.denominator))
    num_h = 0; num_n = 0
    for (i, j, n, h) in ent:
        m = W[i] * W[j] * (1 if i == j else 2)
        num_n += m * n; num_h += m * h
    assert num_n > 0
    return Fraction(num_h, num_n), x, float(ev[0])

def dyadic(q, bits=30):
    return Fraction(int(round(float(q) * 2 ** bits)), 2 ** bits)

def trial_energy(R, links, alg, keep=None):
    """Exact Rayleigh quotient per site of the best state found in the trial space spanned by
       B_0 (all rings in psi0),  the link functions,  and the products X_l X_l' B_0 over pairs of
       links l, l' that share no ring, where X_l is the best single-link dressing."""
    element, gK = make_element(R, links, alg, 9)
    lf = link_functions(links)
    f1 = [[(Fraction(1), ())]] + [f for fl in lf for f in fl]
    rq1, x1, guess1 = solve_trial(R, alg, f1, element, gK)
    log("links only: trial dimension %d, exact energy per site %.10f" % (len(f1), float(rq1) / (4 * NS * R)))
    # dressing operator of each link, with coefficients taken from the first step (any rational
    # coefficients would give a valid trial function)
    assert x1[0] != 0
    X = []
    pos = 1
    for fl in lf:
        packet = []
        for f in fl:
            a = dyadic(x1[pos] / x1[0]); pos += 1
            packet += [(a * co, c) for co, c in f]
        X.append(packet)
    f2 = list(f1)
    for l1 in range(len(links)):
        for l2 in range(l1 + 1, len(links)):
            if {links[l1][0], links[l1][2]} & {links[l2][0], links[l2][2]}:
                continue
            prod = {}
            for c1, k1 in X[l1]:
                for c2, k2 in X[l2]:
                    c = tuple(sorted(k1 + k2))
                    prod[c] = prod.get(c, 0) + c1 * c2
            f2.append([(co, c) for c, co in prod.items() if co != 0])
    rq2, x2, guess2 = solve_trial(R, alg, f2, element, gK)
    log("links and pairs of disjoint links: trial dimension %d, exact energy per site %.10f"
        % (len(f2), float(rq2) / (4 * NS * R)))
    if keep is not None:
        keep.append((f2, x2))
    return min(rq1, rq2) / (4 * NS * R)

def ring_setup(REFB, ends, keep=None):
    popc = np.zeros(1 << NS, dtype=np.int8)
    for i in range(NS):
        popc += ((np.arange(1 << NS, dtype=np.int32) >> i) & 1).astype(np.int8)
    S0 = Sector(NS // 2, popc, REFB)
    S1 = Sector(NS // 2 + 1, popc, REFB)
    del popc
    log("sectors built: dim(Sz=0) = %d, dim(Sz=1) = %d" % (S0.dim, S1.dim))
    S0.build()
    v, theta = lanczos_ground(S0)
    S0.free()
    psi0 = to_int(v, BITS)
    del v
    assert np.array_equal(psi0, psi0[::-1])
    alg = local_algebra(S0, S1, psi0, ends, keep)
    if keep is not None:
        keep.append((S0, S1))
    return alg

def main(RINGS, LAT, keep=None):
    R = len(RINGS)
    check_tiling(RINGS, LAT)
    REFB, links = find_bonds(RINGS)
    ends = sorted(set([l[1] for l in links] + [l[3] for l in links]))
    log("geometry verified: %d rings, %d sites, %d inter-ring links, %d distinct link ends"
        % (R, NS * R, len(links), len(ends)))
    alg = ring_setup(REFB, ends, keep)
    G, H4 = alg[1], alg[2]
    log("bare ring product state: energy per site = %.10f" % float(Fraction(H4[0][0], G[0][0]) / (4 * NS)))
    e_up = trial_energy(R, links, alg, keep)
    return e_up


if __name__ == "__main__":
    e_up = main(RINGS, LAT)                                  # exact Fraction, e0 <= e_up
    k = -((-e_up * 10 ** 9) // 1)                            # ceil(e_up * 10^9), an integer
    assert Fraction(k, 10 ** 9) >= e_up and -10 ** 9 < k < 0
    print(json.dumps({"interval": ["-3/4", "-0." + str(-k).zfill(9)]}))
