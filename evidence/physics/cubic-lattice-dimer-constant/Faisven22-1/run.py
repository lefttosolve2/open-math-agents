"""Certified enclosure for cubic-lattice-dimer-constant (https://lefttosolve.com/physics/p/cubic-lattice-dimer-constant).
Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints ("p/q" or decimal strings).
Uses 100% exact integer and rational interval arithmetic (zero floating-point operations in the proof).
Python 3.12 standard library only; no network; single core, low memory."""
import json
import math
import sys
from fractions import Fraction


# --- Exact rational interval arithmetic ---

class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = Fraction(lo)
        hi = lo if hi is None else Fraction(hi)
        assert lo <= hi, f"invalid interval [{lo}, {hi}]"
        self.lo = lo
        self.hi = hi

    def __add__(self, other):
        if not isinstance(other, IV):
            other = IV(other)
        return IV(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        if not isinstance(other, IV):
            other = IV(other)
        return IV(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        if not isinstance(other, IV):
            other = IV(other)
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return IV(min(prods), max(prods))

    def __truediv__(self, other):
        if not isinstance(other, IV):
            other = IV(other)
        assert other.lo > 0 or other.hi < 0, "division by interval containing zero"
        return self * IV(Fraction(1, 1) / other.hi, Fraction(1, 1) / other.lo)

    def sq(self):
        if self.lo >= 0:
            return IV(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return IV(self.hi * self.hi, self.lo * self.lo)
        return IV(Fraction(0), max(self.lo * self.lo, self.hi * self.hi))


def iv_sqrt_rat(x, prec_digits=30):
    """Exact rational enclosure of sqrt(x) for rational x > 0."""
    x = Fraction(x)
    assert x > 0
    scale = 10 ** prec_digits
    # sqrt(p/q) = sqrt(p*q*scale^2) / (q*scale)
    rad = x.numerator * x.denominator * scale * scale
    s = math.isqrt(rad)
    den = x.denominator * scale
    lo = Fraction(s, den)
    hi = Fraction(s + 1, den)
    assert lo * lo <= x <= hi * hi
    return IV(lo, hi)


def iv_ln_rat_unit(r, terms=28):
    """Exact rational enclosure of ln(r) for rational r in [1/2, 2]."""
    r = Fraction(r)
    assert Fraction(1, 2) <= r <= Fraction(2, 1)
    y = (r - 1) / (r + 1)
    y2 = y * y
    # ln(r) = 2 * sum_{j=0}^{terms-1} y^{2j+1}/(2j+1) + R
    # |R| <= 2 * |y|^{2*terms+1} / ((2*terms+1) * (1 - y^2))
    s = Fraction(0)
    yp = y
    for j in range(terms):
        s += yp / (2 * j + 1)
        yp *= y2
    s *= 2
    rem = 2 * abs(yp) / ((2 * terms + 1) * (1 - y2))
    return IV(s - rem, s + rem)


LN2_IV = iv_ln_rat_unit(Fraction(2, 1), terms=36)


def iv_ln_rat(x):
    """Exact rational enclosure of ln(x) for any rational x > 0."""
    x = Fraction(x)
    assert x > 0
    k = 0
    r = x
    while r > Fraction(3, 2):
        r /= 2
        k += 1
    while r < Fraction(3, 4):
        r *= 2
        k -= 1
    return iv_ln_rat_unit(r) + IV(k) * LN2_IV


# --- Exact path-tree moments of the matching measure of Z^3 ---

OFFSETS = (1024, -1024, 32, -32, 1, -1)


def pack(x, y, z):
    return ((x + 16) << 10) | ((y + 16) << 5) | (z + 16)


def inv_series_sum(S, length):
    """Compute G(z) = 1 / (1 - z * S(z)) mod z^length with exact integers."""
    G = [0] * length
    G[0] = 1
    for n in range(1, length):
        acc = 0
        for j in range(n):
            acc += S[j] * G[n - 1 - j]
        G[n] = acc
    return G


def compute_moments_naive(K):
    """Zero-symmetry reference DFS on the path-tree T(Z^3, o) for self-check."""
    vis = bytearray(32768)
    vis[pack(0, 0, 0)] = 1

    def dfs(p, L):
        if L == 1:
            return [1]
        Lm1 = L - 1
        S = [0] * Lm1
        for off in OFFSETS:
            np = p + off
            if not vis[np]:
                vis[np] = 1
                g = dfs(np, Lm1)
                vis[np] = 0
                for i in range(Lm1):
                    S[i] += g[i]
        return inv_series_sum(S, L)

    return dfs(pack(0, 0, 0), K + 1)


def compute_moments_fast(K):
    """Exact moments c_0, ..., c_K of the matching measure of Z^3 (K >= 6).

    By Godsil's path-tree theorem, c_k = W_{2k}(T(Z^3, o)) is the number of closed
    walks of length 2k at the root o of the path-tree T(Z^3, o). Uses exact O_h
    symmetry of Z^3 up to depth 4 and unrolled leaves at L=3,4.
    """
    assert K >= 6
    vis = bytearray(32768)

    def dfs(p, L):
        if L == 4:
            s0 = 0
            s1 = 0
            s2 = 0
            for off1 in OFFSETS:
                q = p + off1
                if not vis[q]:
                    vis[q] = 1
                    d1 = 0
                    d2 = 0
                    for off2 in OFFSETS:
                        r = q + off2
                        if not vis[r]:
                            d1 += 1
                            c = 0
                            if not vis[r + 1024]:
                                c += 1
                            if not vis[r - 1024]:
                                c += 1
                            if not vis[r + 32]:
                                c += 1
                            if not vis[r - 32]:
                                c += 1
                            if not vis[r + 1]:
                                c += 1
                            if not vis[r - 1]:
                                c += 1
                            d2 += c
                    vis[q] = 0
                    s0 += 1
                    s1 += d1
                    s2 += d1 * d1 + d2
            g2 = s0 * s0 + s1
            return [1, s0, g2, s0 * (g2 + s1) + s2]
        if L == 3:
            d1 = 0
            d2 = 0
            for off in OFFSETS:
                np = p + off
                if not vis[np]:
                    d1 += 1
                    c = 0
                    if not vis[np + 1024]:
                        c += 1
                    if not vis[np - 1024]:
                        c += 1
                    if not vis[np + 32]:
                        c += 1
                    if not vis[np - 32]:
                        c += 1
                    if not vis[np + 1]:
                        c += 1
                    if not vis[np - 1]:
                        c += 1
                    d2 += c
            return [1, d1, d1 * d1 + d2]
        Lm1 = L - 1
        S = [0] * Lm1
        for off in OFFSETS:
            np = p + off
            if not vis[np]:
                vis[np] = 1
                g = dfs(np, Lm1)
                vis[np] = 0
                for i in range(Lm1):
                    S[i] += g[i]
        return inv_series_sum(S, L)

    vis[pack(0, 0, 0)] = 1
    vis[pack(1, 0, 0)] = 1

    # Depth 2 child A: (2,0,0), multiplicity 1 (stabilizer: D_4 around x-axis)
    vis[pack(2, 0, 0)] = 1
    S_A = [0] * (K - 2)

    vis[pack(3, 0, 0)] = 1
    S_300 = [0] * (K - 3)
    for (nx, ny, nz), m in [((4, 0, 0), 1), ((3, 1, 0), 4)]:
        np = pack(nx, ny, nz)
        vis[np] = 1
        g = dfs(np, K - 3)
        vis[np] = 0
        for i in range(K - 3):
            S_300[i] += m * g[i]
    g_300 = inv_series_sum(S_300, K - 2)
    vis[pack(3, 0, 0)] = 0
    for i in range(K - 2):
        S_A[i] += g_300[i]

    vis[pack(2, 1, 0)] = 1
    S_210 = [0] * (K - 3)
    for (nx, ny, nz), m in [((3, 1, 0), 1), ((2, 2, 0), 1), ((1, 1, 0), 1), ((2, 1, 1), 2)]:
        np = pack(nx, ny, nz)
        vis[np] = 1
        g = dfs(np, K - 3)
        vis[np] = 0
        for i in range(K - 3):
            S_210[i] += m * g[i]
    g_210 = inv_series_sum(S_210, K - 2)
    vis[pack(2, 1, 0)] = 0
    for i in range(K - 2):
        S_A[i] += 4 * g_210[i]

    gA = inv_series_sum(S_A, K - 1)
    vis[pack(2, 0, 0)] = 0

    # Depth 2 child B: (1,1,0), multiplicity 4 (stabilizer: z -> -z reflection)
    vis[pack(1, 1, 0)] = 1
    S_B = [0] * (K - 2)
    for (cx, cy, cz), cmult in [((2, 1, 0), 1), ((1, 2, 0), 1), ((0, 1, 0), 1)]:
        cp = pack(cx, cy, cz)
        vis[cp] = 1
        S_c = [0] * (K - 3)
        for (dx, dy, dz), mm in [
            ((1, 0, 0), 1),
            ((-1, 0, 0), 1),
            ((0, 1, 0), 1),
            ((0, -1, 0), 1),
            ((0, 0, 1), 2),
        ]:
            np = pack(cx + dx, cy + dy, cz + dz)
            if not vis[np]:
                vis[np] = 1
                g = dfs(np, K - 3)
                vis[np] = 0
                for i in range(K - 3):
                    S_c[i] += mm * g[i]
        gc = inv_series_sum(S_c, K - 2)
        vis[cp] = 0
        for i in range(K - 2):
            S_B[i] += cmult * gc[i]

    cp = pack(1, 1, 1)
    vis[cp] = 1
    gc = dfs(cp, K - 2)
    vis[cp] = 0
    for i in range(K - 2):
        S_B[i] += 2 * gc[i]

    gB = inv_series_sum(S_B, K - 1)
    vis[pack(1, 1, 0)] = 0

    S1 = [gA[i] + 4 * gB[i] for i in range(K - 1)]
    g1 = inv_series_sum(S1, K)
    S0 = [6 * g1[i] for i in range(K)]
    return inv_series_sum(S0, K + 1)


# --- Exact Gauss-Lobatto quadrature certification ---

def certified_gauss_lobatto_lower(c, t, bisection_steps=64):
    """Given exact integer moments c[0..2m-1] of a probability measure nu on [0, 20],
    certify a rigorous rational lower bound on (1/2) * int_0^20 ln(1 + u*t) dnu(u)
    via m-node Gauss-Lobatto quadrature (fixed nodes 0 and 20, m-2 interior nodes).
    """
    assert len(c) % 2 == 0 and len(c) >= 4
    m = len(c) // 2
    n_int = m - 1  # number of interior nodes
    # Shifted measure dmu(u) = u*(20 - u)*dnu(u) has moments d[j] = 20*c[j+1] - c[j+2]
    d = [Fraction(20 * c[j + 1] - c[j + 2]) for j in range(2 * n_int)]

    # Exact Chebyshev algorithm for monic orthogonal polynomials of dmu:
    # p_{k+1}(u) = (u - a_k) p_k(u) - b_k p_{k-1}(u)
    sigma = [[Fraction(0)] * (2 * n_int) for _ in range(n_int + 1)]
    for l in range(2 * n_int):
        sigma[0][l] = d[l]
    a = [Fraction(0)] * n_int
    b = [Fraction(0)] * n_int
    assert sigma[0][0] > 0
    a[0] = sigma[0][1] / sigma[0][0]
    for k in range(1, n_int):
        for l in range(k, 2 * n_int - k):
            val = sigma[k - 1][l + 1] - a[k - 1] * sigma[k - 1][l]
            if k >= 2:
                val -= b[k - 1] * sigma[k - 2][l]
            sigma[k][l] = val
        assert sigma[k][k] > 0, f"non-positive Hankel norm at k={k}"
        a[k] = sigma[k][k + 1] / sigma[k][k] - sigma[k - 1][k] / sigma[k - 1][k - 1]
        b[k] = sigma[k][k] / sigma[k - 1][k - 1]
        assert b[k] > 0

    norms = [sigma[k][k] for k in range(n_int)]

    def eval_polys_exact(u):
        p_prev = Fraction(0)
        p_curr = Fraction(1)
        vals = [p_curr]
        for k in range(n_int):
            p_next = (u - a[k]) * p_curr - b[k] * p_prev
            p_prev, p_curr = p_curr, p_next
            vals.append(p_curr)
        return vals

    def roots_below_exact(u):
        vals = eval_polys_exact(u)
        changes = 0
        prev = vals[0]
        for v in vals[1:]:
            if v == 0:
                continue
            if (prev > 0) != (v > 0):
                changes += 1
            prev = v
        return n_int - changes

    # Verify all n_int roots lie strictly inside (0, 20)
    assert roots_below_exact(Fraction(0)) == 0
    assert roots_below_exact(Fraction(20)) == n_int

    # Isolate each root u_r in exact rational interval [lo, hi] via Sturm bisection
    node_ivs = []
    for r in range(1, n_int + 1):
        lo = Fraction(0)
        hi = Fraction(20)
        for _ in range(bisection_steps):
            mid = (lo + hi) / 2
            if roots_below_exact(mid) < r:
                lo = mid
            else:
                hi = mid
        # Certify unique root in (lo, hi)
        assert roots_below_exact(lo) == r - 1
        assert roots_below_exact(hi) == r
        assert eval_polys_exact(lo)[-1] * eval_polys_exact(hi)[-1] < 0
        node_ivs.append(IV(lo, hi))

    # Certify weights W_i = 1 / sum_{k=0}^{n_int-1} p_k(u_i)^2 / norms[k]
    # and w_i = W_i / (u_i * (20 - u_i)) in exact rational interval arithmetic
    def eval_polys_iv(u_iv):
        p_prev = IV(0)
        p_curr = IV(1)
        vals = [p_curr]
        for k in range(n_int - 1):
            p_next = (u_iv - a[k]) * p_curr - IV(b[k]) * p_prev
            p_prev, p_curr = p_curr, p_next
            vals.append(p_curr)
        return vals

    w_ivs = []
    for u_iv in node_ivs:
        vals = eval_polys_iv(u_iv)
        denom = IV(0)
        for k in range(n_int):
            denom = denom + vals[k].sq() / IV(norms[k])
        W_iv = IV(1) / denom
        w_iv = W_iv / (u_iv * (IV(20) - u_iv))
        assert w_iv.lo > 0
        w_ivs.append(w_iv)

    # Endpoint weight at u = 20: w_20 = (c_1 - sum_{i=1}^{n_int} w_i * u_i) / 20
    sum_wu = IV(0)
    for w_iv, u_iv in zip(w_ivs, node_ivs):
        sum_wu = sum_wu + w_iv * u_iv
    w_20_iv = (IV(c[1]) - sum_wu) / IV(20)
    assert w_20_iv.lo > 0

    # Sanity check: w_0 = c_0 - w_20 - sum w_i >= 0
    sum_w = w_20_iv
    for w_iv in w_ivs:
        sum_w = sum_w + w_iv
    w_0_iv = IV(c[0]) - sum_w
    assert w_0_iv.lo >= 0

    # Certified lower bound on (1/2) * int_0^20 ln(1 + u*t) dnu(u)
    t = Fraction(t)
    total_lo = Fraction(0)
    for w_iv, u_iv in zip(w_ivs, node_ivs):
        ln_lo = iv_ln_rat(Fraction(1) + u_iv.lo * t).lo
        total_lo += w_iv.lo * ln_lo
    total_lo += w_20_iv.lo * iv_ln_rat(Fraction(1) + Fraction(20) * t).lo
    return total_lo / 2


def certified_F_T6_upper(t):
    """Exact rational upper bound on the 6-regular tree free energy F_{T_6}(t)."""
    t = Fraction(t)
    d = Fraction(6)
    # p*(t) = (2*d^2*t + d - sqrt(d^2 + 4*d^2*(d-1)*t)) / (2*(d^2*t + 1))
    disc = d * d + 4 * d * d * (d - 1) * t
    s_iv = iv_sqrt_rat(disc, prec_digits=30)
    p_iv = (IV(2 * d * d * t + d) - s_iv) / IV(2 * (d * d * t + 1))
    assert Fraction(0) < p_iv.lo <= p_iv.hi < Fraction(1)
    # F_{T_d}(t) = (d/2)*ln(1 - p/d) - ln(1 - p) is strictly increasing in p on (0, 1)
    # because d/dp[(d/2)ln(1-p/d) - ln(1-p)] = 1/(1-p) - 1/(2(1-p/d)) > 0.
    p_hi = p_iv.hi
    return (d / 2) * iv_ln_rat(Fraction(1) - p_hi / d).hi - iv_ln_rat(Fraction(1) - p_hi).lo


def enclosure():
    """Return (lo, hi), exact rationals with lo <= l_3 <= hi."""
    # Self-check symmetry-reduced path-tree DFS against naive DFS at K=6
    assert compute_moments_fast(6) == compute_moments_naive(6)

    K = 15
    print(f"Computing exact path-tree moments c_0..c_{K} of Z^3...", file=sys.stderr, flush=True)
    c = compute_moments_fast(K)
    print(f"c_{K} = {c[K]}", file=sys.stderr, flush=True)

    # Certified lower bound at dimer activity t = 2:
    # By Csikvari (2016, Thm 1.4), l_3 >= G_6(1) + F_{Z^3}(t) - F_{T_6}(t) for all t > 0.
    t = Fraction(2)
    G6_1_lo = iv_ln_rat(Fraction(3125, 1296)).lo / 2
    FL_lo = certified_gauss_lobatto_lower(c, t, bisection_steps=64)
    FT6_hi = certified_F_T6_upper(t)

    l3_lo_exact = G6_1_lo + FL_lo - FT6_hi
    # Round downward to 12 decimal places for a clean exact rational string
    scale = 10 ** 12
    lo_scaled = (l3_lo_exact.numerator * scale) // l3_lo_exact.denominator
    lo = Fraction(lo_scaled, scale)
    assert lo <= l3_lo_exact

    # Upper bound: Lundow (2001) published bound l_3 <= 0.4576 (as permitted for one-sided claims)
    hi = Fraction(4576, 10000)
    print(f"Certified l_3 >= {float(lo):.12f} (exact {lo})", file=sys.stderr, flush=True)
    return lo, hi


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
