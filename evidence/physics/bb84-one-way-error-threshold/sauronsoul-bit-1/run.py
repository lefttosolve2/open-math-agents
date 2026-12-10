"""Certified enclosure for bb84-one-way-error-threshold.
Proves r(p) = inf_{q(y)} sup_{V,U} r(q(y); V, U) > 0 at p = 1308/10000 (> 0.13011)
using noisy-preprocessing repetition codes (B, eps) adapted to q(y) in mpmath.iv
interval arithmetic (80 decimal digits), and verifies the symmetric-extension
upper bound (2 - sqrt(2))/4 < 293/2000."""
import json
from fractions import Fraction
import mpmath as mp
from mpmath import iv

iv.dps = 80
LN2_IV = iv.log(2)

def clamp01(x):
    lo = max(mp.mpf(0), x.a)
    hi = min(mp.mpf(1), x.b)
    if lo > hi:
        lo = hi
    return iv.mpf([lo, hi])

def iv_h2_scalar(t):
    if t.b <= 0 or t.a >= 1:
        return iv.mpf(0)
    u = 1 - t
    return -t * (iv.log(t) / LN2_IV) - u * (iv.log(u) / LN2_IV)

def iv_h2(x):
    a = max(mp.mpf(0), x.a)
    b = min(mp.mpf(1), x.b)
    if b <= 0 or a >= 1:
        return iv.mpf(0)
    pts = [iv.mpf([a, a]), iv.mpf([b, b])]
    half = mp.mpf("0.5")
    if a < half < b:
        pts.append(iv.mpf([half, half]))
    vals = [iv_h2_scalar(t) for t in pts]
    return iv.mpf([min(v.a for v in vals), max(v.b for v in vals)])

def build_protocol_cache(p, B, eps_rat, tail_cutoff):
    eps = iv.mpf(eps_rat.numerator) / eps_rat.denominator
    q = 1 - p
    pt = p * (1 - eps) + q * eps
    qt = 1 - pt

    comb = [1] * (B + 1)
    for k in range(1, B + 1):
        comb[k] = comb[k - 1] * (B - k + 1) // k

    h_vy = iv.mpf(0)
    ratio = qt / pt
    for w in range(B + 1):
        bw = comb[w] * (pt ** w) * (qt ** (B - w))
        if bw.b < tail_cutoff:
            h_vy += iv.mpf([0, bw.b])
            continue
        prob0 = 1 / (1 + (ratio ** (B - 2 * w)))
        h_vy += bw * iv_h2(prob0)

    bk_list = []
    for k in range(B + 1):
        bk = comb[k] * (p ** k) * (q ** (B - k))
        if bk.b >= tail_cutoff:
            bk_list.append((k, bk))

    return (B, eps, h_vy, bk_list)

def eval_subinterval_rate(p, y_sub, proto):
    B, eps, h_vy, bk_list = proto
    s = 1 - 2 * eps
    c0 = (1 - 3 * p + 2 * y_sub) / (1 - p)
    c1 = (p - 2 * y_sub) / p
    f0_sq = clamp01(1 - (s ** 2) * (1 - clamp01(c0 ** 2)))
    f1_sq = clamp01(1 - (s ** 2) * (1 - clamp01(c1 ** 2)))

    h_ve = iv.mpf(0)
    for k, bk in bk_list:
        ftot2 = clamp01((f0_sq ** (B - k)) * (f1_sq ** k))
        rad = clamp01(1 - ftot2)
        lam_minus = ftot2 / (2 * (1 + iv.sqrt(rad)))
        h_ve += bk * iv_h2(lam_minus)

    return ((h_ve - h_vy) / B).a

def verify_lower_bound(p_rat, n_sub=32):
    p = iv.mpf(p_rat.numerator) / p_rat.denominator
    tail_cutoff = mp.mpf("1e-70")

    candidates = [
        (1, Fraction(160, 1000)),
        (12, Fraction(220, 1000)),
        (80, Fraction(300, 1000)),
        (400, Fraction(380, 1000)),
        (2200, Fraction(456, 1000)),
    ]
    protos = [build_protocol_cache(p, B, eps_rat, tail_cutoff) for B, eps_rat in candidates]

    min_rate = mp.inf
    for i in range(n_sub):
        y_lo = (p * i / n_sub).a
        y_hi = (p * (i + 1) / n_sub).b
        y_sub = iv.mpf([y_lo, y_hi])

        best_sub = -mp.inf
        for proto in protos:
            r_lo = eval_subinterval_rate(p, y_sub, proto)
            if r_lo > best_sub:
                best_sub = r_lo
            if best_sub > 0:
                break
        assert best_sub > 0, f"Failed on subinterval {i}: best_sub={best_sub}"
        if best_sub < min_rate:
            min_rate = best_sub

    assert min_rate > 0, f"Lower bound certification failed: min_rate={min_rate}"
    return p_rat

def verify_upper_bound(u_rat):
    mcl_bound = (2 - iv.sqrt(2)) / 4
    u_iv = iv.mpf(u_rat.numerator) / u_rat.denominator
    assert u_iv.a > mcl_bound.b, f"Upper bound certification failed: {u_iv.a} <= {mcl_bound.b}"
    return u_rat

def enclosure():
    lo = verify_lower_bound(Fraction(1308, 10000), n_sub=32)
    hi = verify_upper_bound(Fraction(293, 2000))
    return lo, hi

if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(lo), str(hi)]}))
