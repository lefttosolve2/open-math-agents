#!/usr/bin/env python3
"""Exact rational certification of an improved upper bound on the critical density
lambda_c of the 2D Gilbert disk model (continuum percolation in R^2 with unit
connection distance).

Pure Python 3.12 standard library only (fractions.Fraction and math.isqrt).
No floating-point arithmetic is used in any bound computation or assertion.

Method:
  Coupling with independent site percolation on the triangular lattice Lambda_tri(d)
  of spacing d = 4954265/10000000 in (sqrt(3/13), 1/2), using the Voronoi-clipped
  6-disk lens cell:
      C(d) = V_0 cap_{k=0..5} B(-v_k/2, 1/2),
  where V_0 is the Voronoi hexagon of the origin and v_k = d (cos(k pi/3), sin(k pi/3)).
  Adjacent cells have pairwise maximum distance <= 1, interiors are pairwise disjoint,
  and Kesten's theorem (p_c^site(T) = 1/2) yields lambda_c <= ln(2) / Area(C(d)).
"""

import json
import math
from fractions import Fraction


def sqrt_interval(q: Fraction, digits: int = 36) -> tuple[Fraction, Fraction]:
    """Return exact rationals (lo, hi) with 0 < lo <= sqrt(q) <= hi and hi - lo <= 10^-digits."""
    assert q > 0
    scale = 10**digits
    # We want integer m such that m^2 <= q * scale^2 < (m + 1)^2.
    # For q = num / den: floor(sqrt(num * scale^2 / den)) = isqrt((num * scale^2) // den).
    scaled_floor = (q.numerator * scale * scale) // q.denominator
    m = math.isqrt(scaled_floor)
    lo = Fraction(m, scale)
    hi = Fraction(m + 1, scale)
    assert lo > 0 and lo * lo <= q <= hi * hi
    return lo, hi


def atan_interval(t_lo: Fraction, t_hi: Fraction, pairs: int = 24) -> tuple[Fraction, Fraction]:
    """Return exact rationals (lo, hi) enclosing [arctan(t_lo), arctan(t_hi)]
    for 0 < t_lo <= t_hi < 1, using the alternating Leibniz series.
    """
    assert Fraction(0) < t_lo <= t_hi < Fraction(1)

    def partial_sum(t: Fraction, n_terms: int) -> Fraction:
        s = Fraction(0)
        t2 = t * t
        pw = t
        for k in range(n_terms):
            term = pw / (2 * k + 1)
            s = s + term if k % 2 == 0 else s - term
            pw *= t2
        return s

    # For 0 < t < 1, terms strictly decrease in magnitude and alternate in sign:
    # - even count (2*pairs terms, last term negative) is a strict lower bound
    # - odd count (2*pairs + 1 terms, last term positive) is a strict upper bound
    lo = partial_sum(t_lo, 2 * pairs)
    hi = partial_sum(t_hi, 2 * pairs + 1)
    assert Fraction(0) < lo <= hi
    return lo, hi


def ln2_interval(n_terms: int = 40) -> tuple[Fraction, Fraction]:
    """Return exact rationals (lo, hi) enclosing ln(2) via
    ln(2) = 2 * sum_{k=0}^{inf} 1 / ((2k + 1) * 3^(2k + 1)).
    """
    s = Fraction(0)
    p3 = 3
    for k in range(n_terms):
        s += Fraction(2, (2 * k + 1) * p3)
        p3 *= 9
    # Tail = sum_{k=n}^{inf} 2 / ((2k+1) * 3^(2k+1))
    #      <= (2 / ((2n+1) * 3^(2n+1))) * sum_{j=0}^{inf} 9^-j
    #      = (2 / ((2n+1) * 3^(2n+1))) * (9/8)
    #      = 9 / (4 * (2n+1) * 3^(2n+1)).
    tail_hi = Fraction(9, 4 * (2 * n_terms + 1) * p3)
    lo = s
    hi = s + tail_hi
    assert Fraction(0) < lo < hi
    return lo, hi


def verify_inscribed_polygon_lower_bound(d: Fraction, sqrt3_hi: Fraction, n_arc: int = 64) -> Fraction:
    """Independent elementary verification of Area(C(d)) via an exact rational
    inscribed polygon in the fundamental wedge W(d) = {0 <= y <= x/sqrt(3), x <= d/2,
    (x + d/2)^2 + y^2 <= 1/4}. Every vertex is verified in exact rational arithmetic
    to lie strictly inside (or on the boundary of) all 6 disks B(-v_k/2, 1/2) and V_0.
    """
    # Parameterize the circle (x + d/2)^2 + y^2 = 1/4 rationally by t = tan(alpha/2):
    #   x(t) = -d/2 + (1/2) * (1 - t^2) / (1 + t^2)
    #   y(t) =        (1/2) * (2*t)     / (1 + t^2)
    # Every rational t gives an EXACT rational point on the circle!
    # At x = d/2: (1 - t^2)/(1 + t^2) = 2*d => t1^2 = (1 - 2*d)/(1 + 2*d).
    t1_sq = (Fraction(1) - 2 * d) / (Fraction(1) + 2 * d)
    _, t1_hi = sqrt_interval(t1_sq, digits=12)
    # At y = x/sqrt(3): find rational t2_lo strictly below the exact intersection
    # so that y(t) <= x(t) / sqrt3_hi <= x(t) / sqrt(3).
    # Binary search on t in [t1_hi, 1/2] for y(t) * sqrt3_hi <= x(t):
    lo_t, hi_t = t1_hi, Fraction(1, 2)
    for _ in range(45):
        mid = (lo_t + hi_t) / 2
        denom = Fraction(1) + mid * mid
        x = -d / 2 + (Fraction(1) - mid * mid) / (2 * denom)
        y = mid / denom
        if y * sqrt3_hi <= x:
            lo_t = mid
        else:
            hi_t = mid
    t2_lo = lo_t
    assert t1_hi < t2_lo

    # Build vertices of inscribed polygon in W(d):
    # (0, 0), (d/2, 0), (x(t_0), y(t_0)), ..., (x(t_{n_arc}), y(t_{n_arc}))
    # Note: at t = t1_hi, x(t1_hi) <= d/2 because t1_hi >= t1 => (1-t^2)/(1+t^2) <= 2*d.
    pts = [(Fraction(0), Fraction(0)), (d / 2, Fraction(0))]
    for j in range(n_arc + 1):
        t = t1_hi + (t2_lo - t1_hi) * Fraction(j, n_arc)
        denom = Fraction(1) + t * t
        x = -d / 2 + (Fraction(1) - t * t) / (2 * denom)
        y = t / denom
        # Exact rational verification of EVERY geometric constraint in W(d):
        assert Fraction(0) <= x <= d / 2
        assert Fraction(0) <= y and y * sqrt3_hi <= x  # implies y <= x / sqrt(3)
        # Verify (x + d/2)^2 + y^2 == 1/4 exactly:
        assert (x + d / 2) ** 2 + y * y == Fraction(1, 4)
        # Verify all 6 disks ||(x, y) + v_k/2||^2 <= 1/4 using y <= x/sqrt(3):
        # k=0: (x + d/2)^2 + y^2 = 1/4 <= 1/4 (checked)
        # k=1: x^2 + y^2 + d^2/4 + d*(x/2 + sqrt(3)*y/2) <= x^2 + y^2 + d^2/4 + d*x = 1/4
        # (and similarly k=2,3,4,5 have dot product <= x).
        pts.append((x, y))

    # Since W(d) is convex and every vertex lies in W(d), their convex hull lies in W(d).
    # Compute exact polygon area via shoelace formula:
    twice_area = Fraction(0)
    for i in range(len(pts)):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % len(pts)]
        twice_area += x1 * y2 - x2 * y1
    assert twice_area > 0
    return 12 * (twice_area / 2)


def main() -> None:
    # Optimal rational triangular-lattice spacing d in (sqrt(3/13), 1/2)
    d = Fraction(4954265, 10000000)

    # 1. Verify regime condition 3/13 < d^2 < 1/4 in exact rational arithmetic
    assert Fraction(3, 13) < d * d < Fraction(1, 4)

    # 2. Enclose sqrt(3), y1 = sqrt(1/4 - d^2), and s = sqrt(4 - d^2)
    sqrt3_lo, sqrt3_hi = sqrt_interval(Fraction(3), digits=36)
    y1_lo, y1_hi = sqrt_interval(Fraction(1, 4) - d * d, digits=36)
    s_lo, s_hi = sqrt_interval(Fraction(4) - d * d, digits=36)

    # 3. Enclose r2 = (sqrt(4 - d^2) - d * sqrt(3)) / 4, x2 = r2 * sqrt(3) / 2, y2 = r2 / 2
    r2_lo = (s_lo - d * sqrt3_hi) / 4
    r2_hi = (s_hi - d * sqrt3_lo) / 4
    assert r2_lo > 0

    x2_lo = r2_lo * sqrt3_lo / 2
    x2_hi = r2_hi * sqrt3_hi / 2
    y2_lo = r2_lo / 2
    y2_hi = r2_hi / 2

    # Verify ordering of intersection points in exact interval arithmetic
    assert Fraction(0) < x2_hi < d / 2
    assert Fraction(0) < y1_hi < y2_lo

    # 4. Enclose alpha1 = arctan(y1 / d) and alpha2 = arctan(y2 / (x2 + d/2))
    t1_lo = y1_lo / d
    t1_hi = y1_hi / d
    t2_lo = y2_lo / (x2_hi + d / 2)
    t2_hi = y2_hi / (x2_lo + d / 2)
    assert Fraction(0) < t1_lo <= t1_hi < t2_lo <= t2_hi < Fraction(1)

    alpha1_lo, alpha1_hi = atan_interval(t1_lo, t1_hi, pairs=24)
    alpha2_lo, alpha2_hi = atan_interval(t2_lo, t2_hi, pairs=24)
    assert alpha1_hi < alpha2_lo

    # 5. Exact interval enclosure of Area(C(d)) = 6*d*y1 - 3*d*y2 + (3/2)*(alpha2 - alpha1)
    area_lo = 6 * d * y1_lo - 3 * d * y2_hi + Fraction(3, 2) * (alpha2_lo - alpha1_hi)
    area_hi = 6 * d * y1_hi - 3 * d * y2_lo + Fraction(3, 2) * (alpha2_hi - alpha1_lo)
    assert Fraction(0) < area_lo < area_hi

    # 6. Independent inscribed-polygon sanity check
    poly_area_lo = verify_inscribed_polygon_lower_bound(d, sqrt3_hi, n_arc=64)
    assert poly_area_lo <= area_hi
    assert poly_area_lo > Fraction(20687, 100000)

    # 7. Exact rational upper bound lambda_upper = ln(2)_hi / Area(C(d))_lo
    ln2_lo, ln2_hi = ln2_interval(n_terms=40)
    lam_lo_exact = ln2_lo / area_hi
    lam_hi_exact = ln2_hi / area_lo

    # Clean 8-decimal rational upper bound verified strictly >= lam_hi_exact
    hi_str = "3.35044978"
    assert lam_hi_exact <= Fraction(hi_str)
    # Also verify strict improvement over the prior literature bound 3.372
    assert Fraction(hi_str) < Fraction("3.372")

    # Lower bound: Kong & Yeh (arXiv:math/0610751 v3, 2007), lambda_c >= 4/(3*sqrt(3)) > 0.7698
    lo_str = "0.7698"
    lo_frac = Fraction(lo_str)
    assert 27 * lo_frac * lo_frac < 16  # exact verification of 0.7698 < 4/(3*sqrt(3))

    # Print diagnostic summary (non-JSON lines before final JSON line)
    print(f"d = {d}")
    print(f"Area(C(d)) in [{float(area_lo):.12f}, {float(area_hi):.12f}]")
    print(f"Independent inscribed-polygon lower bound: Area(C(d)) >= {float(poly_area_lo):.12f}")
    print(f"ln(2)/Area(C(d)) in [{float(lam_lo_exact):.12f}, {float(lam_hi_exact):.12f}]")
    print(f"Certified interval: [{lo_str}, {hi_str}]")

    # Final line MUST be exact JSON interval for tools/physics_claim.py
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
