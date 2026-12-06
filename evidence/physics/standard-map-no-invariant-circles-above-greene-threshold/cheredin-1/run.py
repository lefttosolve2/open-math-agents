"""Interval converse-KAM certificate for the standard map."""
import json
import sys
import time
from fractions import Fraction
from math import factorial

# All arithmetic in the verifier is integer arithmetic. Fixed-point values
# carry an implicit factor 2**-80.
BITS = 80
S = 1 << BITS
S2 = S * S
PI = S * 314159265358979323846264338327950288419716939937510 // 10**50
UPPER = "63/64"
TOP = 63 * S // 64
PUBLISHED_LOWER = "0.9716"
CANDIDATE = "0.978"
TAU = 2 * PI
HALF_PI = PI // 2

SIN = tuple((-1)**i * S // factorial(2*i+1) for i in range(1, 11))
COS = tuple((-1)**i * S // factorial(2*i) for i in range(1, 12))
EPS = 64
GRID = S // 1024


def atan_bounds(denominator, terms):
    """Return rational bounds from two consecutive partial sums."""
    total = sum(
        Fraction((-1)**i, (2*i+1)*denominator**(2*i+1))
        for i in range(terms)
    )
    following = total + Fraction((-1)**terms, (2*terms+1)*denominator**(2*terms+1))
    return min(total, following), max(total, following)


def check_constants():
    # Machin's identity: pi = 16 atan(1/5) - 4 atan(1/239).
    a, b = atan_bounds(5, 24)
    c, d = atan_bounds(239, 8)
    if not Fraction(PI, S) < 16*a - 4*d < 16*b - 4*c < Fraction(PI+1, S):
        raise ArithmeticError("pi enclosure failed")
    for x, powers in ((Fraction(4, 5), (23, 24)), (Fraction(1, 2048), (7, 8))):
        for power in powers:
            if x**power * S >= factorial(power):
                raise ArithmeticError("Taylor remainder budget failed")


def taylor_at_grid(x):
    """Evaluate at a grid node with error below 32 fixed-point units."""
    quadrant = (x + HALF_PI // 2) // HALF_PI
    x -= quadrant * HALF_PI
    square = x*x // S
    sine = 0
    cosine = 0
    for coefficient in reversed(SIN):
        sine = coefficient + square*sine // S
    for coefficient in reversed(COS):
        cosine = coefficient + square*cosine // S
    sine = x + (x*square // S)*sine // S
    cosine = S + square*cosine // S
    return ((sine, cosine), (cosine, -sine), (-sine, -cosine), (-cosine, sine))[quadrant % 4]


TRIG = tuple(taylor_at_grid(i * GRID) for i in range(PI // GRID + 2))


def sincos(x):
    """Evaluate near a grid node with error below EPS fixed-point units."""
    sign = -1 if x < 0 else 1
    x = abs(x)
    node = (x + GRID // 2) // GRID
    t = x - node * GRID
    s0, c0 = TRIG[node]
    # Shifting right by BITS is division by S rounded toward minus infinity.
    t2 = (t*t) >> BITS
    sn = t + (((t*t2) >> BITS) * (SIN[0] + ((t2*SIN[1]) >> BITS)) >> BITS)
    cos_poly = COS[1] + ((t2*COS[2]) >> BITS)
    cs = S + ((t2 * (COS[0] + ((t2*cos_poly) >> BITS))) >> BITS)
    return sign*((s0*cs + c0*sn) >> BITS), (c0*cs - s0*sn) >> BITS


def excludes(box, limit, cutoff):
    """Return the index witnessing exclusion, or zero to subdivide."""
    ka, kb, pa, pb = box
    k = (ka + kb) // 2
    dk = kb - k
    r = (pa + pb) // 2
    x = r + (k - TOP)//8
    winding = (x + PI) // TAU
    x -= winding*TAU
    previous = 0

    # Linear coefficients in the two independent normalized coordinates
    # (sheared momentum and parameter), followed by an error parallelogram.
    xp, xk = pb - r, dk//8
    pp, pk = 0, 0
    ex, ey = 2 + 2*abs(winding), 0
    slope = 0
    horizontal = True
    ratio = S - ka // 2
    qcenter = S - k // 2
    qp, qk, qerror = 0, -(dk//2), 2

    for n in range(1, limit + 1):
        angle_error = ex if horizontal else ((ex*abs(slope)) >> BITS) + ey + 1
        radius = abs(xp) + abs(xk) + angle_error
        if radius > cutoff or ex > S or ey > S:
            break

        sn, cs = sincos(x)
        second_order = (radius*radius + 1) // 2
        delta_cos = (((abs(sn) + EPS)*radius + second_order) >> BITS) + EPS + 2
        lower_cos = cs - delta_cos
        lower_product = ((ka if lower_cos >= 0 else kb) * lower_cos) >> BITS
        ratio = 2*S - lower_product - S2 // ratio
        if ratio < 3*S//8:
            return n

        # Alternative enclosure that retains signed correlations in the ratio.
        # The tangent to -1/q at positive qcenter bounds it from above.
        aa = 2*S - ((k*cs) >> BITS)
        deriv = (k*sn) >> BITS
        nonlinear = dk*radius + second_order
        denom = qcenter*qcenter
        qcenter = aa - S2 // qcenter
        qerror = (qerror*S2)//denom + ((abs(deriv)*angle_error + nonlinear) >> BITS)
        qerror += 2*EPS + 20
        qp = ((deriv*xp) >> BITS) + qp*S2//denom
        qk = ((deriv*xk - cs*dk) >> BITS) + qk*S2//denom
        affine_bound = qcenter + abs(qp) + abs(qk) + qerror
        if affine_bound < 3*S//8:
            return n
        ratio = min(ratio, affine_bound, 8*S//3 + 1)
        if qcenter < 3*S//8:
            qerror = max(0, qerror + qcenter - 3*S//8)
            qcenter = 3*S//8
        if qcenter > 3*S or qerror > S//8:
            qcenter, qp, qk, qerror = ratio, 0, 0, 0

        # Lift the centered update, then reduce by an integral multiple
        # of the approximated period. The small error is included below.
        center = 2*x - previous - deriv
        winding = (center + PI) // TAU
        previous, x = x, center - winding*TAU

        a = aa
        xp, pp = ((a*xp) >> BITS) - pp, xp
        xk, pk = ((a*xk - sn*dk) >> BITS) - pk, xk

        # The linearization errors in the new angle have this common bound.
        # Uniformly |K| <= 1, |sin| <= 1 and |cos| <= 1.
        residual = (nonlinear >> BITS) + 2*EPS + 2*abs(winding) + 10

        if horizontal:
            bx, by = a - slope, S
            cx, cy = -S, 0
        else:
            bx, by = ((a*slope) >> BITS) - S, slope
            cx, cy = a, S

        # Reorient the parallelogram along the first propagated axis.
        # Retain exact bounds even when this axis is almost vertical.
        horizontal = abs(bx) >= abs(by)
        if horizontal:
            slope = by*S // bx
            new_ex = ((abs(bx)*ex + abs(cx)*ey) >> BITS) + residual + 3
            new_ey = (abs(cy*S - slope*cx)*ey) >> (2*BITS)
            new_ey += ((abs(slope)*residual) >> BITS) + 12
        else:
            slope = bx*S // by
            new_ex = ((abs(by)*ex + abs(cy)*ey) >> BITS) + 3
            new_ey = ((abs(cx*S - slope*cy)*ey) >> (2*BITS)) + residual + 12
        ex, ey = new_ex, new_ey
    return 0


def cover(lower, upper, limit=120):
    a = Fraction(lower) * S
    b = Fraction(upper) * S
    ka = a.numerator // a.denominator
    kb = -(-b.numerator // b.denominator)
    stack = [(ka, kb, 0, PI + 2 + (TOP-ka)//8)]
    count, highest, depth = 0, 0, 0
    start = time.monotonic()
    while stack:
        box = stack.pop()
        count += 1
        n = excludes(box, limit, S//25)
        if n:
            highest = max(highest, n)
        else:
            ka, kb, pa, pb = box
            # Initial momentum errors tend to enter sooner than parameter
            # errors. Bisect the larger suitably weighted uncertainty.
            if (kb-ka) > 4*(pb-pa):
                m = (ka+kb)//2
                if m == ka:
                    raise RuntimeError(f"unresolved box {box}")
                stack.append((ka,m,pa,pb))
                stack.append((m,kb,pa,pb))
            else:
                m = (pa+pb)//2
                if m == pa:
                    raise RuntimeError(f"unresolved box {box}")
                stack.append((ka,kb,pa,m))
                stack.append((ka,kb,m,pb))
            depth = max(depth, len(stack))
        if count % 25000 == 0:
            print(f"Checked {count} boxes in {time.monotonic()-start:.1f} s", file=sys.stderr)
        if count >= 2_500_000:
            raise RuntimeError("cover exceeded its box budget")
    print(f"Checked {count} boxes, deepest witness {highest}, max stack {depth}", file=sys.stderr)
    return count, highest


if __name__ == "__main__":
    check_constants()
    cover(CANDIDATE, UPPER, limit=185)
    print(json.dumps({"interval": [PUBLISHED_LOWER, CANDIDATE]}))
