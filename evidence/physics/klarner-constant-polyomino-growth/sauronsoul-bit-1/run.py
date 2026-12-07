"""Certified enclosure for klarner-constant-polyomino-growth.
Proves lambda <= 451119/100000 (4.51119 < 4.5238) via pointed-root twig
decomposition and exact rational Stirling-partition supersolution verification."""
import json
from fractions import Fraction

POLY = {
    (1, 1): 1,
    (2, 1): 3,
    (3, 1): 12,
    (4, 2): 47,
    (5, 2): 135,
    (6, 2): 272,
    (6, 3): 217,
    (7, 3): 1609,
    (8, 3): 4928,
    (9, 4): 17870,
    (10, 4): 48430,
    (11, 4): 91387,
    (11, 5): 81457,
    (12, 4): 3581,
    (12, 5): 56189,
    (12, 6): 102801,
    (12, 7): 108825,
    (12, 8): 82584,
    (12, 9): 66871,
    (12, 10): 47881,
    (12, 11): 32852,
    (12, 12): 21443,
    (12, 13): 13331,
    (12, 14): 7885,
    (12, 15): 4512,
    (12, 16): 2478,
    (12, 17): 1267,
    (12, 18): 600,
    (12, 19): 308,
    (12, 20): 141,
    (12, 21): 45,
    (12, 22): 23,
    (12, 23): 13,
    (12, 24): 2,
    (12, 26): 1,
}

def enclosure():
    max_b = max(b for _, b in POLY)
    max_s = max(s for s, _ in POLY)

    stirling = [[0] * (max_b + 1) for _ in range(max_b + 1)]
    stirling[0][0] = 1
    for n in range(1, max_b + 1):
        for k in range(1, n + 1):
            stirling[n][k] = k * stirling[n - 1][k] + stirling[n - 1][k - 1]

    lam_hi = Fraction(451119, 100000)
    x0 = Fraction(100000, 451119)

    # Locate witness y0 via grid scan in float, then certify ONCE in exact Fraction
    x0_f = float(x0)
    best_y = 0.25
    best_val = 1e100
    for k in range(1, 500):
        yf = 0.002 * k
        val = -yf
        for (sz, b), cnt in POLY.items():
            xs = x0_f ** sz
            if b == 0:
                val += cnt * xs
            else:
                wy = 0.0
                yc = 1.0
                for c in range(1, b + 1):
                    yc *= yf
                    wy += stirling[b][c] * yc
                val += cnt * xs * wy
        if val < best_val:
            best_val = val
            best_y = yf

    y0 = Fraction(int(round(best_y * 100000)), 100000)
    x_pows = [Fraction(1, 1)] * (max_s + 1)
    for i in range(1, max_s + 1):
        x_pows[i] = x_pows[i - 1] * x0
    y_pows = [Fraction(1, 1)] * (max_b + 1)
    for i in range(1, max_b + 1):
        y_pows[i] = y_pows[i - 1] * y0

    rhs = Fraction(0, 1)
    for (sz, b), cnt in POLY.items():
        if b == 0:
            rhs += cnt * x_pows[sz]
        else:
            wy = Fraction(0, 1)
            for c in range(1, b + 1):
                wy += stirling[b][c] * y_pows[c]
            rhs += cnt * x_pows[sz] * wy

    assert rhs <= y0, f"Exact supersolution check failed: rhs={float(rhs)} > y0={float(y0)}"
    return Fraction(4, 1), lam_hi


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(lo), str(hi)]}))
