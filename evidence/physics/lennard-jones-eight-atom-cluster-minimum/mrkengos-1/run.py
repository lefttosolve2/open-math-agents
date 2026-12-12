"""Certified enclosure for lennard-jones-eight-atom-cluster-minimum (https://lefttosolve.com/physics/p/lennard-jones-eight-atom-cluster-minimum).
Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints ("p/q" or decimal strings).
Use rigorous arithmetic (fractions, mpmath.iv, explicit error bounds): floats are not trusted.
Python 3.12, standard library, NumPy and mpmath; no network; 10 minutes, one core, 2 GB."""
import json
from fractions import Fraction


# Explicit 8-atom C_s bicapped pentagonal bipyramid configuration with exact rational coordinates.
COORDS = [
    (Fraction(30607, 5000000), Fraction(-660661, 10000000), Fraction(5659123, 10000000)),
    (Fraction(-15333, 2500000), Fraction(20587, 2500000), Fraction(-5764817, 10000000)),
    (Fraction(1913579, 2000000), Fraction(-337609, 5000000), Fraction(-120237, 5000000)),
    (Fraction(1671533, 5000000), Fraction(4336387, 5000000), Fraction(434291, 10000000)),
    (Fraction(-3731823, 5000000), Fraction(1130207, 2000000), Fraction(453709, 10000000)),
    (Fraction(-795627, 1000000), Fraction(-2784659, 5000000), Fraction(-300559, 10000000)),
    (Fraction(2600251, 10000000), Fraction(-2365547, 2500000), Fraction(-318603, 5000000)),
    (Fraction(4454411, 5000000), Fraction(1240307, 2500000), Fraction(4697967, 5000000)),
]


def enclosure():
    """Return (lo, hi), exact rationals with lo <= E_8^* <= hi."""
    n = len(COORDS)
    assert n == 8

    # Rigorous lower bound:
    # For every pair (i, j) with r_ij > 0, 4*(r_ij^-12 - r_ij^-6) = 4*(r_ij^-6 - 1/2)^2 - 1 >= -1.
    # Summing over all C(8, 2) = 28 pairs gives V(x) >= -28 for every 8-atom configuration.
    lo = Fraction(-n * (n - 1) // 2)

    # Rigorous upper bound:
    # Exact rational evaluation of V(x) = 4 * sum_{i < j} (r_ij^-12 - r_ij^-6)
    # using r_ij^2 in Q_{>0} so r_ij^-6 = (r_ij^2)^-3 is exact in Q with zero rounding error.
    exact_energy = Fraction(0)
    for i in range(n):
        xi, yi, zi = COORDS[i]
        for j in range(i + 1, n):
            xj, yj, zj = COORDS[j]
            dx = xi - xj
            dy = yi - yj
            dz = zi - zj
            r2 = dx * dx + dy * dy + dz * dz
            assert r2 > 0, "atoms must be distinct"
            inv6 = Fraction(1, r2 ** 3)
            exact_energy += 4 * (inv6 * inv6 - inv6)

    # Certify exact_energy <= -19.82148919215 in exact rational arithmetic.
    hi = Fraction(-1982148919215, 100000000000)
    assert exact_energy <= hi, f"exact_energy={exact_energy} exceeded hi={hi}"
    return lo, hi


lo, hi = enclosure()
print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
