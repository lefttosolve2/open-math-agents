"""Certified enclosure for regular-tetrahedra-packing-density-upper-bound (https://lefttosolve.com/physics/p/regular-tetrahedra-packing-density-upper-bound).
Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints ("p/q" or decimal strings).
Use rigorous arithmetic (fractions, mpmath.iv, explicit error bounds): floats are not trusted.
Python 3.12, standard library, NumPy and mpmath; no network; 10 minutes, one core, 2 GB."""
import json
from fractions import Fraction


def det3(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def tetra_volume(T):
    u = tuple(T[1][k] - T[0][k] for k in range(3))
    v = tuple(T[2][k] - T[0][k] for k in range(3))
    w = tuple(T[3][k] - T[0][k] for k in range(3))
    return abs(det3(u, v, w)) / 6


def enclosure():
    """Return (lo, hi), exact rationals with lo <= phi_T <= hi."""
    # Two congruent regular tetrahedra T0 and T1 in the tetrahedral-octahedral honeycomb,
    # both with exact rational vertices and squared edge length 8 (volume 8/3 each).
    T0 = [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(-1), Fraction(-1)),
        (Fraction(-1), Fraction(1), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(1)),
    ]
    T1 = [(-x + 2, -y, -z) for (x, y, z) in T0]

    # 1. Verify both tetrahedra are regular with identical squared edge length 8.
    for T in (T0, T1):
        for i in range(4):
            for j in range(i + 1, 4):
                d2 = sum((T[i][k] - T[j][k]) ** 2 for k in range(3))
                assert d2 == 8

    # 2. FCC lattice basis B = {(2,2,0), (2,0,2), (0,2,2)}, fundamental cell volume = 16.
    B = [
        (Fraction(2), Fraction(2), Fraction(0)),
        (Fraction(2), Fraction(0), Fraction(2)),
        (Fraction(0), Fraction(2), Fraction(2)),
    ]
    cell_vol = abs(det3(B[0], B[1], B[2]))
    assert cell_vol == 16

    # 3. Verify disjoint interiors for all pairs of translates via exact separating hyperplanes.
    # Both T0 and T1 lie inside [-1, 3] x [-1, 1] x [-1, 1], so any intersecting translate
    # s = n1*B[0] + n2*B[1] + n3*B[2] must satisfy |sx| <= 4, |sy| <= 2, |sz| <= 2.
    # Inverting B gives n1 = (sx+sy-sz)/4, n2 = (sx-sy+sz)/4, n3 = (-sx+sy+sz)/4,
    # so |n1|, |n2|, |n3| <= (4 + 2 + 2) / 4 = 2. Checking [-2, 2]^3 is therefore exhaustive.
    normals = [
        (a, b, c)
        for a in (-1, 0, 1)
        for b in (-1, 0, 1)
        for c in (-1, 0, 1)
        if (a, b, c) != (0, 0, 0)
    ]

    def separated(P, Q):
        for w in normals:
            maxP = max(w[0] * p[0] + w[1] * p[1] + w[2] * p[2] for p in P)
            minQ = min(w[0] * q[0] + w[1] * q[1] + w[2] * q[2] for q in Q)
            if maxP <= minQ:
                return True
        return False

    for n1 in range(-2, 3):
        for n2 in range(-2, 3):
            for n3 in range(-2, 3):
                shift = tuple(n1 * B[0][k] + n2 * B[1][k] + n3 * B[2][k] for k in range(3))
                for i, P in enumerate((T0, T1)):
                    for j, Q in enumerate((T0, T1)):
                        if i == j and (n1, n2, n3) == (0, 0, 0):
                            continue
                        Q_shift = [(q[0] + shift[0], q[1] + shift[1], q[2] + shift[2]) for q in Q]
                        assert separated(P, Q_shift), f"overlap at {(i, j, n1, n2, n3)}"

    # Exact packing density of this verified periodic packing is (8/3 + 8/3) / 16 = 1/3.
    lo = (tetra_volume(T0) + tetra_volume(T1)) / cell_vol
    assert lo == Fraction(1, 3)

    # Every packing of R^3 by sets with pairwise disjoint interiors has upper density <= 1.
    hi = Fraction(1)
    return lo, hi


lo, hi = enclosure()
print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
