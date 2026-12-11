"""Exact certificate for the Chen-Engel-Glotzer tetrahedron packing.

The Cartesian coordinates are multiplied by 160, so every decisive comparison below
is an integer comparison.  The coordinate data and the ten separating directions are
those of the published packing, as tabulated in Mike Lady's Apache-2.0 Lean certificate
(https://github.com/LeanPool/lean-pool, TetrahedronPacking).  This file is an
independent Python replay of that arithmetic; it uses no floating-point arithmetic.

Python 3.12, standard library only; no network.  The final line is the claim JSON.
"""

import json
from fractions import Fraction
from itertools import product

# Four tetrahedra in one primitive cell.  Each entry is a Cartesian integer triple.
# The first two form the positive dimer and the last two the negative dimer.
VERTICES = (
    ((320, 320, 320), (320, -160, -160), (-160, 320, -160), (-160, -160, 320)),
    ((-320, -320, -320), (320, -160, -160), (-160, 320, -160), (-160, -160, 320)),
    ((134, -157, -343), (134, 323, 137), (614, -157, 137), (614, 323, -343)),
    ((774, 483, 297), (134, 323, 137), (614, -157, 137), (614, 323, -343)),
)

# The primitive periods a+b, b+c and c+a, in the same scaled Cartesian coordinates.
PERIODS = (
    (384, 576, 192),
    (90, 291, 573),
    (576, 36, 360),
)

# Ten integer directions.  For every potentially interacting pair of tetrahedra,
# at least one direction separates their vertex projection intervals.
AXES = (
    (1, 1, 1), (1, -5, 1), (1, 1, -5), (5, -1, -1), (1, 1, -1),
    (1, -1, -3), (1, -1, 1), (1, -1, -1), (1, 3, -1), (3, -1, 1),
)

CELL_DETERMINANT = 172191744
EDGE_SQUARED = 460800
TETRAHEDRON_VOLUME = 36864000
INVERSE_NUMERATOR = (
    (84132, 297648, -164376),
    (-200448, 27648, 317952),
    (274176, -202752, 59904),
)
LOWER_LATTICE_COORD = Fraction(-3, 2)
UPPER_LATTICE_COORD = Fraction(7, 5)

# Gravel, Elser and Kallus prove an upper bound below 1 - 2.6e-25.  The weaker
# rational endpoint used here is therefore rigorous, while erring on the safe side
# of the published decimal approximation.
HI = Fraction(10**25 - 1, 10**25)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def cross(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def det_columns(u, v, w):
    return dot(u, cross(v, w))


def shifted_lattice_vector(k):
    return tuple(
        k[0] * PERIODS[0][r] + k[1] * PERIODS[1][r] + k[2] * PERIODS[2][r]
        for r in range(3)
    )


def projection_bounds(vertices, axis):
    values = [dot(axis, vertex) for vertex in vertices]
    return min(values), max(values)


def separates(first, second, axis, shift):
    """Exact separating-plane test for second translated by shift."""
    if axis == (0, 0, 0):
        return False
    lo_first, hi_first = projection_bounds(first, axis)
    lo_second, hi_second = projection_bounds(second, axis)
    offset = dot(axis, shift)
    return hi_first <= lo_second + offset or hi_second + offset <= lo_first


def verify_regular_and_nondegenerate():
    for body, vertices in enumerate(VERTICES):
        for a in range(4):
            for b in range(a + 1, 4):
                squared = sum((vertices[a][r] - vertices[b][r]) ** 2 for r in range(3))
                require(squared == EDGE_SQUARED, f"wrong edge length in tetrahedron {body}")
        edges = [
            tuple(vertices[b][r] - vertices[0][r] for r in range(3))
            for b in range(1, 4)
        ]
        volume_times_six = abs(det_columns(*edges))
        require(volume_times_six == 6 * TETRAHEDRON_VOLUME,
                f"wrong volume in tetrahedron {body}")


def verify_lattice_inverse():
    determinant = det_columns(*PERIODS)
    require(determinant == CELL_DETERMINANT, "wrong primitive-cell determinant")
    for row in range(3):
        for column in range(3):
            entry = dot(INVERSE_NUMERATOR[row], PERIODS[column])
            require(entry == (CELL_DETERMINANT if row == column else 0),
                    "the certified lattice inverse is incorrect")


def verify_lattice_coordinate_bounds():
    """Verify every motif vertex has lattice coordinates in [-3/2, 7/5].

    If copies indexed by i and j+k meet, subtraction of the two convex combinations
    shows that every period coefficient of k is a difference of two numbers in this
    interval.  The width is 29/10 < 3, so each integer coefficient lies in [-2, 2].
    """
    width = UPPER_LATTICE_COORD - LOWER_LATTICE_COORD
    require(width == Fraction(29, 10), "unexpected lattice-coordinate width")
    for vertices in VERTICES:
        for vertex in vertices:
            for row in range(3):
                coordinate = Fraction(dot(INVERSE_NUMERATOR[row], vertex), CELL_DETERMINANT)
                require(LOWER_LATTICE_COORD <= coordinate <= UPPER_LATTICE_COORD,
                        "a vertex escapes the certified lattice-coordinate box")


def verify_all_separations():
    checked = 0
    for i, j in product(range(4), repeat=2):
        for k in product(range(-2, 3), repeat=3):
            if i == j and k == (0, 0, 0):
                continue
            shift = shifted_lattice_vector(k)
            witnesses = [
                axis for axis in AXES
                if separates(VERTICES[i], VERTICES[j], axis, shift)
            ]
            require(witnesses, f"no separating plane for pair {(i, j, k)}")
            checked += 1
    require(checked == 1996, "wrong number of relative positions checked")


def enclosure():
    verify_regular_and_nondegenerate()
    verify_lattice_inverse()
    verify_lattice_coordinate_bounds()
    verify_all_separations()

    cell_volume = abs(det_columns(*PERIODS))
    occupied_volume = 4 * TETRAHEDRON_VOLUME
    lo = Fraction(occupied_volume, cell_volume)
    require(lo == Fraction(4000, 4671), "the certified density is not 4000/4671")
    require(lo < HI, "the interval endpoints are inconsistent")
    return lo, HI


def main():
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()
