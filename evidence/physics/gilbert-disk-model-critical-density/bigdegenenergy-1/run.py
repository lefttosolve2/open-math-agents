"""Certified Gilbert-model bounds; see README.md for the exploration coupling."""
import json
import sys
from fractions import Fraction as F
from math import isqrt


def disk_hex_count(N, a, b, u0, v0):
    # Count grid squares in the child hexagon AND in the disk at a parent
    # vertex. Work with coordinates multiplied by N. In these coordinates
    # the disk test has an integer left-hand side, so flooring RHS is exact.
    disk_rhs = 4 * (b * N)**2 // a**2
    cx, cy = N*u0, N*v0
    count = 0
    for i in range(-N, N):
        h = 2*N - max(abs(i), abs(i+1))
        dx = max(abs(i-cx), abs(i+1-cx))
        rad = disk_rhs - 3*dx**2
        if rad >= 0:
            w = isqrt(rad)
            bottom = max(-h, cy-w)
            top = min(h, cy+w)
            count += max(0, top-bottom)
    return count


def ln2_above(m):
    # 2 atanh(1/3); dominate the tail using its first odd denominator.
    s = sum(F(2, (2*k+1) * 3**(2*k+1)) for k in range(m))
    return s + F(2, (2*m+1) * 3**(2*m+1)) * F(9, 8)


def main():
    a, b = 61, 200  # hexagon circumradius a/b
    N = 10000       # inverse mesh in the normalized (u,v) coordinates
    vertices = [(0, 2), (1, 1), (1, -1), (0, -2), (-1, -1), (-1, 1)]
    counts = [disk_hex_count(N, a, b, u-2, v) for u, v in vertices]
    print('Certified inner square counts by parent vertex:', counts, file=sys.stderr)
    D = 10**12
    sqrt3_below = F(isqrt(3*D**2), D)
    area = min(counts) * sqrt3_below * F(a*a, 4*(b*N)**2)
    assert area > 0
    critical_comparison = ln2_above(12) / area
    scale = 10**6
    hi = F((critical_comparison * scale).__floor__() + 1, scale)
    # Round the supplied published exact lower bound toward minus infinity.
    L = 10**9
    lo = F(isqrt(16*L**2 // 27), L)
    assert 27*lo**2 <= 16 and critical_comparison < hi < F('3.372')
    print(json.dumps({'interval': [str(lo), str(hi)]}))


if __name__ == '__main__':
    main()
