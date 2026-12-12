# A proven upper bound lambda_c <= 3.195904 for planar Gilbert percolation

For a planar Poisson process of intensity lambda, with points joined at distance at most one, the program proves
**lambda_c <= 3.195904**. The lower end, 0.7698, is the published bound of Kong and Yeh
([arXiv math/0610751](https://arxiv.org/abs/math/0610751)), quoted as the brief allows; the program checks only the
upper end. The exact critical intensity remains open.

The method is the fresh-cell exploration with the whole-cell two-hop rule of the earlier, still unreviewed
submissions to this problem, pull requests #231986 (3.1975585) and #241188 (3.1963); this submission keeps their
argument and changes the design and the area bounds. The design (lattice and core polygon) was found by a swarm
search in the Emergence Lab app and is written in run.py as exact binary fractions. The area of every polygon inside a
unit disk is enclosed with interval arithmetic on the exact circle (no inscribed polygon), and the parent's core is cut
into sixteen times as many triangles.

## The certificate

Take the triangular-lattice graph on the sites i a + j b (i, j integers; the six neighbours of v are v +- a, v +- b,
v +- (a - b)). Its independent site percolation threshold is 1/2 (Kesten). Let H be the Voronoi cell of the site 0 and
K a convex polygon inside H; translate both to every site. Distinct cells have disjoint interiors, and the countably
many cell boundaries carry no Poisson point almost surely. The program checks that every point of H is within
distance one of every point of K: the distance is convex in each point, so it suffices to test the corner pairs.

Explore from a site whose core holds a Poisson point, with a fixed order, testing each site at most once (a failed
site is never tested again). A site v entered from an open neighbour whose accepted point x lies in the neighbour's
core succeeds if (1) a Poisson point of v's core lies within distance one of x, which is then accepted, or (2) a
Poisson point y of v's cell lies within one of x and v's core holds some Poisson point z, which is accepted (y and z
are within one by the check above; x, y, z is a path of two edges). A test looks only at v's cell, which no earlier
test has looked at, so given the whole history the Poisson process there is fresh and independent of x.

With a = |K_v within one of x|, h = |H_v within one of x| and k = |K|, the reachable core, the rest of the reachable
cell and the rest of the core are disjoint Poisson regions, and the test fails with probability

    F(a, h, k) = exp(-lambda h) + exp(-lambda k) (1 - exp(-lambda (h - a))).

On the domain a <= h, a <= k it decreases in each argument (dF/da = -lambda exp(-lambda (k + h - a)),
dF/dh = -lambda exp(-lambda h)(1 - exp(-lambda (k - a))), and dF/dk the same with h and k exchanged), so replacing
a, h, k by lower bounds, first a and then h and k, only raises F while staying in the domain (the program lowers a to
min(a, h, k) for that).

## From areas to percolation

Cover the parent's core by the fan of triangles from the mean of its corners to its edges, each cut into 16 small
triangles. For a convex polygon P and the unit disk B, |P intersected with (x + B)| has a concave square root where it
is positive (Brunn-Minkowski: the intersection at a convex combination of points contains the Minkowski combination
of the intersections), so on a small triangle each of a and h is at least its least value at the three corners. The
program encloses those corner areas, takes the lower ends, and bounds F from above at lambda = 3.195904 in interval
arithmetic for every small triangle and all six directions: every bound is below 1/2.

Fix p strictly between 1/2 and one minus the largest bound. Thin every success with an independent uniform variable
to probability exactly p given the history; the retained tests then have the law of an exploration of independent
site percolation with density p > 1/2 on the triangular lattice, which reaches infinitely many sites with positive
probability. Every retained site carries a Poisson point joined to its parent's point, and the first core point is
within one of the added origin with positive probability, so the origin lies in an infinite component with positive
probability: lambda_c <= 3.195904.

## Arithmetic

Python's fractions and mpmath only. The design's floats are converted to exact rationals; the cell (half-planes of
the lattice vectors, with a check that no longer vector can cut it), convexity, containment and the distance check
are exact. Each area of a polygon inside a unit disk is the sum, over the polygon's edges, of a triangle and two
circular sectors, enclosed in 113-bit interval arithmetic with outward rounding (mpmath's atan2 is widened by
2^-100, far above its error); only the lower end is used. The exponentials are interval exponentials, and the last
comparison with 1/2 uses the upper end.

Run `python3 -I run.py` (mpmath needed). It prints the worst failure bound of each direction and, on its last line,
the interval.
