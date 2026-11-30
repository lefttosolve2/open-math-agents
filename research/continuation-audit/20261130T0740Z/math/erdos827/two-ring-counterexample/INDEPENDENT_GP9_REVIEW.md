# Independent geometric review of the GP9 two-ring counterexample

**Result: PASS at the stated nine-point scope.**

The exact coordinates, strong general position, complete radius
classification, two saturated fans, every bad five-subset, and the
absence of a common concentric incircle have been independently checked.
The author inputs were not changed. The review does not establish a
counterexample at 37 points, meet either the >=13 or 36-edge threshold,
refute a Hamiltonian-cycle-only assertion, or provide a Lean proof.

## Independence and binding

`independent_gp9_review.py` imports no author implementation and does
not execute it. The author Python file is read only as opaque bytes to
bind its SHA256. The reviewer reconstructs the squared parameters from
the displayed coordinate constants and performs separate rational
linear algebra in Q(sqrt(1705),sqrt(2130)). Field inverses are computed
by four-by-four Gaussian elimination. New 128-bit dyadic root bounds
come from integer square roots; the author root intervals are not
used as numerical inputs to this computation.

The exact author note, script, certificate, and manifest are hash-bound
in `INDEPENDENT_GP9_REVIEW.json`. The reviewer also hashes this note
and its own implementation. The same author hashes are checked again
after the run. The author manifest's historical review-pending status
is preserved; this separate receipt records the completed review.

## Radius formula and exact algebra

For p(t)=(t,1/t), the squared side length is
(t-s)^2(1+t^2s^2)/(t^2s^2). Direct expansion of the three-point
Cartesian determinant gives
(s-t)(v-t)(v-s)/(tsv). Hence the usual circumradius formula yields

\[
 4R^2=UVW+(UVW)^{-1}
       +U+U^{-1}+V+V^{-1}+W+W^{-1},
 \qquad U=t^2,\ V=s^2,\ W=v^2.
\]

The independent field computation uses this expanded expression. For
every one of the 84 triangles, a separate calculation directly from
Cartesian coordinate intervals recomputes all three squared side
lengths and the doubled area. Its circumradius enclosure agrees with
the exact field result. All areas are separated from zero, and every
radius is strictly positive.

The basis 1,a,b,ab is valid because 1705, 2130, and their product are
nonsquares. The quadratic equations and sum/product identities for
the U_i hold exactly. In particular, the displayed engineering
equalities have left and right sides 42/25 and 72/25, respectively.
Expansion of the author's D1+D2 and D1-D2 expressions gives their
stated factors, so the derivation of the two matched fans is sound.

The 84 radii have exactly 24 distinct values. Every author class and
its complete triangle list agrees with the independent classification.
Fresh interval enclosures also separate all 24 real values; the
smallest certified separation between different squared radii is
positive, approximately 0.0157606886. This decimal is descriptive,
not a proof input.

## Strong general position

The five distinct squared magnitudes are positive and separated by
independent rational intervals. Their specified signs give nine
distinct, nonzero parameters. The determinant identity proves that
no three points are collinear, and all 84 direct Cartesian interval
checks independently exclude zero doubled area.

A circle restricted to the hyperbola has equation
t^4+alpha t^3+gamma t^2+beta t+1=0. Four distinct hyperbola points
are therefore concyclic exactly when their signed parameter product
is one. The converse gives a genuine circle because four distinct
real points cannot lie on a radius-zero or imaginary circle.

For every one of the 126 four-subsets, the independent field product
of its squared parameters differs from one. Its independently
generated interval is disjoint from one and lies inside the author's
claimed interval. Each separation exceeds 2/25, and the minimum is
approximately 0.0858647404. Thus even the squared parameter product
cannot equal one, which excludes the signed circle condition. Every
author interval and its claimed separation was checked.

## Complete fans and every bad five-subset

The two exact squared radii at apex 0 are

\[
 \frac{120001}{20184}\mathbin{\pm}
            \frac{553\sqrt{1705\cdot2130}}{756900}.
\]

They are positive and distinct. Rebuilding all fans from all 84
triangles confirms that each of these two classes has eight edges,
degree two at every completion point, and exactly the two four-cycle
components listed by the author. Their edge sets are disjoint. The
maximum fan size over every apex and every radius in the configuration
is eight; no undisclosed larger fan or extra edge is present.

The author's short all-five-bad proof is valid. A five-subset containing
an antipodal pair has two triangles obtained by exchanging the two
members of that pair, preserving all squared magnitudes. If no pair
occurs, the subset must contain the apex and one point from each of
the four magnitude classes, where the engineered equality supplies
a repeated radius. The independent script additionally constructs
its own witness for each of the 126 five-subsets and checks every
author witness individually.

The complete exact counts agree:

| Quantity | Independent value |
| --- | ---: |
| Triangles / radius classes | 84 / 24 |
| Equal-radius unordered triangle pairs | 192 |
| Pair unions of sizes 4, 5, 6 | 84, 92, 16 |
| Four-set face types (1,1,1,1), (1,1,2), (2,2) | 48, 72, 6 |
| x=d22 / y=d4 | 6 / 0 |
| Bad five-subsets | 126 of 126 |
| Saturated fans at the displayed apex | 2, each of size 8 |

## The dual geometric conclusion

After translating the apex to the origin, the line
2c dot v_i=|v_i|^2 is the perpendicular bisector associated to the
completion vector v_i. Pairwise line intersections are exactly the
triangle circumcenters. Strong general position guarantees that the
lines are pairwise nonparallel and that no three concur. Distinct
fan edges give distinct circumcenters: otherwise their common circle
would contain the apex and at least three completion points.

Thus the two complete fans give two distinct concentric intersection
rings, with two points of each ring on every line, as claimed.

For t=sqrt(U1)>0, the squared distances of the opposite completion
points from the apex differ by

\[
 4\left(\sqrt{6U_1}+\frac1{\sqrt{6U_1}}\right)>0.
\]

The corresponding squared line distances from the ring center differ
by the bracket itself. Independent intervals bound it strictly above
zero (approximately 3.14497995). Hence those two lines cannot both
be tangent to one circle centered at that ring center. This proves
the advertised obstruction to a common **concentric** incircle. It
does not address a circle centered elsewhere.

The packet therefore is a valid counterexample to the stated
size-independent disconnected-ring rigidity claim, including its
all-five-subsets-bad strengthening. Its nine-point construction leaves
the larger size and Hamiltonian restrictions outside that scope.

Reproduce this review with `python independent_gp9_review.py` from
the packet directory. It writes only the independent review receipt.
