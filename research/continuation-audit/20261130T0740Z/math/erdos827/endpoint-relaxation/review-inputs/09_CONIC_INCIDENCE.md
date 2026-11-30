# Incidences of rectangular hyperbolas and fan four-cycles

## Conclusion and scope

In a 37-point planar set in general position with no rainbow five-subset,
the number K of dense vertex–radius pairs is at least 40. The proof below
eliminates K=39 from the actual retained budgets. It is an ordinary
mathematical proof. No Lean elaboration or checker result is asserted here.
Section 5 gives a reusable inequality for larger K.

## 1. Imported identities and the four-cycle count

Use the definitions and conclusions in
`../../round2/root/THIRTY_NINE_DENSE_PAIRS.md` and
`../../round2/h1/PACKING_RESIDUAL.md`. Write x=d22 for the number of
two-pair four-sets, y=d4 for monochromatic four-sets, delta for the chord
deficit, F for the packing slack and H for the shadow slack. Let C count
all fan four-cycles with a specified apex, over all radii. The underlying
fan graph has maximum degree two, so every such four-cycle is a component.
The four ordered pairs of opposite edges of each fan four-cycle are
exactly its contribution to the double-common-neighbor count B. Thus B=4C.

Add the two inequalities

    24642 + 21 delta + 50 x + 238 y + Phi + F + 2H <= 864 K,
    21978 <= Phi + 2 delta + 12 y + 4C

after transposing Phi. This yields

    46620 + 19 delta + 50 x + 226 y + F + 2H <= 864 K + 4C.      (1)

All omitted terms on the left below are nonnegative. At K=39, the frozen
bounds give 158 <= x <= 180. Since 864*39=33696, (1) gives

    4C >= 12924 + 50x >= 20824.                                  (2)

## 2. Each contributing ring has a unique conic

Every four-cycle ring is a parallelogram and is counted by x. A ring and
an external apex support at most one four-cycle, since the boundary edges
are unique and each apex–boundary-edge triangle has a unique radius.

The exact apex equation in `../../round2/h1/GEOMETRIC_FLAG_CAP.md`,
section 3, gives the following. Write a ring as 0,u,u+v,v, and use affine
coordinates z=su+tv. Put U=|u|^2 and V=|v|^2. The ring and all its
GP four-cycle apices satisfy

    U(s-1/2)^2 - V(t-1/2)^2 = (U-V)/4.

If U=V, this is the union of the ring diagonals and GP excludes every
external apex. Otherwise it defines a nondegenerate rectangular hyperbola.
The equation is intrinsic to the ring: changing the starting vertex or
orientation in its cyclic boundary permutes s,t or replaces them by 1-s,
1-t, along with the corresponding U,V. The zero locus is unchanged.
Denote this conic by h_Q. Its center is the ring center. In particular,
every contributing ring has both an assigned conic and two antipodal
vertex pairs on that conic.

Distinct nondegenerate rectangular hyperbolas meet in at most four real
points. For an elementary proof, choose perpendicular asymptotic axes with
origin at the center of the first. In these coordinates its equation is
xy=c, c nonzero. Substitute (x,c/x) into the quadratic polynomial of the
second equation and multiply by x^2. This is a polynomial of degree at
most four. If identically zero, the coefficients of x^4,x^3,x,1 force
the coefficients of x^2,x,y,y^2 in that quadratic to vanish, and the
remaining quadratic is a constant multiple of xy-c. In that case the
two conics coincide. Otherwise there are at most four common points.

## 3. Counting rings on the conic with the most points

Choose an assigned conic h containing the largest number s of points of X.
Equation (2) ensures that a contributing ring exists. A ring assigned to h
has at most s-4 possible apices. Every ring assigned to any other conic h'
has at most 37-s possible apices, since h' contains at most (37-s)+4
points of X in total and the four ring points already belong to h'.

Each point of h has exactly one antipode about its center, and the center
is not on h. At most floor(s/2) disjoint antipodal pairs are available.
Two such pairs determine their four-element ring. Thus at most
P(s)=choose(floor(s/2),2) rings are assigned to h. This estimate concerns
just those rings and does not require all parallelograms of X to be on h.

If s is at most 34, all rings have at most 30 apices. It would follow
that 4C <= 120x, contradicting (2), since 70x <= 70*180 = 12600 < 12924.
Therefore s belongs to {35,36,37}.

When s>=35, s-4 > 37-s. Assigning the larger apex cap to at most P(s)
rings and the smaller cap to all others gives

    C <= (37-s)x + (2s-41)P(s).                                     (3)

Counting any of the x noncontributing rings in the right side can only
increase it. Substituting x<=180 gives these three upper bounds:

| s | P(s) | maximum C from (3) |
|---:|---:|---:|
| 35 | 136 | 2*180 + 29*136 = 4304 |
| 36 | 153 | 180 + 31*153 = 4923 |
| 37 | 153 | 33*153 = 5049 |

Thus C<=5049, while (2) gives C>=5206. This contradiction rules out K=39.
Since the baseline already gave K>=39, K>=40 follows.

## 4. Why the individually sharp ring estimate can improve globally

One ring can have 33 apices. If its conic contains all 37 points, every
other assigned conic meets it in at most four points, leaving no room for
a fifth point on such a conic. The common conic can support at most 153
rings. The counting argument exploits both restrictions simultaneously.

## 5. An inequality for every K

For any GP37 configuration, if C>0 let s be the maximum number of points
on an assigned conic. Then

    C <= (s-4)x,
    C <= (37-s)x + (2s-41) min(x,P(s))         whenever s>=21.

The first inequality holds for each ring. The second is the pairwise
conic intersection argument above and the coefficient 2s-41 is
nonnegative in the stated range. Combine these with (1) under no-rainbow.
