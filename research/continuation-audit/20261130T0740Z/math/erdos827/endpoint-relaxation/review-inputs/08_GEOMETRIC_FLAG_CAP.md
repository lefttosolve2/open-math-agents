# The geometric flag coefficient: sharpness and a rhombus exclusion

Status: complete ordinary mathematical arguments, with an exact rational
finite audit of the explicit 37-point example. The new classification and
conic arguments in this note have not been formalized in Lean. The audit is
not a kernel or official-checker result. All work is local and confined to
`tharunekam/open-math-agents`.

## Main conclusions

The coefficient 132 in the **unconditional general-position** bound

\[
B\le132d_{22}
\]

cannot be reduced. There is an explicit 37-point general-position example
with d22=1 and B=132. This is a statement about the actual ordered
double-common-neighbor correction and actual two-pair four-set count.
The example has a rainbow five-set, so it does not satisfy the no-rainbow
hypothesis used by the H2 proof. It is not a counterexample to H2, H1, or
Erdős 827.

Two additional geometric facts explain the sharpness and provide a useful
refinement for H1:

1. In general position, a four-set has exactly two distinct face radii,
   each appearing twice, **if and only if it is a parallelogram**.
2. A rhombic parallelogram cannot be the ring of an equal-radius fan
   four-cycle with an external apex in general position. Nonrhombic
   parallelograms can have arbitrarily many such apices.

Consequently B can be bounded using only nonrhombic parallelograms. This
retains a positive contribution from rhombi in the final deficit inequality.
It does not by itself finish H1. A smaller universal coefficient in the
no-rainbow setting would need to use that setting or another global
constraint, rather than only the GP geometry already used by the current
correction theorem.

## 1. The actual counts and source boundary

Use the original radius coloring and source graph H_a on triangles through
a. Adjacency means distinct, equal-radius triangles with intersection size
two. B counts ordered distinct nonadjacent triangle pairs with exactly two
common neighbors, summed over all apices. The existing finite graph and
labeling arguments identify each such pair with opposite edges of a fan
four-cycle. Each cycle contributes four ordered pairs.

The count d22 is the actual cardinality of `twoPairFourSets`: the four-sets
whose ordered equal-radius collision fiber has cardinality four. The
previous geometric classification identifies this with the 2+2 face-radius
pattern. The exact original predicates and fixed-chord inputs are in
[the fork's pinned R3](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean),
Git blob `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`, and
[the original R1 geometry](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean),
Git blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`.

The new source `round2/four-cycle/FourCycleGeometry.lean` already gives an
uncompiled proof that every fan four-cycle has a parallelogram ring and
that every GP parallelogram has two distinct paired face radii. The converse
classification proved next is additional ordinary mathematics.

## 2. Exactly two paired face radii force a parallelogram

Let A,B,C,D be four points in general position. Relabel them so that ABC
and ABD have one radius r, while ACD and BCD have another radius s, with
r different from s. Every 2+2 partition of the four faces has this form:
choose the common chord of the first face pair as AB.

Apply a Euclidean similarity so that

\[
A=(-1,0),\quad B=(1,0),\quad C=(x,y),\quad D=(z,w).
\]

Here y is nonzero. The center of ABC is (0,k), where

\[
k=\frac{x^2+y^2-1}{2y}.
\]

A circle of radius r through A and B has center (0,k) or (0,-k). The ABD
center cannot equal the ABC center, since the four points are not concyclic.
It is therefore (0,-k). Substituting D in that circle gives

\[
F:=y(z^2+w^2-1)+w(x^2+y^2-1)=0.                 \tag{1}
\]

The centers of ACD and BCD are also distinct. Their sum is C+D by the
original chord-sum identity. Reflection in (C+D)/2 sends the first circle
to the second, so the point C+D-B lies on the circle through A,C,D. Thus
the cyclic determinant

\[
P=\det\begin{pmatrix}
-1&0&1&1\\
x&y&x^2+y^2&1\\
z&w&z^2+w^2&1\\
x+z-1&y+w&(x+z-1)^2+(y+w)^2&1
\end{pmatrix}
\]

vanishes. Put

\[
L=xw-yz,\quad S=w+y,\quad T=xz+yw-1,\quad H=z-x.
\]

Direct expansion gives the two exact polynomial factorizations

\[
P+2F=-2(L-S)(T+H),\qquad
P-2F=-2(L+S)(T-H).
\]

Together with (1), these give

\[
(L-S)(T+H)=0,\qquad(L+S)(T-H)=0.                \tag{2}
\]

There are four cases, all explicit.

- If L-S=L+S=0, then w=-y and, because y is nonzero, z=-x. Hence D=-C
  and A+B=C+D=0: the four points form a parallelogram.
- If L-S=T-H=0, then
  `(x-1)w-y(z+1)=0` and `yw+(x-1)(z+1)=0`.
  Multiplying and adding eliminates z+1 and gives
  `((x-1)^2+y^2)w=0`. The coefficient is positive, so w=0 and z=-1.
  This makes D=A, forbidden by distinctness.
- If T+H=L+S=0, the same calculation with x+1 and z-1 gives D=B,
  again forbidden.
- If T+H=T-H=0, then z=x and yw=1-x². In this case
  `k=(y-w)/2`. The point
  `h=(x-1,(y+w)/2)` is a circle center for A,C,D. Its squared distance
  to C or D is `1+(y-w)^2/4=r²`, and its squared distance to A is the
  same because `x²+yw=1`. Thus ACD also has radius r. The unique circle
  of the noncollinear triangle ACD already has radius s, so r=s,
  contradicting the two distinct radius values.

The parallelogram case is the only possibility. Conversely, the half-turn
of any parallelogram pairs its opposite triangular faces. Under GP those
paired radii are distinct, as proved by the original center identity in
`FourCycleGeometry.lean`. Thus d22 is exactly the count of parallelograms
in a GP set.

The fourth algebraic case is the familiar orthocenter configuration. The
calculation above proves the radius equality directly, so no unproved
classification of orthocentric systems is needed.

## 3. Exact locus of possible apices

Fix a noncyclic, nondegenerate parallelogram with cyclic vertices

\[
Q=\{0,u,u+v,v\}.
\]

Let U=||u||², V=||v||², and let an external apex be a=su+tv. Suppose the
five points are in general position. Let k be the center of the triangle
{a,0,u}, with radius R. Since 0,u,a lie on that circle,

\[
2k\cdot u=U,\qquad 2k\cdot a=\|a\|^2.
\]

The four fan circles have the same radius precisely when a-v also lies
on this circle. The other three centers are then

\[
a+u-k,\qquad k+v,\qquad a-k.
\]

Their membership and radius conditions follow by reflection and translation
from the four points 0,u,a,a-v on the first circle. Conversely, the original
chord-sum identities for a GP fan four-cycle force these centers, and hence
the same additional circle membership.

That membership says

\[
2k\cdot v=2a\cdot v-V.
\]

Substitute a=su+tv in the two center equations. The cross term cancels and
the exact apex equation is

\[
U\,s(s-1)=V\,t(t-1).                          \tag{3}
\]

This equivalence concerns the actual four fan circumradii; it is not only
a necessary affine relation between the ring vertices.

### Rhombi admit no GP external apex

If U=V, equation (3) factors as

\[
(s-t)(s+t-1)=0.
\]

These are exactly the two diagonals of Q. An external apex on either
diagonal is collinear with two ring vertices. Thus a rhombic parallelogram
cannot occur as a fan-four-cycle ring in general position.

### Otherwise the locus is a rectangular hyperbola

If U is different from V, translating s,t by one half gives

\[
U(s-\tfrac12)^2-V(t-\tfrac12)^2=(U-V)/4.
\]

This is a nondegenerate hyperbola centered at (u+v)/2. Its asymptotic
directions in the actual Euclidean plane are
`sqrt(V)u+sqrt(U)v` and `sqrt(V)u-sqrt(U)v`.
Their dot product is VU-UV=0, so the hyperbola is rectangular. It has
infinitely many candidate apices. A finite GP set does not impose a
constant bound smaller than the number of available external points.

## 4. An explicit globally sharp GP37 configuration

Let p(t)=(t,1/t), and use parameters

\[
\mathcal T=\{-3,-2,2,3,4,5,\ldots,36\},\qquad
X=\{p(t):t\in\mathcal T\}.
\]

There are 37 points. Let the distinguished ring be

\[
Q=\{p(2),p(3),p(-2),p(-3)\}.
\]

It is a parallelogram centered at zero, with the indicated cyclic order.
Its two diagonals have different lengths, so it is not cyclic. It is not
a rhombus either: `p(2) dot p(3)=6+1/6`, which is nonzero.

### General position is exact

A line meets xy=1 in at most two points, so no three chosen points are
collinear. For four distinct nonzero parameters t1,t2,t3,t4, the cyclic
determinant satisfies

\[
\det\bigl[t_i,\ t_i^{-1},\ t_i^2+t_i^{-2},\ 1\bigr]_{i=1}^4
=\frac{\prod_{i<j}(t_j-t_i)\,(1-t_1t_2t_3t_4)}
       {(t_1t_2t_3t_4)^2}.
\]

One way to verify the identity is to multiply row i by t_i² and split the
column t_i⁴+1 into two columns in the determinant expansion. Both terms
are Vandermonde determinants. Thus the four points are concyclic exactly
when their parameter product is one. Every chosen parameter has absolute
value at least two, so this never happens. X satisfies the exact original
GP conditions.

### The distinguished Q is the only parallelogram

For any nondegenerate central conic `q(x)=c`, with invertible quadratic
form matrix M, a parallelogram on the conic has vertices h+u,h-u,h+v,h-v
with independent u,v. Subtracting the equations at opposite vertices gives
`hᵀMu=hᵀMv=0`. Hence h=0: its center is the conic center.

Apply this to xy=1. Every parallelogram among the selected points must use
two antipodal pairs about zero. The only parameters whose negatives are
also selected are 2 and 3. Therefore Q is the only parallelogram. By the
classification in section 2, the actual count is d22=1.

### Every one of the other 33 points supplies four flags

The squared circumradius of three distinct points p(t),p(s),p(v) is

\[
R^2(t,s,v)=
\frac{(t^2s^2+1)(s^2v^2+1)(v^2t^2+1)}{4t^2s^2v^2}.        \tag{4}
\]

This follows directly from the three squared side lengths and the nonzero
triangle determinant. Crucially, it depends only on the squared parameters.
For any apex p(t), t=4,...,36, the four boundary fan triangles with ring
parameters 2,3,-2,-3 therefore have exactly the same circumradius. The GP
fixed-chord cap prevents extra neighbors from attaching to their H_a cycle.
Its four ordered opposite pairs contribute four actual double-common flags.

There are 33 such apices, giving B>=132. Conversely the actual geometric
bound already proved gives B<=132*d22=132. Thus

\[
d_{22}=1,\qquad B=132.
\]

This establishes **global** sharpness of the unconditional coefficient,
not merely sharpness of one ring/apex fiber while ignoring additional
two-pair sets. The same construction with positive parameters through n-1
works for any n>=4 and realizes the general coefficient 4(n-4).

### Exact finite audit and the no-rainbow boundary

`geometric_flag_audit.py` uses rational coordinates and solves all 7,770
actual triangle circumcenters. It checks the distance equations and (4)
for each triangle. It tests all 66,045 four-sets against an actual
circumcircle, classifies their four face radii, and constructs the actual
source graph at each apex using exact rational squared radii. Equal squared
radii are equivalent to equal radii because these actual nonempty circles
have nonnegative radii.

The audit obtains:

| Quantity | Exact value |
| --- | ---: |
| Collinear triples | 0 |
| Concyclic four-sets | 0 |
| Four-sets with four distinct face radii | 64856 |
| Four-sets with one repeated face-radius pair | 1188 |
| Four-sets of type 2+2 | 1 |
| Monochromatic four-sets | 0 |
| Ordered shared-edge collision count A | 2380 |
| Actual ordered double-common flags B | 132 |
| Maximum graph degree | 2 |
| Maximum vertex radius-fiber size | 4 |
| Dense vertex-radius pairs K | 0 |
| Partner mass N | 4892 |

The five parameters 4,5,6,7,8 give ten distinct squared circumradii under
(4), also checked exactly and recorded individually in the adjacent JSON.
Thus this example explicitly contains a rainbow five-set. It proves that
the unconditional coefficient cannot decrease; it says nothing against
the no-rainbow theorem or the 39-dense-pair consequence of that hypothesis.

## 5. A valid refinement that remains available for H1

Write x_N for the number of nonrhombic parallelograms and x_R for the
number of rhombi, so d22=x_N+x_R. Section 3 shows that no ordered bad flag
maps to a rhombus. The same finite injection therefore gives

\[
B\le132x_N.
\]

Retain the nonnegative packing remainder F and put M=864K. The existing
no-rainbow budgets then give

\[
\begin{aligned}
M&\ge24642+F+21\delta+50x_N+50x_R+238d_4+\Phi,\\
M+82x_N&\ge46620+F+19\delta+50x_R+226d_4.
\end{aligned}
\]

The same weights 41 and 25 eliminate x_N and yield

\[
66M\ge2175822+66F+1336\delta+3300x_R+15408d_4.             \tag{5}
\]

In particular M>=32967+50x_R. This improvement is real when many rhombi
are present. It is not a contradiction for every multiple-dense-radius
configuration, and its new geometric classification/exclusion inputs have
not yet been formalized. The sharpness example has x_R=0 and already
contains a rainbow five-set; further progress on H1 must connect the
no-rainbow condition or dense-radius incidences to additional geometric
structure, rather than assume a uniformly smaller unconditional flag cap.

## Reproducible certificates and verification boundary

The adjacent `geometric_flag_audit.py` uses Python's exact `Fraction`
arithmetic and writes the full coordinate/count/rainbow record to
`geometric_flag_audit.json`. It checks actual circumcenters and graph
relations, rather than relying on the asserted bound to reconstruct a
count. The result is a reproducible exact finite computation.

The separate `geometric_flag_polynomials.py` verifies 11 general identities
using exact symbolic rational arithmetic, including both classification
factorizations, the mixed-case elimination, the last case's circle-center
distances, the apex conic, and the rectangular-hyperbola circle and radius
formulas. Its adjacent JSON records every identity and the zero difference.
These certificates support the ordinary proofs above. Neither script
elaborates Lean, audits Lean axioms, or constitutes an official acceptance
result. The source files and outputs are pinned in `GEOMETRIC_FLAG_VALIDATION.json`.
