# Two saturated radius fans do not force a common concentric incircle

## Result and exact scope

There is a set of **nine** planar points in the registered strong general position—no three collinear and no four concyclic—with the following properties:

- Every five-subset has a repeated triangle circumradius.
- One apex supports two distinct radius fans, each with the maximum possible eight edges on its eight completion points.
- Each of those fans is a disjoint union of two four-cycles.
- The dual eight-line arrangement therefore has two complete intersection rings on distinct concentric circles, but its lines are not all tangent to one circle concentric with those rings.

This refutes the proposed **size-independent, disconnected-ring rigidity** route, even if all five-subsets are assumed bad. The largest fan in this configuration has size eight. It does not satisfy the registered H3 requirement of two fans of size at least thirteen, or the 36-edge saturated endpoint. It does not refute a Hamilton-cycle-only statement or any genuinely cardinality-specific statement at 37 points.

The conclusion is an ordinary exact mathematical construction. The adjacent script verifies the algebra in a degree-four number field and general position by rational intervals. No Lean theorem is claimed. The current files are frozen author outputs awaiting independent review.

## 1. Exact coordinates

Write

\[
a=\sqrt{1705},\qquad b=\sqrt{2130},\qquad w=6,
\]

with positive square roots, and define

\[
\begin{aligned}
U_1&=\frac{105+2a}{145}, &
U_4&=\frac{105-2a}{145},\\
U_2&=\frac{360+7b}{290}, &
U_3&=\frac{360-7b}{290}.
\end{aligned}
\]

All four numbers are positive and distinct, and differ from six. For orientation only, their approximate values are

\[
(U_1,U_2,U_3,U_4)
\approx(1.293678,2.355391,0.127367,0.154598).
\]

These decimals are not premises. The certificate includes rational isolating intervals for a and b and induced intervals for every U_i.

Put p(t)=(t,1/t), and take

\[
X=\{p(\sqrt6)\}\cup
\{p(\sqrt{U_i}),p(-\sqrt{U_i}):1\le i\le4\}.
\]

Label the apex p(sqrt(6)) by 0. Labels (1,2), (3,4), (5,6), (7,8) are the positive and negative parameters belonging to U1,U2,U3,U4, respectively. Each positive/negative pair is an antipodal pair about the origin of the hyperbola. This origin is not the apex.

The field Q(a,b) has degree four: 1705, 2130 and their product are nonsquares. Every squared parameter and squared circumradius below belongs to this field. The actual coordinates use further positive square roots, but the necessary radius and general-position identities depend only on their squares and the explicitly specified signs.

## 2. Hyperbola radius and general-position identities

For distinct nonzero parameters t,s,v, the squared side length satisfies

\[
|p(t)-p(s)|^2
=\frac{(t-s)^2(t^2s^2+1)}{t^2s^2}.
\]

The oriented doubled area is

\[
\det\begin{bmatrix}t&t^{-1}&1\\s&s^{-1}&1\\v&v^{-1}&1\end{bmatrix}
=\frac{(s-t)(v-t)(v-s)}{tsv}\ne0.
\]

Substituting these into the usual side-length/area formula gives, with U=t²,V=s²,W=v²,

\[
\boxed{R^2(U,V,W)
=\frac{(UV+1)(VW+1)(WU+1)}{4UVW}.} \tag{1}
\]

Equivalently,

\[
4R^2=UVW+\frac1{UVW}
+U+\frac1U+V+\frac1V+W+\frac1W. \tag{2}
\]

In particular, replacing any one parameter by its negative preserves the circumradius whenever the three points remain distinct.

No three points of X are collinear by the nonzero determinant. For four distinct nonzero parameters t_i, the four corresponding hyperbola points are concyclic exactly when

\[
\prod_{i=1}^4t_i=1. \tag{3}
\]

Indeed, substituting x=t,y=1/t into a circle equation and multiplying by t² gives a monic quartic with constant term one. Conversely, a monic quartic with four real nonzero roots of product one has the coefficient form of that circle equation; noncollinearity guarantees a genuine circle.

For each of the 126 four-subsets of X, the certificate bounds the product of its four **squared** parameters in a rational interval disjoint from one. The minimum certified separation is greater than 8/100. Thus the signed product in (3) cannot equal one for any four-subset. This proves the required no-four-concyclic condition. The interval endpoints and every individual product check are preserved in the JSON file.

## 3. Two engineered equalities

The squared parameters obey

\[
\begin{aligned}
U_1+U_4&=A=42/29,& U_1U_4&=P=1/5,\\
U_2+U_3&=B=72/29,& U_2U_3&=Q=3/10,\\
w^2PQ&=L=54/25.
\end{aligned}
\]

Equivalently U1,U4 are the two roots of 145z²−210z+29, and U2,U3 are the two roots of 290z²−720z+87. These choices satisfy

\[
A(L-1)=2wP(1-Q),\qquad
B(L-1)=2wQ(1-P). \tag{4}
\]

Here is a compact derivation showing what (4) accomplishes. Write f(U,V)=4R²(w,U,V), and let

\[
D_1=f(U_1,U_2)-f(U_3,U_4),\qquad
D_2=f(U_1,U_3)-f(U_2,U_4).
\]

Formula (2), using the pair sums and products, gives

\[
\begin{aligned}
D_1+D_2&=\frac{U_1-U_4}{wPQ}
\bigl[2wQ(P-1)+B(L-1)\bigr],\\
D_1-D_2&=\frac{U_2-U_3}{wPQ}
\bigl[2wP(Q-1)+A(L-1)\bigr].
\end{aligned}
\]

Both brackets vanish by (4), so D1=D2=0. Hence

\[
R^2(w,U_1,U_2)=R^2(w,U_3,U_4)=r^2,
\]

\[
R^2(w,U_1,U_3)=R^2(w,U_2,U_4)=s^2.
\]

The exact values are particularly simple in the field basis:

\[
\boxed{\quad r^2=\frac{120001}{20184}+\frac{553ab}{756900},
\qquad s^2=\frac{120001}{20184}-\frac{553ab}{756900}.\quad} \tag{5}
\]

Both are positive by (1), and they are distinct because a,b and the displayed coefficient are positive. Their approximate values are 7.337671 and 4.553034; these decimals are not used in the proof.

## 4. The two full fans

At apex 0, the radius-r fan consists exactly of

\[
K_{\{1,2\},\{3,4\}}
\ \sqcup\
K_{\{5,6\},\{7,8\}},
\]

where each complete bipartite graph is K2,2, hence a four-cycle. The radius-s fan consists exactly of

\[
K_{\{1,2\},\{5,6\}}
\ \sqcup\
K_{\{3,4\},\{7,8\}}.
\]

Each has eight edges and degree two at every completion point. The two edge sets are disjoint. The equalities above produce all of these edges, independently of the signs of the completion parameters. General position gives the standard degree-two cap for a radius fan, so no extra edge can attach. The exact enumeration also verifies that these are the complete two color classes at the apex.

Thus both fans are saturated on the eight completion points. They are disconnected. Nothing here asserts a pair of full Hamilton cycles.

## 5. Every five-subset is bad

If a five-subset contains both points of one antipodal pair, retain any other two of its points. The two triangles obtained by using one or the other member of that pair have the same squared radius by (1), and they are distinct nondegenerate triangles.

If a five-subset contains no antipodal pair, it must consist of the apex and one point from each of the four completion magnitude classes. The first engineered equality in section 3 supplies two equal-radius triangles within it, using the two disjoint pairs of magnitude classes U1,U2 and U3,U4.

These two cases cover every five-subset. The JSON certificate additionally stores an actual triangle-pair witness for all 126 choices.

The exact full enumeration gives:

| Quantity | Value |
|---|---:|
| Points | 9 |
| Triangle squared-radius classes | 24 among 84 triangles |
| Equal-radius unordered triangle pairs | 192 |
| N4, N5, N6 | 84, 92, 16 |
| Four-sets with distinct face radii | 48 |
| Four-sets with one repeated face-radius pair | 72 |
| x=d22 | 6 |
| y=d4 | 0 |
| Maximum fan size over all apices and radii | 8 |
| Bad five-subsets | 126 of 126 |

The construction is not offered as a new best lower bound for the parent problem; the earlier reviewed GP10 packet already has more points. Its purpose is the specific saturated-fan rigidity test.

## 6. The exact dual obstruction

Translate the apex to the origin and put v_i=p_i−p_0 for the eight completion vectors. Associate the perpendicular-bisector line

\[
L_i=\{c:2c\cdot v_i=|v_i|^2\}.
\]

The circumcenter of the triangle {0,v_i,v_j} is L_i∩L_j, and its distance from the origin equals that triangle's circumradius. The two saturated fans therefore produce eight distinct pairwise intersections on |c|=r and eight on |c|=s, with two intersections of each ring on every line. The incidence graphs are the two disjoint-four-cycle systems above.

The lines are pairwise nonparallel, because parallel normals would make the apex and two completion points collinear. No three lines concur, because such a concurrency would be a common circumcenter for the apex and three completion points. Both are excluded by the proven general position.

The distance from the origin to L_i is |v_i|/2. Take the opposite completion points p(t) and p(−t), with t=sqrt(U1)>0, and the apex p(sqrt(6)). Their squared distances to the apex differ by

\[
|p(-t)-p(\sqrt6)|^2-|p(t)-p(\sqrt6)|^2
=4\left(\sqrt6\,t+\frac1{\sqrt6\,t}\right)>0.
\]

The corresponding lines consequently have different distances from the ring center. They cannot both be tangent to one origin-centered circle. Thus the eight lines do not have a common incircle concentric with the two intersection rings.

This is a precise counterexample to the proposed assertion that any two complete concentric intersection rings in a GP-derived line arrangement force a common **concentric** incircle. The calculation does not address an unrelated claim about some circle with a different center.

## 7. Consequence for the next proof decision

A proof of the remaining 37-point result cannot use that unrestricted disconnected-ring rigidity assertion, even after adding the all-five-sets-bad hypothesis. It must use additional size, density, cycle, or global-count information. The K=58 constraint x≤83 is an example of information absent from a generic rigidity statement; this construction has x=6 and has only eight completion points.

The >=13 dense-fan hypothesis, the 36-edge endpoint, and any Hamilton-cycle-specific route remain open. In particular, this packet supplies no construction or impossibility theorem at 37 points.

## 8. Reproduction and source boundary

Run:

```sh
python certify_gp9_two_saturated_fans.py
```

The standard-library script recomputes the degree-four field arithmetic, the quadratic identities, all 84 squared radii, all 126 exact general-position product exclusions, the complete fans, and every five-set witness. It compares the resulting data with GP9_TWO_SATURATED_FANS_CERTIFICATE.json. The positive-root intervals are obtained by integer square-root bounds, with every endpoint stored as a rational number.

The hyperbola method is a continuation of the earlier independently reviewed GP10 and four-cycle packets. Equations (1)–(4) and the coordinate definition above are self-contained; no external theorem beyond elementary Euclidean circle formulas is used. Previous frozen files are unchanged. An independent review, if supplied, is separate from these author outputs.
