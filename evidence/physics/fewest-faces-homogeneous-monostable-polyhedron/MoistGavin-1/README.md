# The minimum face count of a homogeneous monostable solid is 13 or 14

We prove **13 ≤ F_min ≤ 14**. The lower proof covers all 7,809 rooted tree patterns with four through twelve vertices by testing exactly twelve labels. These cover every combinatorial type, including both the triangular prism and the quadrilateral pyramid for five faces. The upper calculation checks the fourteen support planes from [Reshetov, Appendix A](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces). The existence of a homogeneous nondegenerate monostable solid with thirteen faces remains open.

The obstruction is a second-moment inequality on **every** plane through the center of mass. A section of a three-dimensional solid need not have the same centroid as the solid. We bound the imbalance by associating a different planar convex body with the solid. The program tests the inequality on carefully chosen sections. It also uses the rooted tree, cosine envelope and facet weight ideas of [drdedge, PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970). That earlier certificate excluded up to nine faces. We recheck all smaller sizes with the new method.

Run `python3 -I run.py` with Python 3.12. The program uses the standard library and needs no network. A rejected box test, invalid subdivision or unresolved profile prevents the verifier from reaching its interval output. Integer arithmetic certifies the decisions. Floating approximations only suggest parameters, rays and rational tangent points. All estimates based on these suggestions are checked with integer or rational arithmetic.

### A guide to the computation

The rooted tree counts for sizes four through twelve are 4, 9, 20, 48, 115, 286, 719, 1,842 and 4,766. Adding redundant inequalities reduces the verification to the 4,766 trees of size twelve. Of these, the first projection test rules out 1,319. The arm tests rule out another 3,329 and the path tests handle the remaining 118, with 605 profiles in 46 groups. The order of enumeration makes these counts disjoint. Functions whose names end in 11 are geometric tests retained from an earlier calculation. They apply to any number of labels meeting their hypotheses.

All code is plain Python. The large data literal at the end of the file is a Base85-encoded XZ archive of numerical choices, decoded with the standard library. Each record has a two-byte big-endian length. The dictionaries bind geometrical descriptors to record numbers starting at zero. The last record contains the path multipliers and tree instructions described below. The verifier reconstructs each partition and checks its inequalities.

## From support planes to a rooted tree

Translate the centroid to zero. Write the solid as the intersection of the half spaces $a_i\cdot x\le1$ of its distinct facets, and $K=\operatorname{conv}\{a_i\}$. The centroid is interior, so these normalizations exist. The perpendicular foot on face plane $i$ is $a_i/|a_i|^2$. Every unstable face in a nondegenerate counterexample must have a foot strictly beyond a different plane, say that of its parent $p$. Consequently

$$
a_i\cdot a_p > |a_i|^2.
$$

The parent has greater norm. Choosing any such parent for each unstable face gives a tree rooted at the unique stable face. Rescale so its normal $e$ has unit length. The counterexample has strict blocking throughout. When a local test relaxes the blocker inequalities to weak inequalities, distinct normals still decrease strictly in norm along each edge away from the root, by the equality case of Cauchy–Schwarz. The program certifies the short and long trees by different methods.

## Centroid restrictions on the polar

Let $s_i(x)=1-a_i\cdot x$. Each $s_i$ has volume mean one. Write $V$ for the volume. On facet $F_k$ put
$$
S_{ki}=\frac{1}{V|a_k|}\int_{F_k}s_i\,dA.
$$
Applying the divergence theorem to $s_i$ times a constant vector, then to $x s_i$, gives $\sum_k S_{ki}a_k=-a_i$ and $\sum_k S_{ki}=3$. In the second identity the term $-a_i\cdot x$ integrates to zero. Thus $-K/3\subseteq K$. We also use $S_{ki}/3\le 2/5$. For any direction $w$, if $A\ge B\ge C$ are the three largest upper estimates for the projections $w\cdot a_k$, and $L$ is a lower estimate for $\max_k(-w\cdot a_k)$, then

$$
6A+6B+3C\ge5L.
$$

Indeed choose the minimizing label $i$. The convex combination for $-a_i/3$ can put at most two fifths of its weight on each of the two largest values.

### Why twelve labels suffice

Suppose there are fewer than twelve faces. Keep the original solid and blocker tree. Adjoin leaves to its root until the tree has twelve vertices. Give each new label a different normal $t e$ with $0<t<1$, avoiding the finite list of original normals. Since $e\cdot x\le 1$ on the solid, each new inequality $t e\cdot x\le 1$ is strictly redundant. Each new label is strictly blocked by the root because $t>t^2$. The normals remain distinct and their norms strictly decrease along the edges. A label need not be a facet from this step onward.

The polar hull stays fixed since $0$ is interior and the segment from zero to $e$ belongs to the hull. All support values, central sections, moments and the centroid are unchanged. Convex representations of $-a_i/3$ can be extended with zero weights on the added labels. For an added normal, express it as a convex combination of the original normals in the hull and average their capped representations. This preserves the coefficient cap. Equivalently the three largest projection upper bounds can only increase, and the actual opposite support is unchanged. The facet integrals and the coefficient argument below concern only the original facets. All subsequent exclusions use only the support bounds, sections, or the labeled tree and its blocking inequalities. Consequently a smaller counterexample would also supply one of the twelve-label cases checked here.

### Why the coefficient cap holds

Here is a version of the argument in Appendix A of PR 224970. For nonnegative affine functions $h=s_k$, $f=s_i$ let $E$ denote volume expectation. By continuity of parallel slices at a facet,
$$
S_{ki}=\lim_{u\downarrow0}\frac{E[f\,1_{h<u}]}{u}.
$$
If it exceeded $6/5$, take $c$ strictly between them. For every sufficiently small $u$ let $g=f(1_{h<u}-cu)$, so $Eg>0$. Choose $N$ so large that $\|g\|_\infty/N<u$.

Apply the two-function [Kannan–Lovász–Simonovits localization lemma](https://www.renyi.hu/~miki/KannanLovSimIso.pdf) in dimension three to $g\pm N(h-1)$. In the interior these are lower semicontinuous, with positive integrals. Extend by zero outside, taking the lesser of zero and the interior lower limit on the boundary. The resulting compactly supported functions are lower semicontinuous, since on the boundary the new value is at most both one-sided lower limits. The lemma states that for two lower semicontinuous integrable functions on Euclidean space with positive integrals there is a segment and a nonnegative affine weight along it such that both integrals against the weight raised to dimension minus one are positive. Here the exponent is two. It crosses the interior. Trim the segment to the body, ignoring its two endpoints. In the resulting probability measure $E_*g>0$ and $|E_* h-1|<u$.

Parametrize in increasing order of $h$ on $[0,1]$. Its minimum $l$ is below $u$ and its maximum exceeds $1-u$. The density and its mean parameter have the form
$$
q(t)=3(1-t+rt)^2/(1+r+r^2),\qquad
m=\frac{1+2r+3r^2}{4(1+r+r^2)},\quad 0\le r\le\infty.
$$
Use the limiting density for the infinite endpoint. Since $h$ is affine, the initial interval where $h<u$ has length at most $um/(1-2u)$. Normalize $E_*f=1$, which is possible since $E_*g>0$. Both endpoint values of $f$ are bounded by four since $1/4\le m\le3/4$, and $f(0)\le 1/(1-m)$.

Uniformly over these densities and normalized affine functions, the product $q f$ has bounded derivative. Hence $E_* g>0$ implies
$$
c \le \frac{m q(0)}{1-m}+O(u)
=\frac{3(1+2r+3r^2)}{(1+r+r^2)(3+2r+r^2)}+O(u).
$$
The fraction is at most $6/5$. After clearing denominators the difference has numerator $3(1-3r^2+6r^3+2r^4)$, positive since $1-3r^2+6r^3$ has minimum $8/9$ on the nonnegative axis. Taking $u$ to zero is a contradiction.

## A section inequality

In linear coordinates $(x,y,t)$ write $Q=P\cap\{t=0\}$. We prove
$$
\int_Q (\max(0,-x))^2\,dx\,dy\le 8\int_Q(\max(0,x))^2\,dx\,dy.
$$
The coordinate $x$ can be any nonzero linear functional on the section. Only a common area factor changes with the choice of the other coordinate.

For $v=(x,t)$ let $H(v,y)$ be the maximum of all the normalized support forms of the solid. It is convex, positively homogeneous and comparable to Euclidean norm. Define
$$
R(v)=\left(\int_{\mathbb R} H(v,y)^{-4}\,dy\right)^{-1/3}
\quad(v\ne0),\qquad R(0)=0.
$$
This is a form of [Ball’s convex body construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC10756892/). Here is a direct proof. Scaling gives positive homogeneity. For $R(v)=R(w)=1$, match the cumulative probabilities of the two continuous positive densities $H(v,s)^{-4}$ and $H(w,s)^{-4}$ by an increasing map $T$. Differentiation gives $T'=(H(w,T)/H(v,s))^4$. If $a,b\ge0$ and $a+b=1$, convexity gives
$$
H(av+bw,as+bT(s))^4\le (a+bT'(s))H(v,s)^4.
$$
Integrating reciprocals with substitution $as+bT(s)$ proves $R(av+bw)\le1$ unless the vector is zero, when the inequality is immediate.

The planar convex body $L=\{R\le1\}$ has centroid zero. For unit $u$ on the circle use $(v,y)=(ru,rs)$, with volume element $r^2\,dr\,ds\,du$. The $v$-moment of the solid is $\int u R(u)^{-3}du/4$, which is three quarters of the first moment of $L$.

For any affine depth on $L$ with minimum zero and maximum $D$, the fraction having depth at least $qD$ is at least $(1-q)^2$ by contracting toward a maximizer. Thus its mean is at least $D/3$. Applying this to all support directions gives $-L/2\subseteq L$. The two radial lengths in any opposite directions therefore differ by a factor of at most two. In $Q$, the substitution $(x,y)=(\pm r,rs)$ makes the two integrals of squared height equal to $R(\pm(1,0))^{-3}/4$. Cubing the radial bound proves the inequality. The constant eight is attained for $-2\le x\le1$, $|y|\le1$, $|t|\le x+2$.

## Bounds on a chain of blockers

For unit direction $u$ and a path from a vertex $a$ to a descendant $b$ at distance $k-1$, multiplying the norm decreases and the final projection gives
$$
u\cdot b\le |a| T_k(u\cdot a/|a|),\qquad
T_k(t)=\cos(\arccos(t)/k)^k
$$
for $k\ge2$. When the left side is positive all angles are acute and sum to at least the angle of $a$ to $u$. Apply concavity of log cosine and its monotonicity. A nonpositive left side already suffices. Use $T_1(t)=\max(0,t)$ for a point itself. The same product without a final projection bounds a descendant's norm from its angle to an ancestor $k$ edges away. The bound is nondecreasing in $k$ since extra zero angles are allowed.

For $k\ge2$ the increasing function $T_k$ is concave. Write $w=\cos(\arccos(t)/k)$ and $C_k(w)=\cos(k\arccos(w))$. Then $T'_k(t)=kw^{k-1}/C'_k(w)$. The roots of $C'_k$ are $\cos(j\pi/k)$ for $1\le j<k$. Pairing opposite roots shows $C'_k(w)/w^{k-1}$ is a positive constant times a product of factors $1-c^2/w^2$ over the positive roots $c$. On $w>\cos(\pi/k)$ this is nondecreasing. Thus rational tangents give certified upper bounds. Their slopes and intercepts are nonnegative. In particular the perspective $rT_k(u/r)$ is nondecreasing in both $u$ and $r$ where $r>0, |u|\le r$.

## Two selected subtrees

The program checks the two-anchor subdivision data before using any descriptor to classify a tree. Each key $(m,j,M,J,e_*,b)$ describes two anchors. For $b=0$ choose two distinct depth-two anchors. For $b=1$ they must share a parent. For $b=2$ the first anchor is at depth three with the second as its parent. Assign the first anchor and all its descendants to the first group. The second group comprises the second anchor and its remaining descendants. Outside these groups and the two anchor parents the maximum depth must be at most $e_*$. Maximum depths within the groups are $m,j$ measured from the root. A multiplicity code of zero allows at most one label per depth. Code three permits arbitrary multiplicity. A code one or two permits that many labels at maximum depth with unrestricted shallower multiplicity.

### Directions and radii

Use coordinates $(z,x,y)$ with unit root $(1,0,0)$. Rotate or reflect so the unit directions of the two anchors have coordinates
$$
b_1=(\cos\theta,\sin\theta\cos q,\sin\theta\sin q),
\qquad b_2=(\cos\theta',-\sin\theta'\cos q,\sin\theta'\sin q).
$$
Their horizontal projections make angle $\pi-2q$ with $0\le q\le\pi/2$. Assign any azimuth to a zero horizontal projection.

For a depth-two anchor $r b_1$, its parent is $(e+v)/2$ with $|v|\le1$ by the root blocker inequality. Its radius satisfies $2r\le\cos\theta+v\cdot b_1$, so write $2r=\cos\theta+\cos\delta$ with $0\le\delta<\pi-\theta$. This gives $v\cdot b_1\ge\cos\delta$. The same reasoning applies to the other anchor. Five scalar intervals for $\theta,\theta',\delta,\delta',q$ therefore cover all configurations.

For a probe $w$ of length $R$ put $f=w\cdot b_1$. On the allowed spherical cap for $v$, the maximum of $w\cdot v$ equals the maximum over $0\le a\le\delta$ of
$$
f\cos a+\sqrt{R^2-f^2}\sin a.
$$
For the minimum use a minus sign and minimize. These extrema also work for the cut unit ball since a maximizing or minimizing point can be taken on the sphere. They are nondecreasing in $f$ and widening $R$ at fixed $f$ widens the bounds. This gives the parent estimates in `Arm.bounds`. A positive lower bound on the anchor projection $rf$ uses the worst horizontal component and largest $\delta$, then the two endpoints of $\theta$. On the region of positive radius, both positive factors are log concave. The directional factor is a sine and cosine combination with second derivative equal to its negative. For the other factor $(\log(\cos\theta+c))''=-(1+c\cos\theta)/(\cos\theta+c)^2\le0$ for $|c|\le1$. Thus the minimum of their product is at an endpoint. If the lower radius may reach zero, the lower projection used is zero. A zero placeholder for a lower estimate is only used to omit a test that needs a positive number.

When the parent is shared, a unit $v$ satisfying both cap inequalities exists. The affine space fixing the two inner products with the original $v$ intersects the unit ball and has dimension at least one. Hence it reaches the sphere. The angle between anchors is at most $\delta+\delta'$. For a cap sum less than $\pi$, `overlap` compares the cosine of its largest possible value to an upper bound on
$$
\cos\theta\cos\theta'-\cos(2q)\sin\theta\sin\theta'.
$$
The code first maximizes $-\cos(2q)$, bounds $\sin\theta'$ in the appropriate direction, and tests both bounds for $\cos\theta'$ in a maximization over $\theta$.

For a depth-three first anchor, its $\delta$ interval instead encodes an independent radius $r\in[0,1]$. The other anchor is its parent. Thus the first radius is bounded by the product of the second radius and the cosine of the angle between anchors. Nonpositive cosine is impossible. The direct $T_3$ bound on the norm from the root also applies. These give `limit` and the bounds used by `Third`.

### Support and section tests

Each subtree supplies upper projections for its parent, its deepest label and its next two deepest labels. For depth $n$ descended from depth two the envelope uses $T_{n-1}$. From depth three use $T_{n-2}$. Unassigned labels use the unrestricted depth bound from the root. For the capped comparison we keep enough copies to bound the three largest projections, repeating a depth estimate when multiplicity permits. Unused slots may overestimate these maxima. The same parent may be counted twice. A missing parent slot in `Third` has zero because the actual parent belongs to the second group. In `support11` the probes have first component $-1$. The root cannot improve the largest three estimates used. A lower estimate in the opposite direction uses the root and the negatives of upper estimates on parent projections.

The section tests use the plane $y=(d/16)z$ and height $H=z+(t/16)x$. In $(H,x)$ coordinates use the rays through $(n-|i|,i)$ for integers $-n\le i\le n$ and their negatives. Consecutive determinants equal $n$. Some probes first align the horizontal axis with the first anchor or opposite the second anchor, including probes with $d=0$. Then one arm uses azimuth zero, the other $2q$, with the signs specified above.

The endpoint of the section along ray $w$ is $w/\max_i(w\cdot a_i)$. For successive rays of heights $u,v$ and positive supports $a,b$ the triangle from zero contributes to the squared height integral
$$
\frac{n}{12}\frac{(ub)^2+ubva+(va)^2}{(ab)^3}.
$$
On the negative side upper support bounds give an inner triangle by convexity. On the positive side use one known linear form with positive lower bounds at both ends. That form remains a lower bound for the support over the whole sector by linearity, giving an outer triangle. Take the best such choice in each sector. Besides the known normals the forms can use their negatives divided by three, which belong to $K$. If no such estimate is available, the section test cannot reject the box. The inequality proved above excludes the box when the negative lower sum exceeds eight times the positive upper sum.

### An improvement when only one label can attain the extreme

Write $H_i$ for the negative support upper estimate at ray $w_i$, and $E_i$ for the estimate without a single deepest label $p$. Wherever $E_i<H_i$ the true support is at most $\max(E_i,p\cdot w_i)$. For each subtree with repeated deepest labels the corresponding improvement is zero. With no label at the deepest allowed level one may use a dummy zero vector in its place.

The function `improve` needs only the interval between the first and last indices with $E_i<H_i$. For at least two such indices, one may move the projected $p$ to increase all interior products while leaving the two horizontal ray products unchanged, until some upper estimate $H_i$ in this interval binds. The interval contains at least one interior ray unless it is a singleton, in which case no gain is used. At a binding index $i$ express $w_j$ using $w_i$ and the adjacent ray $w_k$ toward $j$. The coefficient on $w_k$ is nonnegative. This gives an upper bound on $p\cdot w_j$ via the exact value at $i$ and the estimate at $k$. Combine with $E_j$ and $H_j$. The program takes the minimum gain over possible binding indices. Gains computed independently for the two groups add since their strict improvement sets are disjoint. Each triangle term is a sum of products of nonnegative powers of the reciprocal supports with nonnegative coefficients. Cross terms of simultaneous gains are nonnegative.

### How to check the subdivision

The arm records are written in preorder. In the regular subdivisions used by `replay11`, `replay12`, `replay47` and `replay74`, zero means to bisect a weighted widest interval at the integer midpoint, taking the lowest index on ties. The weights are $(20,20,10,10,14)$ except in `replay74`, where they are $(18,18,30,13,8)$. Function `decision` reconstructs the axis. Other arm records store bisection axes zero to four directly. Both closed children must be checked. In `replay8` and `fringe`, codes 160 to 164 specify the axis for a split at the following two-byte little-endian interior pivot. Other codes from five upwards select a support or section test to recompute. All entries must be consumed. Infeasible radius intervals and incompatible shared parents are discarded directly. Equal descriptors allow interchange of the two anchors, so one can omit boxes strictly in reverse polar angle order.

The angle index $i$ from 0 to $P=4096$ means $2\arctan(i/P)$, with reflection about $\pi/2$ for indices up to $2P$. Thus all endpoint sines and cosines are rational and two angles sum to at least $\pi$ exactly when the indices sum to at least $2P$. The alternate radius coordinate for depth three is $i/(2P)$.

All support bounds use units of $1/S$ for $S=2^{24}$. The minimum of $z\cos a+x\sin a$ uses the endpoints and a possible change of derivative from negative to positive. For the latter use the negative Euclidean norm rounded down. Negation gives the upper bound. Square roots in the cap bounds round upward. A floating estimate in `tangent` proposes a rational $w$ of denominator 1024. Exact positivity of $C'_h(w)$ for $2\le h\le k$ shows $w>\cos(\pi/k)$ by induction on $k$, since all roots but the largest are below the preceding threshold. The derivative and intercept of the tangent are evaluated rationally. Rounding the slope down and adding two units to the truncated intercept covers both errors because the argument is between $-1$ and $1$.

For the projection from a depth-two anchor, `top` bounds $UV/2$ with $U=\cos\theta+\cos\delta$ and $V$ the upper tangent to $RT_k(f/R)$. Besides multiplying independent upper bounds it uses $UV\le(\beta U+V)^2/(4\beta)$ for a chosen $\beta>0$. The linear combination is maximized jointly over $\theta$. For $k=1$ a nonpositive possible projection can always be replaced by zero for the maximum test. In the triangle sums the common factor cancels. Integer division rounds down, an added unit gives an upper bound, and subtracting a unit from a difference of floors is conservative.

### Additional arm tests

The routine `verify11` checks two sets of certificates. All of the sector and barycentric inequalities, angular parametrizations and rounding conventions above still apply. In these tests an aligned horizontal frame may use a nonzero value of $d$. In the first alignment the horizontal directions become $(1,0)$ and $(-\cos(2q),\sin(2q))$, by rotating the coordinates through $q$. The other alignment gives $(\cos(2q),\sin(2q))$ and $(-1,0)$. Each section uses $y=(d/16)z$ in the chosen frame, a plane through the centroid for every alignment and every $d$.

A test may allow extra polar vertices, outside the rooted tree being examined, with the following common upper bound on their projections along $w=(z,x,y)$. Put $r=\sqrt{x^2+y^2}$ and set
$$
D(w)=\max(0,\max(z,3z/2)+2r).
$$
For a residual parameter $e<0$ the ordinary bound on all unassigned labels of depth at most $-1-e$ is increased to its maximum with $D$. This accounts for any number of extra vertices satisfying the bound. The barycentric test uses three copies. The extra vertices need supply no linear *lower* bound. Positive $e$ and zero have the old meaning, with no extra vertices. The function `suffix11` rounds $r$ upward by deriving it from the upper bound on $|w|$ and the exact axial coordinate.

#### One anchor

In `SINGLE11`, each key $(m,j,k,e,t)$ uses one anchor of multiplicity type $k$ with all descendants of depth at most $m$, and assigns unrestricted depth at most $j$ to everything outside its subtree. `Residual11` supplies three copies of the free depth-$j$ bound, plus a zero placeholder. The negative $e$ option allows the same extra vertices as above. In `replay_single11` the horizontal frame is aligned with the anchor and $d=0$. The direction code selects a barycentric test, or just a tilt and subdivision count for a section test. Only two of the five interval coordinates are needed. In the first part they are the polar angle $\theta_2$ of the depth-two anchor and its cap parameter $\delta$. This part covers $\theta_2$ at least the angle indexed by $t$.

* The first two certificates with $t=0$ cover all depth-two anchors. If the maximum depth is at most six, let the long paths be the paths to labels deeper than three. When these paths have a common depth-two vertex, one certificate works if all depths are at most five, and the other works if at most one vertex has depth six.
* For maximum depth six with arbitrary multiplicity and a common depth-three vertex on all long paths, take $t=768$. The depth-two part covers $\theta_2\ge a=2\arctan(3/16)$. For $\theta_2\le a$ the second part uses the common depth-three anchor. The coordinates are now its angle $\theta_3$ and radius $\rho$, with radius index $i$ representing $i/(2P)$. As before, $\rho\le T_3(\cos\theta_3)$. For $\theta_3>a$, the angle between the second and third vectors is at least $\theta_3-a$. Blocking and the second norm at most one then give $\rho\le\cos(\theta_3-a)$. A negative upper bound is impossible. The code also uses this cosine bound when the entire interval is above $a$, maximizing the linear form with coefficients $\cos a,\sin a$. Both ancestors may be included in the free depth-three bound.
* The certificate $(8,2,3,2,2048)$ concerns only the range $\theta_2\ge 2\arctan(1/2)$, or $\cos\theta_2\le 3/5$. It rules out a depth-two anchor with arbitrary multiplicities through depth eight and residual depth at most two. Its use below is before any change of root.

The two-anchor set `DATA11` uses the preceding pair tests with the expanded direction list and the signed residual convention above. The other entries of the descriptors are unchanged. Negative residuals may be used even if there are no extra vertices.

#### Changing the root

The classifier `covered11` tries the original tree and up to two successive deletions of a root with a unique child. After a deletion it uses only tests permitting extra vertices and having depth bound six, measured from the new root. The deleted vertices must be justified by the bound $D$. All tests apply to the original polar body. There is no assumption that deleting a label would preserve the centroid. Normalize the new root $c$ to unit length by common scaling, and take it as the axial direction. Every remaining vertex is a descendant of $c$ or $c$ itself.

For one deletion let $b$ be the old root. Its axial component is $b_z>1$ by blocking. The direction $-c$ has maximum projection at most $T_7(-1)$ from descendants, with negative projections of $b,c$. Since $-b/3$ belongs to the polar body,
$$
 b_z\le3T_7(-1)\le 3/2.
$$
If the transverse part of $b$ is nonzero, write its direction as $u$. In the direction $-c-u$ the projections of $b,c$ are again negative, so
$$
 b_z+|b_\perp|\le 3\sqrt{2}T_7(-1/\sqrt{2})\le3.
$$
Thus $|b_\perp|\le2$, giving the bound $D$.

For two deletions the original tree has a single initial path $b,p,c$ and depth at most eight. Apply the depth-eight certificate above in the original coordinates. Consequently $b_z\ge 3|b|/5$ in the new coordinates, and $p_z>1$. The direction $-c$ gives $b_z,p_z\le3/2$ as before. In the direction $-b/|b|$ both $b$ and $p$ have negative projection by blocking. Hence
$$
 |b|\le3T_7(-3/5)\le\sqrt{5}.
$$
All three numerical bounds on $T_7$ are checked by the same rational tangents as before. Now $|p|<|b|$ implies $|p_\perp|\le2$, and $|b_\perp|\le4|b|/5\le2$. If $b_z\ge1$ both vertices satisfy $D$ immediately. If $b_z<1$ then $|b_\perp|\le(4/3)b_z$, so $b\cdot w\le b_z(z+2r)\le\max(0,z+2r)$. This proves the required bound also in that case.

## The remaining rooted trees

The verifier `verify_paths12` uses the preceding arm tests, the opposite barycentric bound with coefficient cap $2/5$, and the ratio 8 for second moments on central plane sections. Its additional test localizes the ancestors of a marked label by a quadratic form along the blocker path. The tree setup and opposite barycenter criterion follow drdedge's nine-face certificate, [PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970).

Write $e=a_0$ for the unit root. For the proof write
$$
T_k(t)=\cos(\arccos(t)/k)^k\quad(k\ge2),\qquad T_1(t)=\max(0,t).
$$
On a path starting at $a$ and ending $h$ edges later at $b$,
$$
w\cdot b\le |w|\,|a|\, T_{h+1}(\hat a\cdot\hat w).
$$
Here hats denote unit directions. This is the cosine-product bound used for the arms. The $T_k$ are nondecreasing in $k$, by inserting a zero turning angle. With the terminal projection omitted, $|b|\le |a| T_h(\hat a\cdot\hat b)$ for $h\ge1$. Thus in direction $-e$, a depth-$d$ vertex has projection at most $T_{d+1}(-1)$. The opposite barycenter criterion gives two tests.

* For the largest three depth bounds $A\ge B\ge C$ on nonroot vertices, $6A+6B+3C\ge5$. This is `initial`.
* Some vertex, called the mark, has $-e\cdot a\ge1/3$. Its depth is at least four. All its ancestors have length at least $1/3$.

From the one-vertex tree through size twelve, `trees` forms all rooted trees by placing a multiset of smaller trees under a root. It orders the children by size and, at equal size, lexicographically. For each tree assigned to a path check try each possible mark. Write $z_i=e\cdot a_i$ on the path to the mark, using subscripts for depths along this path. In mode zero choose the root-coordinate cutoffs $c_i$ given in `collect12`. Modes one and two replace some coordinates by angles as detailed below. The first label after the root has $z_1\ge |a_1|^2\ge1/9>c_1=\lfloor S/10\rfloor/S$. The mark has negative root coordinate. There must be a first depth $k\ge2$ where $z_k\le c_k$. If fewer thresholds than path vertices are specified, the last threshold equals 1. Hence the tests only need to consider the listed depths. Prior vertices have $z_i\ge c_i$. Thresholds are arbitrary choices for the cover and need no optimality property.

Fix an anchor $b=a_k$ at this crossing. For each vertex, `lab` records a pair $(i,j)$ where $a_i$ is its last common ancestor with $b$, and $j$ counts edges from $a_i$ to the vertex. Retain the entire multiset of pairs. The tests only use this multiset, the chosen cutoffs, and the maximum distance to a possible mark. Thus `collect12` groups cases with identical profiles. For a group it takes the largest marked depth since this only enters the necessary reach test through a $T_k$ that increases with $k$.

### Bounds along a path

Fix $k$ and write $b=r(\cos\theta,\sin\theta,0)$ in a meridional coordinate system with $e=(1,0,0)$. When $b$ is parallel to $e$, use any such meridian. One box bounds $\theta\in[0,\pi]$ and $r\in[1/3,1]$. A box can be discarded if $r>T_k(\cos\theta)$ throughout, or if $3rT_{d-k+1}(-\cos\theta)<1$ throughout for marked depth $d$.

A bound using the fixed endpoints can enclose the internal vertices in balls. Take $0<q\le1$ and form $d_0=0,d_1=1,d_{i+1}=2qd_i-d_{i-1}$, requiring $d_1,\ldots,d_k>0$. Set $y_i=q^{-i}a_i$. The blocker inequalities imply
$$
\sum_{i=1}^k(y_{i-1}\cdot y_i-q|y_i|^2)\ge0 .
$$
For fixed endpoints, the negative quadratic term on the $k-1$ interior variables has tridiagonal matrix $T$ with diagonal $q$ and neighbors $-1/2$ in every coordinate. Its leading determinant of size $m$ is $d_{m+1}/2^m$, by expansion along the last row, so $T$ is positive definite. Cofactors give $(T^{-1})_{ii}=2d_i d_{k-i}/d_k$. The critical equations give the maximizing points $\bar y_i=(d_{k-i} e+d_i y_k)/d_k$. Substitution gives the maximum
$$
V=\frac{d_{k-1}+2e\cdot y_k-d_{k+1}|y_k|^2}{2d_k}.
$$
By completing the square, the deviations from the maximizing points have total $T$-energy at most $V$. Cauchy–Schwarz in this quadratic form gives
$$
|a_i-q^i\bar y_i|^2\le q^{2i} V\,2d_i d_{k-i}/d_k.
$$
Each choice of $q$ supplies a necessary ball. `Bounds` bounds $|a_i|$ and projections onto probes $w=(z,x,0)$ from these balls, sometimes keeping just a subset. For a tag $(i,j)$ with $j>0$, it bounds projection by applying the cosine-product bound from $a_i$ and independently from the root. When estimating a maximum, `shorten` may omit a tag $(i,j)$ if another $(i',j')$ satisfies $i'\le i$, $j'>0$, $i'+j'\ge i+j$. The latter bound applies to every descendant of $a_{i'}$ through $j'$ edges by monotonicity. The capped barycentric test always keeps multiplicities.

### Using the first crossing

Let $a=a_i=(u,v,\ldots)$ be $h=k-i\ge1$ edges before $b$ and let $M$ be an upper bound on $|a|$. The tangent bound at $1$ gives
$$
a\cdot\hat b\ \ge\ h|b|-(h-1)M.
$$
For $h=1$ this is the blocker inequality. For $h\ge2$ use $T_h(t)\le(h-1+t)/h$. For any $w=(z,x,0)$ with $x\ge0$,
$$
(w\cdot a)\sin\theta\ \ge\
(z\sin\theta-x\cos\theta)u+x\left(hr-(h-1)M\right).
$$
Bound the right side below by minimizing the angular factor and using $u\in[c_i,M]$. Divide a positive lower bound by the upper sine, or a nonpositive one by the positive lower sine when available (either sine gives zero if the numerator is zero). When the sine lower bound vanishes, omit the test for nonpositive numerators, except for a zero numerator with $x=0$. In that exceptional case the zero lower bound is valid since $z\ge0$: if $z<0$ the nontrivial angular interval contains an angle with positive sine, producing a strictly negative numerator bound. For the division with positive numerator the true sine is necessarily positive by the displayed inequality. For negative $x$ apply this argument to $-w$. Function `Crossing.chain` intersects these bounds with the ball estimates and $|v|\le\min(M,\sqrt{1-c_i^2})$.

For $(i,j)$ with $0<i<k$ and $j>0$, `off` also applies the cosine-product bound from $a_i$ using a partition of its possible polar angles in $[0,\pi/2]$. For each closed interval, an upper bound $C$ on its cosine gives $|a_i|\le T_i(C)$. Omit the interval if $C\,T_i(C)<c_i$. Bound $w\cdot\hat a_i$ above by maximizing $z\cos\alpha+|x|\sin\alpha$ on the interval. Take the greatest remaining upper bound. This permits all azimuths. Assigning 0 if no interval remains is safe because that case is impossible.

### Direction and section tests

For direction $w$ let $M(w)=\max_i w\cdot a_i$. The possible lower bounds on $M(w)$ come from root and path vertices, and also their negatives divided by three since $-K/3\subseteq K$. `captest` takes the three largest upper bounds $A,B,C$ on projections in direction $w$ and a lower bound $L$ on $M(-w)$. It requires $6A+6B+3C\ge5L$.

Function `tailcap` takes the direction $-\hat b$ and divides the support values by $r$. This gives $T_{j+1}(-1)$ as an upper bound for a tag $(k,j)$. For earlier $i$, use the tangent bound just proved to bound $-\hat b\cdot a_i$ (for $i=0$ use $-\cos\theta$), followed by the $j$-step bound, and independently the full path from $e$. These nonnegative upper bounds can be divided by the lower radius. The opposite support divided by $r$ is at least $\max(1,\cos\theta/r)$.

For the section test take $H=z+tx/16$. Probe the rays through $(16(n-|i|)-ti,16i)$ for $-n\le i\le n$, and their negatives. Consecutive determinants all equal $256n$. For one consecutive pair write $u,v$ for the nonnegative heights $|H|$ on the unscaled probes and $a,b$ for positive supports. As in the arm proof, omitting the common determinant divided by 12, the triangle contributes
$$
\frac{(ub)^2+(ub)(va)+(va)^2}{(ab)^3}.
$$
On the positive side, apply the same linear support lower bound at both endpoints of the sector to obtain an outer triangle, and take the best such bound per sector. If none works, skip this test. On the negative side, separate upper bounds on the two supports yield an inner triangle by convexity. A lower negative sum exceeding eight times the upper positive sum excludes the box.

The strengthened section test for the path argument appears below under “Two exposed labels on the negative side”.

The recursive test starts with the whole angle and radius range, bisecting into both closed children whenever some profiles remain. It stops successfully only after all profiles are excluded. Compressed bytes specify which direction and moment tests to try at nontrivial nodes in preorder. Every enabled test is re-evaluated with exact bounds. Missing instructions, unused instructions, and unresolved profiles raise exceptions.

### Integer rounding

All decisions in `verify_paths12` use integers or rational numbers. The scale is $S=2^{22}$. Angles use the same rational half-angle parametrization as the arm proof. The extrema of $z\cos\theta+x\sin\theta$ are bounded using the endpoints, with the negative full norm rounded down if the derivative switches from negative to positive, and negation for the upper bound. Each cosine-product tangent is evaluated at $q=j/512$ with the above positivity check on $d_i$. The Chebyshev cosine value is $d_{k+1}-qd_k$ and the slope is $q^{k-1}/d_k$. Slopes and intercepts are nonnegative. Flooring the scaled slope and increasing the floored scaled intercept by two covers both errors for inputs in $[-1,1]$. Thus `upper` can use independent upper bounds on norm product and dot product, clipping the latter to the allowed interval. The first argument $k=1$ uses the positive part directly.

For the ball estimate, let
$$
D=d_{k-1}+(2/q^k)\,r\cos\theta-(d_{k+1}/q^{2k})r^2.
$$
`green` floors the three coefficients in units of $1/S$. The angular upper cosine replaces $\cos\theta$ in the linear term, rounding the product upward. The scaled quadratic maximum is attained at an endpoint or an interior stationary point checked exactly. Each coefficient error costs at most one unit as $0\le r\le1$ and the upper cosine is at most $1+1/S$. The latter excess, if present, only increases the unrounded linear term. The added seven units cover all three errors and the final floor. The nonnegative multiplier $q^{2i}d_i d_{k-i}/d_k^2$ of $D$ in the squared radius rounds upward. The two coefficients expressing the center as $Ae+Bb$ round down, moving the center by at most $2/S$. Adding four units to the floored square root covers that displacement and the root rounding. `rmax` uses $|Ae+Bb|^2=A^2+2AB\,e\cdot b+B^2r^2$ rounded upward, then adds the enlarged radius. Lower projections round down and upper projections round up. Finally `value` floors $S^2$ times the triangle expression for unscaled supports, implemented by multiplying by $S^6$ with scaled supports. Adding one gives an upper bound.

### Angle cuts along longer paths

The functions `verify12` and `verify_cut12` use the same moment and barycentric tests. The following describes the geometry of their additional subdivisions. An angle specified by an integer index $u$ means the one given by `point(u)`, in particular $2\arctan(u/4096)$ for $0\le u\le4096$. All thresholds below are in these indices.

If a marked path has normals $a_i$, let $\theta_i$ be the polar angle of $a_i$ about its unit root. We can use $a_k$ instead of the usual depth-two anchor. Its depth-$m$ descendants including the anchor itself have the bound
$$
 |a_k|\, |w|\, T_{m-k+1}(\hat a_k\cdot\hat w).
$$
As a result, the `Third` class with length parameter $m-k+3$ works at any of the depths used below. The ancestral vertices are included separately in the residual bound. For $k=1$ the radius is at most $\cos\theta_1$. For $k\ge3$ it is at most $T_k(\cos\theta_k)$. At $k=2$ we continue to use the original cap parametrization.

Suppose also $\theta_{k-1}\le a$, with $a<\pi/2$. For $\theta_k>a$ we have $|a_k|\le\cos(\theta_k-a)$ by blocking. For $\theta_k\ge2a$ and $k\ge3$ we use the stronger
$$
 |a_k|\le \cos(a/(k-1))^{k-1}\cos(\theta_k-a).
$$
Indeed, writing $u=\theta_{k-1}\in[0,a]$, the angular decrease through the first $k-1$ steps gives the same expression with $u$ in place of $a$. On the interval where the last cosine is positive the logarithmic derivative is $-\tan(u/(k-1))+\tan(\theta_k-u)$, nonnegative since $\theta_k\ge k a/(k-1)$. No feasible configuration can have that cosine nonpositive. The routine `limit12` implements these bounds, using the stronger one only if the box is entirely in the indicated range. A negative projection upper bound leads to exclusion of positive radii. As usual, every angular tangency is evaluated by rational bounds.

#### Pair and path certificates

For ordinary pair tests with residual depth $e\ge0$, `PAIR12` uses the earlier descriptors. In the $e=4$ test the residual vertices must include at most one vertex of depth four, and at most two of depth at least three. Hence the top three upper estimates for residual labels can use depths $4,3,2$. In the split $6,4$ test, the first subtree starts at depth two and all its deeper labels must have one common depth-three ancestor. The two records divide at $\theta_2=768$. In the low-angle record the first anchor changes to that depth-three label, so its original first two ancestors are included in the free depth-two bound. Each pair of equal arm descriptors has the original ordering symmetry.

The keys in `GAP12` are $(m,k,M,t,u,L,e)$. The selected path anchor is at depth $k$, has angle at least $t$, and if $k\ge3$ its immediate predecessor has angle at most $u$. Within its subtree the maximum depth is $m$ with multiplicity code $M$. When $M=0$, it suffices that there be at most one vertex of depth $m$ and at most one of depth $m-1$. All others then use depth $m-2$ or less, so the top three estimates still work. The test aligns the meridian with the anchor and applies the specified direction or tilt in that frame. The ordinary remaining labels are covered by the list $L$, while a negative $e$ supplies an additional bound for deleted labels explained below.

Each group $(i,d,w,s)$ in $L$ bounds labels of depth at most $d$, with at most $s$ labels at depth $d$ if $s<3$. With $i=0$ it uses the usual free depth bound. Otherwise all these labels descend from the path vertex at depth $i$ with polar angle at most $w$. In any probe direction $v$ this ancestor's unit direction has dot product at most
$$
 f=\max_{0\le\theta\le w}\bigl(v_z\cos\theta+|v_\perp|\sin\theta\bigr)
$$
and its length is at most one. Thus the directional estimate can be reduced to $|v|T_{d-i+1}(f/|v|)$ if smaller. For $d=i$ this uses the nonnegative part. The same rules apply to positions assigned depth $d-1$. The top three bounds from all groups are sorted together. For the improvement step, all groups after the first allow arbitrary multiplicity, so an improvement from deleting one position can occur only if the first group has a single possible deepest vertex and its estimate strictly exceeds all the others. It is the same label on every affected ray.

In `walk12` take a path of depth seven. Write $X_i$ for the depth multiset of labels outside the subtree rooted at the path's $i$th vertex, counting its ancestors as outside. The test requires $\max X_4\le5$ and one of the following alternatives.

1. $\max X_2,\max X_3\le3$ with at most one three in $X_2$.
2. $\max X_3\le3$ with at most two threes in $X_3$. Depths six and seven have at most one label each in the whole tree.
3. $\max X_2\le2$, $\max X_3\le4$ with at most two fours in $X_3$. Depths six and seven have at most one label each in the whole tree.

Take $b=1088$ for the first two alternatives and $b=896$ for the third. First use the anchor at depth two if its angle is at least $b$. Otherwise use depth three if its angle is at least $768$. Otherwise use depth four. In the second step of alternative 1 every additional depth-three label outside the new subtree descends from the previous depth-two anchor and can use its angle bound. The same holds for depth-four labels in the second step of alternative 3. In the last step any outside depth-four or depth-five label comes from the depth-two or depth-three anchor. The three groups allow arbitrary depth three, depth four from the depth-two anchor at angle at most $1088$, and depth five from the depth-three anchor at angle at most $768$. These groups cover all the stated cases.

#### Bounds on deleted ancestors and their other children

As before, no vertex is actually removed from the convex body. Normalize the new root $c$ to unit length and use it as the axial direction. Write $E$ for the original root after rescaling. With two steps denote the intermediate label by $p$. In both cases the earlier polar angles are measured against $E$. If the angle between $E,c$ is bounded by $a$, then
$$
 |E|\le E_z\sec a,\qquad |E_\perp|\le E_z\tan a.
$$
Let $h$ be the maximum permitted depth below $c$. Other than the old ancestors we allow direct children of $E$, and in some two-step cases also direct children of $p$. These have depth at most two in the original tree, hence projection at most $|E| T_3(-1)=|E|/8$ in direction $-\hat E$. The old ancestors have nonpositive projection there by blocking. The projection of $-E/3$ is larger than the bound for these side labels, so
$$
 |E|\le 3T_{h+1}(-\cos a).
$$
Similarly in direction $-c$, any such side label with parent $b$ has projection at most $(|b|-b_z)/2$. Here $|b|\le|E|$, $E_z\ge\cos a$ since $|E|\ge1$, and $p_z>1$ when present. With one step $E_z>1$.

The code `facts12` uses the following angle and numerical bounds, with all displayed terminating decimals exact. A dash signifies no side labels.

| Steps | $h$ | angle cutoff $a$ | $|E|$ preliminary | $\sec a$ | $\tan a$ | side parents |
|---|---|---|---|---|---|---|
| 1 | 5 | 1088 | 1.66 | 1.153 | .580 | $E$ |
| 1 | 6 | 1472 | 1.94 | 1.297 | .826 | – |
| 1 | 6 | 1184 | 1.85 | 1.184 | .632 | $E$ |
| 2 | 4 | 768 | 1.34 | 1.073 | .390 | $E,p$ |
| 2 | 5 | 1088 | 1.66 | 1.153 | .580 | $E,p$ |

The preliminary bounds put every allowed side label's projection in direction $-c$ below $T_{h+1}(-1)$, or below the rational upper estimate for it. Thus the projection of every old ancestor on $c$ is at most three times that estimate. For $h=5$ and $6$ we get $1.27$ and $1.45$ respectively. For $h=4$ we only need the case of at most two labels at depth four. Side labels have projection below $1/4$ in direction $-c$. The three largest projections are consequently bounded by two depth-four estimates and a depth-three estimate. Their capped average is below $1/3$, impossible. The high-angle alternative for this case uses a depth-two anchor under depth limit six, with all other labels at most depth two.

For a probe $(z,x,y)$ set $g=\sqrt{x^2+y^2}$ and $r=\sqrt{z^2+g^2}$. The negative parameters in `suffixX` implement the following bounds.

* Parameters $-1,-2$ concern only the deleted root $E$ with one step. For $h=5,6$, respectively, the bounds are $D=\max(z,1.27z)+.74g$ and $D=\max(z,1.45z)+1.20g$. These apply to the pairs of simple arms $5+5$ and $6+4$ at $c$. Parameter $-3$ also allows side children of $E$ for $5+4$ when $h=5$. Their parent has norm at most $1.27\cdot1.153<1.47$, giving the extra upper bound $(1.47r+D)/2$ by the blocker ball. The high-angle tests at the original depth-one anchor use depth limits six and seven, with at most depth one outside.
* Parameter $-4$ applies to two steps with $h=5$ and side children only of $E$. Here $|E|\le1.47$ and $|p_\perp|\le\sqrt{1.47^2-1}<1.09$. Both deleted ancestors are bounded by $\max(0,\max(z,1.27z)+1.09g)$, using $|E_\perp|\le.580 E_z$ if $E_z<1$. For a side child the blocker ball gives the sharper bound $1.27(1.153r+z+.580g)/2$ by factoring out $E_z$. This also dominates the free depth-one estimate $(r+z)/2$ for any additional child of $c$. The pair tests use maximum depths five and three with any multiplicities, or simple arms five and four. The original high-angle test uses the depth-two anchor with depth limit seven, allowing at most depth three and at most one third-level vertex outside.
* Parameter $-5$ allows side children of either $p$ or $E$ with two steps and $h=5$, assuming at most one vertex each of depth five and four below $c$. For projection on $-c$, a side child of $p$ is bounded by $(1.47-1)/2<1/4$ and one of $E$ by $1.27(1.153-1)/2<1/4$. The capped barycentric estimate therefore bounds $E_z,p_z$ by $1.08$ using descendant depths $5,4,3$. This gives $|E|,|p|\le1.25$ and $|p_\perp|\le.75$. Set $D=\max(z,1.08 z)+.76 g$. For the deleted ancestors the upper bound is $\max(0,D)$. For a side child use $(1.25r+D)/2$ with the **unclipped** $D$. For $p$ and for $E$ when $E_z\ge1$, the separate bounds on norm and projection suffice. When $E_z<1$ we have $E\cdot w\le E_z(z+.580 g)\le\max(0,D)$. For a side child keep the norm and projection together. Then $|E|r+E\cdot w\le E_z(1.153r+z+.580g)\le 1.153r+z+.580g\le1.25r+D$, since $r\ge|z|$ makes the bracket nonnegative. A direct child of $c$ satisfies the same upper bound since $r+z\le1.25r+D$. This covers the simple pair $5+3$ and allows additional children of $c$. The high-angle test is as for $-4$.
* Parameter $-6$ concerns the simple pair $6+3$ after one step with angle bound $1184$. Any other children of $E$ have projection on $-c$ bounded by $1.45(1.184-1)/2<1/4$. The three largest estimates are bounded by descendant depths $6,5,4$, so the capped barycentric test gives $E_z\le1.30$. Use $\max(0,\max(z,1.30z)+.83g)$ for $E$ and $1.30(1.184r+z+.632g)/2$ for its other children. The original high-angle depth-one test uses the unique highest two levels, of depths seven and six. In the new coordinates the long arm is tested at its second anchor for angles at least $640$, otherwise at its third anchor. In the latter case the old upper bound still applies to deleted labels, and the free group allows one depth-three label and any number of depth two outside the anchored subtree.

The classifier `covered12` checks the tree assumptions explicitly. For overlapping groups it suffices that every label can be assigned to a valid group. Every upper bound on extra labels can be repeated three times. Projections are rounded in units $1/S$ as before, and the transverse length $g$ is bounded above from the upper estimate for $r$ and the exact $z$.

### Low-angle regions of the two remaining arm pairs

The two remaining rooted trees of depth at most seven have two simple arms. The first two records of `verify_cut12` exclude $6+5$ whenever either second angle has index at most $672$. For $7+4$, `replay47` excludes the region where the short arm has second index at most $580$ and the long arm at least $944$. In all three tests the arm with small second angle uses a depth-three anchor, with the first two vertices included in the free depth-two group. The other arm uses an ordinary depth-two anchor. The second angle and radius bound are as in `limit12`.

It remains to explain `replay74`, which excludes $7+4$ whenever the long arm has second index at most $944$. In the long arm put $a=2\arctan(944/4096)$. Up to third angle index $1664$ apply the same test. For the higher range, the code verifies the endpoint is at least $3a/2$. It compares cosines by squaring the positive sides using
$$
 \cos(3a/2)=\frac{4096\cos a-944\sin a}{\sqrt{4096^2+944^2}} .
$$
Writing $\theta$ for the third angle, the derivative argument for `limit12` shows that the radius of the depth-three anchor has the form
$$
 \rho=t C\cos(\theta-a),\qquad C=(1+\cos a)/2,\qquad 0<t\le1 .
$$
An interval entirely at $\theta\ge a+\pi/2$ is impossible. Otherwise the radius index now bounds $t$, scaled by $2P$.

The `ReducedArm` bounds use this representation. For a positive lower estimate on the third normal's dot product, take the lower endpoint of $t$ and the lower horizontal contribution, then minimize the product of the two positive trigonometric factors at the angular endpoints. Both factors are log-concave wherever positive and the bound is omitted when positivity fails. For an upper estimate along a ray, write $f(\theta)$ for the dot product of the anchor's unit direction with the ray, $r$ for the upper ray length, and $(A,B)$ for the scaled tangent coefficients as before. Apart from positive constants the result must bound
$$
 \cos(\theta-a)\, (A r+B f(\theta)).
$$
One estimate multiplies separate upper bounds. For any positive integer $b$, another upper bound is
$$
 \frac{1}{4b}\left(A r+\max_\theta(B f(\theta)+b\cos(\theta-a))\right)^2.
$$
This follows by squaring the difference, and it is safe to replace a negative parenthesis by zero because the two factors on the feasible set are nonnegative. The maximizing linear trigonometric expression uses the same endpoint and derivative tests. In code $b$ is `beta`, chosen by dividing the upper bound for the second factor by the upper bound for the first. The choice need only be positive. The other arm, projections, sector sums and improvements are unchanged.

### Additional depth-eight certificates

The numbering of angles, the free bounds and the residual group conventions are as in the earlier angle cuts. The tests are in `verify8`. Here `covered8` includes the cases of `paired8`, which also require the separate central dual verification.

#### One first child

Suppose the unique first child is $c$. Consider the following two cases.

1. The tree at $c$ is a pair of simple paths of lengths seven and three. In the classifier this follows from eleven labels including $c$, maximum depth seven, and two children with no later branching.
2. There is a path at $c$ of length seven for which all labels outside the subtree through path position $i$ have depth at most $i$ relative to $c$, for $i=2,3,4$.

Take respectively the first-angle cutoffs $1490,1600$. The first two records in `PATH8` exclude the high alternatives, including all descendants of $c$ and allowing depth one outside. In the low alternatives normalize $c$ to unit length as before. The deleted root $E$ has $E_z>1$. In case 1 the capped barycentric test looking down the axis bounds $E_z$ by
$$
 \frac35(2T_8(-1)+2T_7(-1)+T_6(-1))\le 1.48.
$$
In case 2 use $3T_8(-1)\le1.60$. Multiplying by the corresponding tangent bound gives $|E_\perp|\le 1.25,1.50$, respectively. The checks are in `facts8`, and `Gap8` adds three copies of the resulting upper projection bound for $E$, clipped below by zero, to the residual list.

In the new frame, test the long path's second angle against $1110,1200$ respectively. Use this anchor above the threshold. Otherwise use depth three if the third angle has index at least $768$, else depth four. In case 1 the depths outside the anchor subtree are at most three, with only one possible three except in the depth-four test. In case 2 any outside label of depth three in the second test or four in the third test comes from the preceding anchor with its indicated angle bound. Other outside labels have depth at most two or three respectively. These are the records with last parameters $-7$ and $-8$.

#### Two marked paths

There are simple arms of lengths eight and three, either disjoint away from the root, or sharing their first vertex and accompanied by one more direct child of the root. The classification requires twelve labels, depth eight, two labels at depth three, and two separate simple subtrees rooted at depth two, with all other labels of depth at most one. A shared first parent can be counted twice. The additional child is bounded by a free depth-one estimate.

When the short second angle has index at most $700$, test the long path at depth two if its second angle has index at least $1336$, else depth three if the third angle reaches $1120$, else depth four if the fourth reaches $768$, and depth five otherwise. In the first three tests the short terminal uses the residual group $(2,3,700,1)$ based on the **short** second angle, with free depth two for other short labels. For depth four the long third vertex is covered by $(2,3,1336,3)$ based on the **long** second angle. For depth five all outside labels of depth at most three are free, and the long fourth vertex descends from its third vertex with angle at most $1120$.

Now take the short second index at least $700$. If the long second index is at least $1610$, use `check11` with parameters $(3,8,0,0,1,0)$, ignoring any constraint that the two first parents coincide. The only region omitted by `zone8` satisfies the following inequalities in angle indices. The half-azimuth parameter is $q\le864$, the short and long second angles are $a\in[700,3584]$ and $u\in[1610,3584]$, their respective cap angles $d,v$ are at most $1408$, $a+d\le4320$, and $u+v\le4224$. In addition $u\ge1740$ for $q>500$, and $u+v\le4140$ for $q\ge640$. This omission requires the central dual test. Here and in the next test a non-midpoint subdivision carries its pivot as two little-endian bytes, with the strict interior check in `replay8`.

For the remaining long second indices at most $1610$, use the long third anchor when its index reaches $1088$. Below that, switch to depth four at fourth index at least $768$, or to depth five otherwise. The depth-four test permits one free depth-three label (the short terminal), with the long third vertex covered by $(2,3,1610,3)$. The depth-five test reuses the previous depth-five certificate because $1088\le1120$.

#### The long third anchor

Let $a$ be the actual angle with index $1610$, $e$ the unit root, $p$ the long second label, and $b(t)=e\cos t+u\sin t$ with $u$ the unit horizontal direction of the third label. Its angle is $t$ and its radius is $\rho$. Put $C=(1+\cos a)/2$. Maximizing over the second angle $s\le a$ gives the support function for $p$ in unit directions of polar angle $t$,
$$
 F(t)=\max_{0\le s\le a}\cos^2(s/2)[\cos(t-s)]_+
 =
 \begin{cases}
 \cos^3(t/3),&t\le3a/2,\\
 C[\cos(t-a)]_+,&t\ge3a/2.
 \end{cases}
$$
The maximum follows by the logarithmic derivative argument for the earlier angle cut. Blocking gives $p\cdot b(t)\ge\rho$, so write $\rho=\lambda F(t)$ with $0<\lambda\le1$. The long radius variable in this branch indexes $2P\lambda$. Boxes past $a+\pi/2$ are impossible. The test `outer8` compares against $3a/2$ by squaring the cosine formula, using its checked positive numerator. For $t<3a/2$ the lower cosine in `size8` is verified by $4x^3-3x\le\cos t$ on the increasing branch $x\ge1/2$. Upper cosine-cube bounds use the earlier tangents.

On its positive interval $F$ is decreasing and log-concave. The two formulas have equal logarithmic derivatives at the junction. For lower third-label projections the endpoint rule therefore applies as in the earlier reduced-arm test, with zero used only where the lower bound is omitted. For upper descendant projections use the same product and squared-sum bounds with $F$ in place of the former cosine factor. Use the exact linear trigonometric expression for $F$ if the whole interval starts at or beyond $3a/2$, restricted to feasible angles. Otherwise bound $F$ by a tangent for $T_3(\cos t)$ on the entire interval. The three highest descendant estimates correspond to $T_6,T_5,T_4$.

Two more bounds on $p$ enter `Anchor8`. First, $|p|\le1$ and $p\cdot b(t)\ge D$, where $D$ is a nonnegative lower bound on $\rho$. For a direction $w$ of length $r$ and $h=w\cdot b(t)$, the support of this spherical cap is $r$ if $h\ge Dr$, otherwise
$$
 Dh+\sqrt{(r^2-h^2)(1-D^2)}.
$$
This follows by maximizing the component along $b(t)$ and the orthogonal component in the unit ball. It is nondecreasing in $r,h$ on the valid domain. Negating the probe also gives a lower bound.

Second, let $t_0$ be the angle at the left box endpoint. Only for $t_0>a$ use the additional restriction
$$
 p\cdot b(t_0)\ \ge\ \lambda C\cos(t_0-a).
$$
Indeed $p\cdot b(t)\ge\lambda C\cos(t-a)$, and
$$
 (p\cdot b(t_0))\cos(t-a)-(p\cdot b(t))\cos(t_0-a)
 =\sin(t-t_0)\big((p\cdot e)\sin a-(p\cdot u)\cos a\big)\ge0
$$
by the polar angle restriction on $p$. The needed cosines are positive. For any $g\ge0$ and lower bound $L$ on the right side,
$$
 p\cdot w\le |w+g b(t_0)| F(\angle(e,w+g b(t_0)))-gL,
$$
with zero substituted for the first term at the zero vector. The function `cap8` takes several nonnegative multipliers in each selected direction. It rounds the axial and transverse components of the shifted vector upwards, which is valid because all candidate second labels have nonnegative axial coordinate and the support maximum aligns their horizontal part. It also rounds the resulting length $U$ upwards at fixed axial coordinate $Z$, thus increasing the transverse length to $\sqrt{U^2-Z^2}$. The same rule at $-w$ supplies lower bounds. The long first vertex, along with any extra first-level label, uses the ordinary free depth-one bound.

## A separable test for two long arms

This test applies to $(p,11-p)$ with $p=3,4,5$, where the lengths count non-root labels. For $p=3$ it also permits the two depth-one labels to coincide and an extra arbitrary depth-one label. Upper estimates may count a common label twice. For $p=4,5$ the test applies after the low-angle tests above. The function `covereddual` accepts only two simple arms meeting at the root, of the two stated lengths, for these last two cases.

The remaining parts of parameter space are split into outer and central regions. The outer proofs in `fringe` for $p=4,5$ use the previous geometric tests with the same bisection format. In addition a byte $160+i$ gives an interior integer split of coordinate $i$ read in little-endian order from the next two bytes. The initial lower angle indices of the short and long arms, respectively, are $(580,944)$ for $p=4$ and $(672,672)$ for $p=5$. `zone` lists all the restrictions for bypassing an outer test. The outer tests for $p=3$ are specified separately. What follows proves that the central regions can all be discarded.

### Splitting the loss in the negative integral

Write $s=+1$ for the short arm and $s=-1$ for the long one. The coordinates of the unit depth-two direction are $(\cos\theta,s\sin\theta\cos q,\sin\theta\sin q)$. On the plane $y=dz$ take height $H=z+\tau x$. The parameter $\tau$ is the first component of `BASIS` divided by $Q=10^7$. We have $|\tau|<1/4$, $0\le d\le1$. For each interval of $q$ both arms use the same plane and height. The choice of $d$ is a rational number of denominator $Q$.

Use $h=\max_i a_i\cdot w$ as support. In coordinates $(H,x)$ write $P_\pm=\int_{\mathbb R} h(\pm1,x)^{-4}\,dx$. These are four times the respective squared-height integrals, so $P_-\le8P_+$. Split $P_+$ into halves $P_{+,i}$, one for each arm $i=0,1$, on $s x\ge0$.

On the negative side use $w(u,x)=(-u-\tau x,x,d(-u-\tau x))$, $u\ge0$. For any positive homogeneous function $B$ on this half-plane, positive off zero, let $I_B=\int B(1,x)^{-4}\,dx$. We choose a convex piecewise-linear $B$ dominating the root. Independently for each arm pick another convex piecewise-linear $C_i\ge B$. For each linear form $\ell=a_j\cdot w$ belonging to arm $i$, put
$$
R_{ij}=\int_{\ell(1,x)>C_i(1,x)}(C_i(1,x)^{-4}-\ell(1,x)^{-4})\,dx.
$$
Include the optional extra first label in the longer arm. Pointwise the inverse fourth power of the maximum of $C_i$ and its arm's forms is at least $C_i^{-4}$ less the sum of these losses, and at most $B^{-4}$. The minimum of the two inverse powers is at least their sum minus $B^{-4}$. It is also a lower bound for the true inverse fourth power because these maxima include a bound for the root. Hence
$$
0\le8P_+-P_-\le I_B+\sum_{i=0}^1
\left(8P_{+,i}-I_{C_i}+\sum_j R_{ij}\right).
$$
The right side can be bounded separately in the two pairs $(\theta,\delta)$ for a common interval of $q$. Each $C_i$ may depend on the box for that arm.

### Choosing polygons and integrating a linear estimate

The pairs in `BASIS` divided by $Q$ give freely chosen row forms in $(u,x)$. Define $B$ as the maximum of the forms $\pm 0.35 x$, the average of the two final row forms and $0.84$ times each average of consecutive forms on the same arm. For $C_i$ replace $0.84$ for that arm by $W/100\ge0.84$. This cannot decrease a positive maximum. The opposite horizontal forms already dominate $-u-\tau x$. The code computes the successive vertices of the unit polygon on $u\ge0$ by the upper envelope of lines of sorted slopes, checks the supports at each vertex, checks positive determinants and divides each edge into $n$ segments. Positivity follows also from the horizontal forms for $x\ne0$ and the final average for $u>0,x=0$.

For a positive piecewise-linear gauge $C$, write successive boundary knots as $V_j=(a,x),V_{j+1}=(b,y)$ with $C=1$, $D=ay-bx>0$. Along the segment $V(t)=(u(t),x(t))=(1-t)V_j+tV_{j+1}$ the derivative of $x(t)/u(t)$ is $D/u(t)^2$. Therefore the measure $C(1,x/u)^{-4}\,d(x/u)$ is $Du(t)^2\,dt$. The integral of a linear interpolant with respect to it uses endpoint weights
$$
D(3a^2+2ab+b^2)/12,\qquad D(a^2+2ab+3b^2)/12.
$$
This covers unbounded end intervals by limits. We use the weights first to integrate $C_i^{-4}$.

The strict activity set of $\ell$ is an interval of slopes, since $C_i$ is convex. If nonempty it contains a knot by linearity on each segment. Suppose the first and last active knots are $V_l,V_r$. Every segment between them is active. On this whole range choose a positive piecewise-linear homogeneous $T$, with positive value $t_j$ at each knot. The code takes the maximum of one and a scaled reference form there. Convexity of the inverse fourth power yields
$$
 C_i^{-4}-\ell^{-4}\le C_i^{-4}-5T^{-4}+4\ell T^{-5}.
$$
The last two terms integrate via the same weights on $V_j/t_j$ using the linear interpolant of $-5+4\ell(V_j/t_j)$. For either neighboring segment with a single active endpoint use the tangent at $C_i$. On $C_i=1$ this bounds the loss by $4(\ell-1)_+$, itself bounded by its linear endpoint interpolant. At most one endpoint contributes on each such segment. This handles the case $l=r$ too.

Thus for every possible pair $l\le r$ we obtain an affine upper estimate
$$
 a_j\cdot w(U,X)+C_0
$$
using sums of weights and weighted coordinates. In `factors` partial sums give these coefficients by adding `before[l]` and `after[r]`. The former subtracts the prefix before $l$ and includes the left edge allowance. The latter adds the prefix before $r$ and the right edge allowance. We maximize also against zero for an empty activity interval. The filter `active` retains all possible active knots using the single-label bounds from the chain argument, with $\cos\theta+\cos\delta$ and the directional projection bounded independently.

### Bounding all four corners together

For such an estimate write $(z,x,y)=w(U,X)$, and bound its length by $R$. The first label has projection at most $(z+R)/2$. For a label at depth $k+1$, $k\ge1$, set
$$
Y=\max_q(s x\cos q+y\sin q),\quad f=z\cos\theta+Y\sin\theta.
$$
Use a fixed upper tangent $A+B t$ to $T_k$ for $k\ge2$, or $(A,B)=(0,1)$ for $k=1$, with positive part taken if necessary. We may bound its projection by the positive part of
$$
 F(\theta,\delta)=\tfrac12(\cos\theta+\cos\delta)(A R+B f).
$$
Write $M=\max(0,\max f)$, $N=\max(0,\max f')$ across this $\theta$ interval, $H_0=A R+B M$ and $E=H_0+2B(M+N)$. In our central boxes both angles are between zero and $\pi/2$. Direct differentiation gives $F_{\theta\theta}\ge-E/2$ and $F_{\delta\delta}\ge-H_0/2$.

On an interval of width $b$, a function with second derivative at least $-K$ is bounded above by its linear interpolant plus $K b^2/8$, by adding a quadratic to make it convex. Applying this twice gives an upper bound by the bilinear interpolant of the corners plus
$$
\frac{E(h-l)^2+H_0(v-u)^2}{4P^2}
$$
for angle index intervals $[l,h]$ and $[u,v]$. Indeed each angle width is at most $2/P$ times the index width. Taking positive parts at corners is safe. Maxima of estimates are bounded by the same interpolation of corner maxima, with errors included. The code `charges` adds those estimates across all labels and subtracts $I_{C_i}$ at each corner.

### Positive sectors and interpolation

For one arm use rays in $(H,|x|)$ order from $(1,0)$ to the horizontal endpoint $(0,Q^2)$. The program checks orientation and nonnegative coordinates. In each sector fix one support form among root, parent, anchor. A positive lower estimate is needed on both endpoints of that sector. For a ray $(z,sx,y)$ with $x\ge0$, $y=dz$, use
$$
 f=z\cos\theta+\min_q(x\cos q+y\sin q)\sin\theta,\qquad
 g=f\cos\delta-\sqrt{R^2-f^2}\sin\delta .
$$
Here $R$ bounds the length. For the parent require $f>0$, $g\ge0$ at all four corners and use $(z+g)/2$. Indeed these conditions imply $f\ge R\sin\delta$ throughout by the endpoint minimum for a positive sinusoid. The cap bound then applies. The function $g$ is separately concave there. We have $g_{\delta\delta}=-g$ and $g_{\theta\theta}\le-g$ since $f^2+(f')^2\le R^2$. At a zero radicand the possible cusp has downward derivative jump. The code checks that the rounded coefficients respect this norm condition. For the anchor the positive lower estimate $(\cos\theta+\cos\delta) f/2$ is separately log-concave as before. A positive parent lower estimate, being separately concave, is also separately log-concave.

For successive rays of determinant $D$, heights $a,b$ and lower values $U,V$, the contribution to $P_+$ is at most
$$
 D\frac{(a V)^2+a V b U+(b U)^2}{3(UV)^3}.
$$
This is a sum of inverse monomials in positive separately log-concave functions, hence separately convex. It is therefore bounded above by the bilinear interpolation of its four corners, with the same interpolation weights as for the negative losses. The bilinear weights use the angles themselves. The index differences enter only to bound the angle widths. Thus for a fixed list of sectors we only need the maximum of four **combined** corner scores. We can then take the smallest such maximum for the different lists. Trigonometric floating estimates only propose these rational rays or the plane. The signs, order and support estimates are recomputed with integers.

### Integer scales and coverage

The coefficient unit is $1/L$ with $L=10^8$. Each of the two triples in `factors` is floored componentwise in these units and given five extra units in the constant. Indeed a unit error in $U$ changes the projection by at most $1+|d|\le2$ and one in $X$ by at most $1+|\tau|(1+|d|)<2$, since all normals have length at most one. `lift` floors the resulting axial and third coordinates and adds three units to the combined constant. For the knot filter nine units more than cover the analogous coordinate errors. The trigonometric extrema round outward. The correction for interpolation and the scaled product at the corners each round down with a total allowance of two units. The negative integral is subtracted after flooring, the common $I_B$ is rounded up, and the positive integrals round up.

`qcuts` lists adjacent closed intervals covering the full central azimuth range. `rectcap` clips boxes only by the central restrictions, using lower endpoints in the tests on sums of indices. Subdividing $[0,4096]\times[0,2048]$ therefore covers every required pair. Bytes 0 and 1 specify midpoint subdivisions and other bytes specify $W,n$. The endpoints belong to both neighboring intervals. In particular the interval ending at 500 includes the lower long-arm cutoff of 1610 for the entire slice at 500. The interval starting at 500 can use 1740. The same reasoning applies at 600 and 640. The main verifier calls `verify8` for the outer tests on $3+8$ and `checkdual` for all three central regions. Each leaf must yield a valid estimate, every byte must be read, and for each azimuth interval `jointcheck` requires the common integral plus the two upper scores to be strictly negative. This contradicts the section inequality.

## Completing the path checks

Function `verify_paths12` enumerates all rooted trees on twelve labels using the recursion above. Every remaining tree must be covered by the earlier tests or by a complete path check. The path check takes all trees of height at least nine and 54 additional trees of height eight. Zero-based tree indices only choose which tests to use. They do not certify any case. The argument through `tailcap`, including the mark and the ball enclosures, applies unchanged except for the extra choices below.

### Angular thresholds and branches

Mode 0 uses the first root-coordinate crossing. In modes 1 and 2, keep the bound $z_1\ge1/9$ and from depth two use the first $k$ with $\hat a_k\cdot e\le c_k$. This exists since the mark has negative root coordinate and the list either reaches its depth or ends in 1. Choices may depend on the particular mark, since every possible mark is examined. For $2\le i<k$ this gives $z_i\ge c_i |a_i|\ge c_i r$ with $r=|b|$. Function `set_angles` uses the lower box endpoint of $r$ rounded down to eighths and puts no further root-coordinate restriction on $b$. It checks the angle of $b$ directly. In mode 2, `earlier` may also reject a crossing if a previous angular threshold precludes the mark. Indeed at each $2\le i<k$ there must be some $t\in[c_i,1]$ with
$$
3T_i(t)T_{d-i+1}(-t)\ge1.
$$
Here $d$ is the marked depth. Bound each factor at its maximizing endpoint in successive closed subintervals of width at most $1/128$. If $c_i=1$, a later first crossing is already impossible.

For some tags with $0<i<k$ and $j>0$, `Sharp` bins $|a_i|$ into intervals $[v,t]$ of length at most $1/32$, or $1/128$ for a finer test. It intersects with known radius bounds. In such a bin the previous coordinate lower bounds can be strengthened to
$$
z_i\ge v(iv-i+1),\qquad z_i\ge c_i v\quad\text{for an earlier angular threshold.}
$$
The first follows from $|a_i|\le T_i(z_i/|a_i|)\le(i-1+z_i/|a_i|)/i$. The right-hand side of the bound for $z_i$ increases wherever positive, and $z_i\ge0$. For $i=1$ this is simply the first blocker inequality.

Write $a_i=(z_i,x_i,\ldots)$ and $h=k-i$. For any valid tangent $T_h(s)\le A+D s$ with $D>0$, $A\ge0$, the path to $b$ gives
$$
a_i\cdot\hat b\ge (r-A t)/D.
$$
Use this and the tangent at 1 to bound $x_i\sin\theta$ below by subtracting an upper bound on $z_i\cos\theta$. Divide by an upper sine for a positive numerator, or a positive lower sine for a negative one. A zero numerator is used only if the sine lower bound is positive. Also use $|x_i|\le\sqrt{t^2-(z_i^{\rm low})^2}$. These intersections give a box for $(z_i,x_i)$ and an upper norm $t$. Apply the $j$-edge projection bound in each nonempty bin and take the maximum. As before the bounds apply even to shorter descendant paths.

### Additional witnesses for the positive side

Write $a_0=e$, $a_k=b$ and $z_b=e\cdot b$. In `lengths` each integer row specifies nonnegative weights $\mu_1,\ldots,\mu_k$, $\nu_1,\ldots,\nu_{k-1}$, and weights $\lambda_1,\ldots,\lambda_{k-1}$ normalized to sum to one. They were selected by numerical optimization. The verifier checks what is needed by exact rational arithmetic. With $p_i$ the known coordinate lower bounds, the following combination is nonnegative.
$$
\sum_{i=1}^k\mu_i(a_{i-1}\cdot a_i-|a_i|^2)+\sum_{i=1}^{k-1}\nu_i(z_i-p_i).
$$
Its negative quadratic part on the interior variables uses the tridiagonal matrix $T$ with diagonal $\mu_i$ and neighboring entries $-\mu_{i+1}/2$. Exact elimination checks positive pivots and computes $U=T^{-1}$. Put $A=\nu+\mu_1 e_1$, $B=\mu_k e_{k-1}$, using coordinate vectors in $\mathbb R^{k-1}$. The linear term is given by $A e+B b$. Completing the square and applying Cauchy–Schwarz in the $T$ form gives a ball for the fixed witness $y=\sum_i\lambda_i a_i\in K$.
$$
|y-\alpha e-\beta b|^2\le C+D z_b+E r^2,
$$
where
$$
\begin{aligned}
\alpha&=\lambda^T UA/2, &\beta&=\lambda^T UB/2, & V&=\lambda^T U\lambda,\\
C&=V(A^T UA/4-\nu^T p), &D&=V A^T UB/2,& E&=V(B^T UB/4-\mu_k).
\end{aligned}
$$
For $w=(z,x,0)$, bound $w\cdot y$ below by the center projection minus $|w|$ times the radius. The opposite witness $-y/3\in K$ is also available.

Here is the rounding used by `Extended`. Floor the five coefficients $\alpha,\beta,C,D,E$ to units $1/g$, $g=10^{10}$. Increasing the floored $C$ by $4/g$ covers all three errors in the squared radius since $|z_b|,r^2\le1$. For any $\xi>0$ use $\sqrt L\le (L+\xi^2)/(2\xi)$ for this enlarged squared radius $L$. The code chooses $\xi=\mathtt{rho}/g$ near the middle of the box. The resulting affine expression in $1,z_b,r^2$ has its three coefficients floored to $1/g$, then its constant term increased by $8/g$. This covers those three errors and both center errors, which together cost at most $5|w|/g$ in the projection. The resulting nonnegative upper radius can be multiplied by the rounded-up norm. The remaining expression is a constant plus $r$ times a linear form in cosine and sine, plus a multiple of $r^2$. Take the angular lower bound and the quadratic minimum over the closed radial interval, including an interior minimum when present, rounding downward.

Each entry of the positive support list corresponds to the same witness across all probe rays in a box. Function `above` tightens the outer triangle of a sector by using several such witnesses. Represent a witness by its two endpoint lower bounds $(a,b)$. On the ray with endpoint coefficients $(L,R)\ge0$ the linear lower bound is $La+Rb$. The code sorts by decreasing first bound, drops dominated points, and uses the upper convex hull. Consecutive pairs $(a,b),(c,d)$ with $a>c$ and $d>b$ give a common lower bound $ad-bc$ on the intermediate ray $(d-b,a-c)$. The hull turn check orders these intermediate rays by increasing ratio $R/L$. On each subinterval one witness supplies both endpoints, so the same outer triangle estimate applies. Multiply the triangle expression by the determinant of its two ray coefficient pairs. Nonpositive required bounds cause this test to be skipped.

### Two exposed labels on the negative side

Select two distinct labels, usually the two deepest, or one deep label and one on a side branch. Even identical tags are removed with multiplicity. On successive negative fan rays, write $X_i,Y_i$ for upper bounds on their projections and $E_i$ for the upper bound for all remaining labels, using `shorten` only on the latter. All these bounds are scaled by $S$. Put $H_i=\max(X_i,Y_i,E_i)$ and let $a_i$ now denote the true scaled support on that ray, so $0<a_i\le H_i$.

Let $F(a)$ sum the inner triangle expressions over the negative fan, multiplied by $S^6$ when using scaled supports. Every term is a nonnegative sum of monomials $a_i^{-p}a_{i+1}^{-q}$ with $p+q=4$. They are convex since their logarithms are convex. Thus $F$ is convex and homogeneous of degree $-4$. Let $V$ sum the floors of the terms at $H$. Sum separately the floored contributions to $s_i=S(-\partial_i F(H))$, so these integer estimates are nonnegative and rounded down.

To lower bound $\sum_i s_i(H_i-a_i)$, maximize an upper estimate of $\sum_i s_i a_i$. Break support ties by fixed label order. Each label wins at most one interval of successive rays. Indeed, its comparisons are linear inequalities, weak or strict according to tie priority, and intermediate rays are positive combinations of the two extremes. The opposite endpoint rays cannot both be won by one label because both supports are positive.

Start with $\sum_i s_i E_i$. On a possible winning interval $[l,j]$ of the first selected label, combine its weighted probe directions into one vector. Before the common linear map of the fan, the probes have coordinates $q_i=(n-|i|,i)$, $-n\le i\le n$. The sum $\sum_{i=l}^j s_i q_i$ can be written as $(A q_u+B q_{u+1})/n$ for adjacent rays, by determinants since $\det(q_u,q_{u+1})=n$. The code checks $A,B\ge0$. The single winning label is fixed throughout that interval, so an upper bound on its gain over the baseline is
$$
\left\lceil (A X_u+B X_{u+1})/n\right\rceil-\sum_{i=l}^j s_i E_i .
$$
Use $Y$ for the other label. Trim either end of a winning interval whenever its derivative weight is zero or that label’s upper projection there is no greater than $E_i$. On the trimmed rays the baseline already bounds the contribution. This justifies checking only the remaining candidate endpoints, with a possibly empty interval. The arrays in `pair` record the best single interval of either type in each prefix, allowing none. For each possible last interval, add the best interval of the other type ending strictly earlier. Taking the greatest of these and zero bounds the total gain, say by $G$. In particular,
$$
W=\min\left(\left\lfloor 3V/5\right\rfloor,\left\lfloor\max(0,\sum_i s_i(H_i-E_i)-G)/S\right\rfloor\right)
\le \nabla F(H)\cdot(a-H).
$$

The test may finish immediately when $V$ already exceeds eight times the positive upper sum. Otherwise, if $V>0$, set $t=1-W/(4V)\ge17/20$. The supporting plane at $tH$ and homogeneity give
$$
F(a)\ge t^{-5}((5t-4)F(H)+\nabla F(H)\cdot(a-H))
\ge V t^{-4}.
$$
Function `pair_bound` floors this lower bound and compares it with eight times the upper positive sum.

The last record begins with the witness rows for each $k$ from two to seven. A one-byte count precedes each group of rows, which consist of $3k-2$ unsigned little-endian 16-bit entries each. The next byte counts the distinct 16-bit instructions, followed by that many instructions in the same byte order. The remaining bytes index the instructions in preorder. The two low bits choose the enclosure. The next thirteen bits select tests. Bit 15 enables the additional weighted witnesses for the current depth. A zero enclosure instruction simply subdivides the full surviving list. Every child is visited unless its cases have been excluded. All exclusions are recomputed. A missing instruction, extra instruction, uncovered short tree or unresolved case fails the check.

## The fourteen-face example

The program uses the integer support points $n_i$ from Appendix A of Reshetov’s paper, with planes $n_i\cdot x=n_i\cdot n_i$ and the origin strictly on the inner side. Four spanning normals have a positive dependence, witnessed by signed minors. This gives boundedness. Every vertex occurs among the nonsingular intersections of three planes. The program computes these by determinants and fractions, tests every inequality, and finds exactly 24 vertices with three incident planes each.

Each of the 14 faces has at least three vertices. Two distinct vertices on two common planes are the endpoints of an edge because the intersection is a line and both points are extreme. Triangles from the face average to these edges partition the face. Each triangle is nondegenerate in the calculation. Coning from zero gives tetrahedra with sixfold volumes equal to the absolute determinants of the three nonzero vertices. Weighting the tetrahedron centroids by these volumes yields the exact uniform centroid.

The final test projects this centroid onto each of the 14 planes. The minimum slack against every other plane is positive for face 11 in one-based order and negative for each other face. No minimum is zero. This proves nondegeneracy and exactly one stable face.

## Credits and scope

Gavin Lewis (MoistGavin), with OpenAI Codex and GPT-6.3 Astra. The program and exposition were prepared with AI assistance. The lower verification uses new section and path calculations. The rooted tree setup and capped facet estimates follow the [earlier nine-face exclusion by drdedge](https://github.com/lefttosolve2/open-math-agents/pull/224970). The two five-face types were already ruled out in [magnusbjorklof’s certificate](https://github.com/lefttosolve2/open-math-agents/pull/218199). Earlier partial bounds also appear in [PR 222294](https://github.com/lefttosolve2/open-math-agents/pull/222294) and [PR 261116](https://github.com/lefttosolve2/open-math-agents/pull/261116). We also consulted the earlier construction and search notes on the [problem page](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron), [Reshetov’s construction](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces), and the literature on [Grünbaum’s inequality for sections](https://arxiv.org/abs/1711.00998). The verification of the 14-face upper bound uses the published example. The open question is whether the number of faces can be reduced.
