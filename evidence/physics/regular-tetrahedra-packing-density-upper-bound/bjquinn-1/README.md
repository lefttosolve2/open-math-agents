# Empty volume in packings of regular tetrahedra

I get the following interval for the supremal upper density, allowing arbitrary rotations and translations.

$$
\frac{4000}{4671}\ \le\ \phi_T\ \le\ \frac{44999}{45000}.
$$

The contribution is the upper endpoint. It gives a minimum void fraction of $1/45000$. This falls well short of the requested milestone of $0.01$. The lower endpoint is the published [Chen–Engel–Glotzer packing, Theorem 1](https://arxiv.org/abs/1001.0586), expressly allowed in the brief. No claim of optimality is made.

## Method and sources

I use the edge-ball framework of [Gravel, Elser and Kallus, arXiv:1008.2830](https://arxiv.org/pdf/1008.2830), abbreviated GEK. In particular I use their Lemma 3.3 and the reduction in the proof of Lemma 4.2. For three pieces I couple the displacements of the two neighbors and reduce the problem to a single-variable slice estimate. For four and five pieces, I rank the neighbors by their nearest distances. I use the covered fractions of a sphere and its ball together to treat distant edge lines. I couple the neighbors to the one with the farthest edge line and use binary subdivisions with weighted tests on several concentric balls and spheres. When little void remains in an inner ball, the closer ranks give a quantitative gain in the outer ball. Each inner ball receives credit for the void in the region that the final neighbor cannot reach. A two-variable interval calculation covers all possible orientations and offsets. I move the regions excluded around the vertices toward the interiors of their tetrahedra. A separate argument for the three-plane case allows larger measuring balls with that shifted clearance. Finally I integrate over edge length, using cancellation of transverse displacements and a separate cone of directions to handle spheres cut by a face at the end of an edge.

I credit prior desk notes on this problem, in particular #2224709 for the two-cap angle argument, #2373995 for charging bad edge samples by distance and #2377889 for using shells. For comparison, a separate [Lean receipt by truth-mines](https://isitsolved.com/lean/receipts/181c1f86f2ae) reports an unrestricted result with [empty fraction 3 times 10 to the power −12](https://github.com/truth-mines/tetrahedron-packing-density/blob/256f8aef23/TetrahedronPackingDensity/ChallengeDefs.lean). The proof here does not use that result or provide a Lean formalization.

Run `python -I run.py` with standard Python 3.12. All numerical inequalities use exact integers, rational numbers, or specified outward rounding. The finite list of test measures is part of the certificate. The checker subdivides threshold rectangles deterministically. No numerical optimizer or random sampling is used in verification.

## 1. Geometry in a ball

Set $\theta=\arccos(1/3)$ and $\alpha=\theta/(2\pi)$. A wedge is the intersection of two halfspaces of interior dihedral angle $\theta$, restricted to a ball. A cap is one halfspace restricted to the ball. A centered wedge has its edge line through the ball center and occupies fraction $\alpha$ of each concentric sphere and ball. Only pieces with positive volume count. Boundary contacts have no effect on surface fractions or volumes.

Work in the unit ball with $w\ge1$ wedges, one centered, and $c$ caps, all with disjoint interiors. No piece contains the origin in its interior. Let $D(s)$ be the uncovered fraction of the sphere of radius $s$. It is nonnegative for every $s>0$. The void fraction of the ball is $\int_0^1 3s^2D(s)\,ds$.

### Base cases

One piece leaves $1-\alpha$. With two pieces, the second lies in a halfspace excluding the origin from its interior, so the void is at least $1/2-\alpha$.

Write $\alpha=\theta/(2\pi)<0.195914$ for the centered fraction and $C(a)=(2-3a+a^3)/4$ for a cap whose plane is a distance $a\in[0,1]$ from zero on the side excluding the origin. With just one neighbor its volume fraction is at most $1/2$, so suppose there are two. No neighbor contains the origin in its interior.

### 1.1. The two-cap constraint

In a ball of radius $s$ with a centered wedge and two caps at plane distances $a_1,a_2<s$, write $t_i=\arcsin(a_i/s)$. Then

$$
 t_1+t_2\ge \theta/2.
$$

Indeed, the two axes into the caps have separation at least $\pi-t_1-t_2$ because their spherical disks have radii $\pi/2-t_i$. Both axes are within angular distance $t_i$ of the polar cone of the centered wedge. To see this, project the unit axis orthogonally to the infinite closed wedge cone. The projection length is the supremum of the axis dot product over that cone in the unit ball, at most $\sin t_i$ by disjointness. The residual is in the polar cone and perpendicular to the projection. Its direction therefore gives the claimed angle bound. These projection facts follow by testing the closest-point inequality against zero, twice the projection and arbitrary points of the cone. The unit directions of the polar cone form an arc of length $\pi-\theta$. Apply the triangle inequality. In particular at least one cap pays its necessary part of a positive displacement.

### 1.2. A constraint coupling two wedges

For each neighbor choose its first supporting inequality $n_1\cdot x\le-a$ with $0\le a<1$, taking the smaller of its two signed thresholds if it is a wedge. The other inequality, when present, is $n_2\cdot x\le b$, with $b\ge-a$, $n_1\cdot n_2=-1/3$. Let $d$ be the distance to the infinite edge line, or infinity for a cap. For a wedge

$$
 d^2=a^2+(b-a/3)^2/(8/9).
$$

Let $s=\min(1,d_1,d_2)$ for the two neighbors. When $s=1$, a wedge can have an edge outside the ball while still clipping it. In the argument below a plane distance of at least $s/\sqrt3$ is already sufficient, without any enlargement.

First suppose that $a_i<s/\sqrt3$ for both. At radius $s$, any wedge among these two can be replaced by its first cap and the two resulting caps still have disjoint interiors from one another and from the centered wedge. Here is why.

For such a wedge $d_i\ge s$ and $b_i\ge-a_i$. The negative root for $b_i$ in the displayed formula would be less than $-a_i$, since $a_i<s/\sqrt3$. Thus

$$
 b_i=a_i/3+\sqrt{8/9}\sqrt{d_i^2-a_i^2}>s/\sqrt3 .
$$

On $n_1\cdot x=-a_i$ inside the open ball of radius $s$ one has $n_2\cdot x<b_i$ by maximizing on that disk. Consequently the extra region added when dropping the second inequality, if nonempty, is separated by the wedge from the region outside its first cap. The other neighbor has an interior point at distance less than $s/\sqrt3$, since its first normal foot lies at distance $a_j$ and satisfies any second inequality strictly. This point cannot be in the extra region. Nor can any part of that neighbor's interior reach the extra region, since the interior in the ball is convex and a segment crossing into the first cap would meet the wedge interior. The centered wedge has interior points arbitrarily close to zero and the same argument applies. Replace one wedge and then the other, still keeping the near point of each. This proves the assertion.

If $s=1$ and either $a_i\ge1/\sqrt3$ then the neighbors together use at most $1/2+C(1/\sqrt3)$. Otherwise both enlarge to caps, and the same upper bound follows from Section 1. In fact $1/2-C(\sin t)$ is increasing and concave on $[0,\pi/2]$ with zero initial value, so the sum of losses is at least the loss at $\theta/2$. This suffices since $C(1/\sqrt3)<0.224$.

For $s<1$, choose the wedge whose line realizes $s$ and write its thresholds as $-a,b$. Denote by $q$ the first plane distance of the other neighbor. We claim

$$
 b\le \frac53 a+\sqrt{8/3}\,q. \tag{1}
$$

If $a\ge s/\sqrt3$ this follows from the formula for $d=s$, including $s=0$. Otherwise

$$
 q\ge\frac1{\sqrt3}\sqrt{s^2-a^2}-\sqrt{2/3}\,a.
$$

Indeed this is immediate if $q\ge s/\sqrt3$. In the remaining case take the sine of the bound on the second angle from Section 1. Substituting in $b\le a/3+\sqrt{8/9}\sqrt{s^2-a^2}$ proves (1).

### 1.3. Pay for the extra coverage

Let $M(z)$ denote the volume fraction cut by thresholds $-z,5z/3$ for these normals, zero for $z\ge1$. Put $z=a+(\sqrt{24}/5)q$. By (1) the second threshold of $M(z)$ is at least $b$. Allowing the first threshold to increase from $-z$ to $-a$ adds no more than the whole slice between these planes, of fraction at most $C(0)-C(q)$, since $z-a\le q$ and slice area decreases with distance from the center. The other neighbor has fraction at most $C(q)$. Adding gives

$$
 V_1+V_2\le M(z)+1/2 .
$$

Thus moving the second neighbor away may let the first one cover more of the ball, but their combined gain above $M(z)$ is bounded by one hemisphere.

### 1.4. A single variable estimate for $M$

At coordinate $n_1\cdot x=-u$ for $z\le u\le1$, the disk radius is $\sqrt{1-u^2}$. In transverse coordinates the second inequality cuts at $(5z-u)/\sqrt8$ measured from its center. Start with half the disk. For $u\le5z$ bound the added strip by its width times the diameter, using $\sqrt{1-u^2}\le1-u^2/2$. For $5z<u\le4/5$ the strip lost has chord length at least 1 throughout, since $1-u^2-(u-5z)^2/8\ge1/4$. Ignore any further losses. Dividing by $4\pi/3$ gives

$$
 M(z)\le \frac{C(z)}2+
 \frac{3}{2\pi\sqrt8}\int_z^{\min(5z,1)} (5z-u)(1-u^2/2)\,du
 -\frac{3}{8\pi\sqrt8}(4/5-5z)_+^2 .
$$

For $z\ge1/2$, $M(z)\le C(1/2)<0.224$. The checker covers $[0,1/2]$ by 5,000 intervals. In each it takes the lower endpoint for $C$ and for the integral's lower limit, the upper endpoint for every other occurrence of $z$. Increasing the coefficient of the positive term to $0.16882$ and decreasing the subtracted coefficient to $0.04220$ gives $M(z)<0.224$. Hence the centered wedge and two neighbors together use less than $0.195914+0.224+1/2<0.92$.

## 2. Area of a displaced wedge

Write the two halfspaces as $n_i\cdot x\le d a_i$, where $n_i$ are outward unit normals, $n_1\cdot n_2=\gamma=-1/3$, and $d$ is the distance of the edge line from zero. For $d>0$ the nearest point of the line is $d e$ for a unit vector $e$ in the normal plane, so $a_i=n_i\cdot e$. Put

$$
b_i=\frac{a_j-\gamma a_i}{\sqrt{1-\gamma^2}},\qquad j\ne i.
$$

Then $a_i^2+b_i^2=1$. For $0\le z=d/s<1$ let $F(z)$ be the covered fraction on a sphere of radius $s$. Equivalently, for a uniform unit vector $U$, require $n_i\cdot U\le a_i z$ for both $i$. Differentiating the two thresholds gives

$$
 F'(z)=\sum_{i=1}^2\frac{a_i}{2}
 \left(\frac12+\frac1\pi\arcsin\frac{b_i z}{\sqrt{1-a_i^2z^2}}\right).
$$

Indeed $n_i\cdot U$ is uniform on $[-1,1]$. Conditional on its threshold value, the other normal coordinate is $\gamma a_i z+\sqrt{1-\gamma^2}\sqrt{1-a_i^2z^2}\cos\varphi$ with uniform angle $\varphi$. The boundaries meet transversely for $z<1$, giving the stated partial derivatives.

To keep the nonlinear terms together, put $\lambda_i(u)=a_i^2+b_i^2u^2$. Direct integration gives

$$
 \arcsin\frac{b_i z}{\sqrt{1-a_i^2z^2}}
 =\int_0^1 \frac{b_i z}{\sqrt{1-\lambda_i(u)z^2}}\,du .
$$

Integrating $F'$ from zero to $z$ now gives

$$
 F(z)=\alpha+\frac{a_1+a_2}{4}z+
 \sum_{i=1}^2\frac{a_i b_i}{2\pi}
 \int_0^1\frac{z^2}{1+\sqrt{1-\lambda_i(u)z^2}}\,du .
$$

The interchange is valid first for $z<1$, with continuous integrands. The final formula extends to $z=1$ by bounded convergence and continuity of spherical area. We have $\sum_i |a_i b_i|\le1$. A centered wedge simply has constant area fraction. A cap at plane distance $d\le s$ has fraction $(1-d/s)/2$.

## 3. Four and five pieces

The uncovered volume fractions in a unit ball with a centered wedge and at most $1,2,3,4,5$ pieces, respectively, are at least

$$
  (\delta_1,\delta_2,\delta_3,\delta_4,\delta_5)=
  (0.804,\ 0.304,\ 0.08,\ 0.0159,\ 0.002020).
$$

Throughout this section pieces are caps and wedges as in Section 1.

### 3.1. Order the pieces by nearest distance

Use induction for $n=4,5$. Suppose the void is smaller than $\delta_n$. There must be exactly $n$ pieces by the previous bound. Order the other $n-1$ pieces by distance $s_j$ from the origin after setting aside the centered wedge. Break ties arbitrarily.

| $n$ | $t_1,\ldots,t_{n-1}$ | $h$ | $u_1,\ldots,u_{n-1}$ |
|---|---|---|---|
| 4 | 0.271, 0.374, 0.584 | 1 | 0.271, 0.374, 0.584 |
| 5 | 0.136, 0.189, 0.294, 0.503 | 0.640 | 0.213, 0.296, 0.460, 0.786 |

Piece $j$ in the ordering must meet the open ball of radius $t_j$. Otherwise that ball contains at most $j$ positive-volume pieces, forcing void at least $\delta_j t_j^3\ge\delta_n$ in units of the full ball volume. All pieces thus meet the open ball of radius $h$. The $u_j$ are rounded up from $t_j/h$.

For a single piece let $F_r$ be its covered fraction of the sphere of radius $r$, and $V_r$ its volume inside radius $r$ **divided by the volume of the unit ball**. For any finite lists of nonnegative weights $p_i,q_k$ at radii $r_i,l_k$ in $(0,1]$, use

$$
 J=V_1-\sum_i p_i F_{r_i}-\sum_k q_k V_{l_k},
 \qquad K=1-\sum_i p_i-\sum_k q_k l_k^3.
$$

The centered wedge contributes $\alpha K$. Let $s$ be the distance of the piece in the final slot. For any $l>0$ the open ball of radius $\min(s,l)$ has at most $n-1$ pieces. Thus the uncovered volume out to $l$ is at least $\delta_{n-1}\min(s,l)^3$, including the trivial case $s=0$. This argument only needs the piece in that slot to be absent in the smaller open ball.

Subtract this contribution in just the final slot by setting

$$
 J'_{n-1}=J_{n-1}-\delta_{n-1}\sum_k q_k\min(s,l_k)^3,\qquad
 J'_j=J_j\quad(j<n-1).
$$

The full void fraction is at least $(1-\alpha)K-\sum_{j=1}^{n-1}J'_j$. To see this, expand the right side. It equals the full void minus the weighted uncovered surface fractions and minus the weighted differences between the actual voids at $l_k$ and the respective lower bounds. Each quantity subtracted is nonnegative. Overlap of concentric balls causes no problem because each inner estimate bounds its own subtracted term. There is no sign restriction on $K$.

### 3.2. A cap or a distant edge line

If a neighbor is a cap or has its edge line farther than $h$, restrict to radius $h$. Enlarge every such distant wedge to a cap as in GEK Lemma 4.2. If one defining plane misses the open ball or is redundant, the wedge is already a cap there. Otherwise the two plane disks are disjoint since the edge misses. Both disks must have relative interior on the boundary of the surviving wedge, so the two regions excluded by its planes inside the ball are disjoint. Retain the exclusion containing the origin in its closure, and fill the opposite excluded region. Any other piece lies on just one side, since its connected interior is disjoint from the wedge. Delete pieces swallowed by the enlargement. The centered wedge stays because its closure contains zero.

Proceed one wedge at a time. A deletion would leave at most $n-1$ pieces, so the void of the original unit ball would be at least $\delta_{n-1}h^3>\delta_n$, a contradiction. The enlarged configuration has no more void and the individual distances can only decrease. Sort again by these distances. Each rank distance can only decrease as well. In units of $h$ the distances are at most $u_j$.

For five pieces, if this reduction was needed, there is a designated cap. Each other neighbor can be a cap or a wedge with line distance at most one. Apply Section 3.1 to the enlarged configuration with the new distance of the final slot. The table `CAPS` covers all four choices of designated cap and verifies
$$
 h^3\left((1-\alpha)K-\sum_j J'_j\right)>\delta_5.
$$
For four pieces we use $h=1$ and include caps in the main test below. Thus all four-piece tests use the full unit radius.

### 3.3. Coupling the nearest distances to the farthest line

Use the thresholds $x_i=-a_i\le0$, $y_i\ge x_i$ of Section 1.2 for each neighbor. For a cap take $y_i=1$. Let $D_i$ be its line distance if a wedge, and assign $D_i=1$ for a cap. These distances are now at most one.

For four pieces designate a neighbor $j$ having largest $D_j$, with ties arbitrary. For each other neighbor $i$, we have
$$
 y_i+1.733(x_i+x_j)\le0. \tag{2}
$$
Indeed, $y_i\le D_i$. Write $s=D_i$. For $s=0$ or $\max(a_i,a_j)\ge s/\sqrt3$ the result follows at once. Otherwise the two neighbors may both be replaced by caps in the open ball of radius $s$ for the three-piece comparison with the centered wedge, by Section 1.2. Section 1.1 gives $\arcsin(a_i/s)+\arcsin(a_j/s)\ge\theta/2$. For two angles in $[0,\pi/2]$ with this property the sum of their sines is at least $\sin(\theta/2)=1/\sqrt3$. One can first decrease them until their sum is exactly $\theta/2$ and use concavity. This proves (2) since $1.733>\sqrt3$.

To upper-bound $\sum_i J'_i$ we may subtract the left sides of (2) with nonnegative coefficients $\tau_i$ for $i\ne j$. This increases the sum or leaves it unchanged. The new summands still depend on only one neighbor each. For $i\ne j$ subtract $\tau_i(1.733x_i+y_i)$, and for $j$ subtract $1.733x_j\sum_{i\ne j}\tau_i$. The five-piece test uses no such terms.

For four pieces, `FOUR` contains one binary subdivision tree for each choice of $j$. For five pieces with all lines within $h=0.640$ and no designated cap, `FIVE` is a single tree. Each node describes ranges
$$
 [g,H]\text{ for }\max_i D_i,\qquad
 [u,v]\text{ for }s_{n-1},\qquad
 [l,w]\text{ for }s_2.
$$
Here $s_i$ is the actual nearest distance in increasing order. Start with $[0,h],[0,t_{n-1}],[0,t_2]$. A four-entry node splits one of the three intervals, numbered from zero, at the given interior point and includes both closed halves. A leaf tests the full remaining domain for each neighbor. In particular use
$$
 s_i\le\min(t_i,H,v),\quad s_i\le w\ \text{if }i\le2,\quad
 s_2\ge l,\qquad s_{n-1}\ge u .
$$
Also require $D_i\le H$ and, for the designated farthest neighbor, $D_j\ge g$. The five-piece tree splits only the last distance $s_4$, so it needs no designated farthest neighbor. For the four-piece tree a cap is allowed as an additional option in each slot whenever $H=1$. Empty interiors with $l\ge v$, $u\ge H$ or $l\ge H$ may be skipped. At equality in such a skipped branch its boundary is already in an adjoining closed branch. Equivalently the closed leaves cover by taking limits from strict orders of the three scalar distances in their initial ranges subject to $s_2\le s_{n-1}\le\max_i D_i$. The scalar range of the first two distances has positive length and these strict orders are dense there.

The four-piece trees yield 103 tests, and the five-piece trees and designated caps give 11. All range coordinates are in thousandths. In each three-entry leaf, the first list contains measures $(a,b)$ with radius $|a|/10000$ and coefficient $b/10^7$, for a surface when $a>0$ and a volume when $a<0$. The second list contains the coefficients $\tau_i$ of (2) scaled by $10^7$ with a zero in position $j$. The third contains the upper bounds for the modified summands in the same units. The separate designated-cap table omits the second list. The verifier traverses every branch and checks that the sum of bounds gives a strict improvement over $\delta_n$ in the test at hand.

### 3.4. Formulas valid for the whole search region

Use thresholds $n_1\cdot X\le x$, $n_2\cdot X\le y$ with $x\le y$ and $n_1\cdot n_2=-1/3$. Since the origin is outside the interior we have $x\le0$. For a piece entering within distance $T$ we have $x\ge -T$. The nearest point is the perpendicular foot on the first face when $y\ge -x/3$. Otherwise the closest point lies on the line of intersection, since the second normal foot violates the first constraint for $x\le y$ in this case. Thus the squared distance is

$$
 s_j^2=x^2+\max(0,-x-3y)^2/8 .
$$

In the designated-cap test use $T=u_j$ and line bound one. For a cap put $y=1$. For an actual wedge the squared line distance is $D_j^2=x^2+(x+3y)^2/8$ by the inverse Gram matrix. Thus $y\le D_j$. In the tree tests take $T$ equal to the slot's upper bound from Section 3.3 and impose the indicated lower bounds as well. Rotating the whole piece about the origin leaves its contribution invariant, so these two thresholds suffice.

With $|x|,|y|<r$ put $H=r^2-x^2$, $L=r^2-y^2$. Let $\operatorname{ac}$ be arccosine with argument clipped to $[-1,1]$. Define

$$
 b=\operatorname{ac}\frac{-x-3y}{\sqrt{8H}},\quad
 c=\operatorname{ac}\frac{-y-3x}{\sqrt{8L}},\quad
 g=\operatorname{ac}\frac{-r^2-3xy}{3\sqrt{HL}},\qquad
 B(v)=v-\sin v\cos v .
$$

Then

$$
 \begin{aligned}
 2\pi F_r &= \pi-g+(xb+yc)/r,\\
 2\pi V_r &= r^3(2\pi F_r)+(xH B(b)+yL B(c))/2,\\
 2\pi\,\partial_x F_r &= b/r,\qquad
 2\pi\,\partial_x V_r=3H B(b)/2.
 \end{aligned}
$$

Swap $x,y$ for the other partials. To see the area formula when the two circles cross, apply Gauss–Bonnet on the sphere. The two latitude arcs have half-angles $b,c$ by direct projection. Their signed geodesic curvature integrals are $-2xb/r,-2yc/r$ for the retained sides. The two exterior turns are each $g$ by the dot product of the outward normals projected onto the tangent plane. Subtract these curvature and turn terms from $2\pi$ to get the solid angle. With no crossings the formula reduces by clipping to the empty set, one cap, or the sphere minus two disjoint excluded caps. In the first case $b=c=0,g=\pi$, in the second $b,c$ are $0,\pi$ in some order and $g=0$, and in the third $b=c=g=\pi$. Tangencies follow by continuity.

The volume formula is the divergence theorem for the field $X$ with divergence 3. The two planar areas are circular segments $H B(b)$ and $L B(c)$ with signed distances $x,y$. The derivatives follow from the area within a latitude strip and the area of a planar slice. If either threshold is at most $-r$ the intersection has zero volume and surface fraction. A threshold at least $r$ drops out, leaving the cap formulas or the full ball. Derivatives need hold only almost everywhere on segments parallel to the axes. Both measures are Lipschitz in each threshold by the full strip and disk bounds. The formulas for the $x$ derivatives when $|x|<r$ apply also when $|y|\ge r$ by the same clipping of $b$.

### 3.5. Certification of the table

The verifier visits closed rectangles in $(x,y)$ for each rank. Use $x\in[-T,0]$, $y\in[-T,H]$ for a wedge (take $H=1$ in Section 3.2), or the single value $y=1$ for a cap. Trim using $x\le y$. For a rectangle $[x_0,x_1]\times[y_0,y_1]$, the nearest-distance formula is decreasing in both variables on $x\le0$, so its extrema are bounded by evaluation at $(x_1,y_1)$ and $(x_0,y_0)$. Reject rectangles outside the required distance range. For a wedge bound the two squares in $D_j^2$ separately, using the interval $[x_0+3y_0,x_1+3y_1]$ for the second linear form. Reject only if the resulting interval misses the allowed range.

At each surviving rectangle evaluate $2\pi J$ at a central grid point and include the linear correction of Section 3.3 when present. For clarity, with integer grid coordinates $X,Y$, the additional term to subtract in scaled units is $2\pi S (a_x X+a_y Y)/(1000 W C)$, where $W=10^7$ and the program uses `ax` and `ay` for $a_x,a_y$. It rounds down the subtrahend by replacing $\pi S z$ by $\mathrm{PI}\,z-|z|$ for the signed numerator $z=a_x X+a_y Y$. The constant gradient terms are enclosed in the same manner using $\mathrm{PI}\pm1$ and outward integer divisions. Bound both partial derivatives throughout the rectangle and add the maximum possible increase along the two coordinate segments from that point. For each volume weight in the final slot subtract a lower bound for its core term multiplied by $2\pi$, using the larger of the band minimum and the nearest distance at $(x_1,y_1)$ rounded down to the coordinate grid, capped at its radius $l_k$. If the upper bound does not yet pass, split the longer coordinate and repeat on both closed halves. Open gaps between grid points are covered by the derivative bounds. An unresolved rectangle below the minimum subdivision size causes rejection.

For the $x$ partial intersect the $x$ interval with $[-r,r]$. The function $B$ is increasing because $B'(v)=2\sin^2 v$. Evaluate the lower and upper angle bounds by maximizing and minimizing the cosine argument for $b$. For a positive numerator its maximum uses the smallest denominator, and for a negative numerator its maximum uses the largest. The minimum follows the reverse rule. Using the full range of $H$ with these bounds encloses both derivatives. Include zero if the interval touches the exterior. When the denominator bound is zero, use the appropriate clipped endpoint according to sign, including zero angle for a zero numerator in the lower bound. The $y$ partial is handled symmetrically.

**Integer rounding.** Coordinates use units of $1/C$, $C=10^8$, so every input endpoint and probe radius is exact. Angles, $2\pi$ times the measures, and their scaled derivative bounds use units of $1/S$, $S=10^{12}$. The integer PI differs from $\pi S$ by less than 1 as checked via the alternating series in the program.

- For an unclipped cosine $n/\sqrt m$, compute the acute reference angle from an arctangent of the smaller of $\sqrt{m-n^2}/|n|$ and its reciprocal. Square roots and divisions round this argument down within one unit using integer square root. The zero numerator and the clipped cases are treated directly.
- The arctangent table on $k/32$ is computed with 24 terms, after subtracting $\pi/4$ by the addition formula if the argument exceeds $1/2$. The omitted term is below one unit, so the rounded table error is below 3 units. The residual tangent after subtracting the closest lower tabulated angle has size at most $1/32$. It is rounded down within one unit. The degree-7 alternating series has error at most $S/(9\cdot32^9)<1$ in scaled units. Rounding its squared argument costs less than one further unit because the polynomial in that square has derivative bounded by 1 there. The three integer term divisions cost at most three units. Using the unit Lipschitz bound for arctangent and allowing for quadrant changes gives less than 20 units total.
- For an unclipped argument, $\sin b\cos b=n\sqrt{m-n^2}/m$. The rounded radical and signed integer division together cost at most two units since $|n|/m\le1$. Thus 25 units cover the angle or segment factor. Derivative endpoints are padded by 100 units before scaling by the remaining nonnegative factors. All subsequent divisions for bounds round outwards, including when a signed term is subtracted.
- Each surface value costs less than 80 units from the formula since $|x|/r,|y|/r\le1$. Each solid value costs less than 110 since $r\le1$ and the coefficients of the two segment factors have absolute value at most $1/2$ each. The unit volume term and at most 24 additional terms with sum of weights below or equal to 64, plus integer divisions, are covered by the added 40,000 units. When subtracting core credit the program uses PI minus one and rounds the credit down. For a signed integer table entry $b$ it uses $\mathrm{PI}\, b-|b|$ as a lower bound for $\pi S b$ before dividing by $10^7$.

## 4. A joint bound on surface coverage and volume

For a single piece in the unit ball let $F$ be its fraction of the sphere and $V$ its fraction of the ball. Use the quantity

$$
 Q=F-\tfrac23 V .
$$

For an entire packing of pieces with uncovered volume fraction $e$, the sum of these quantities is at most $1/3+2e/3$, since the covered fractions of the sphere sum to at most 1.

**Claim.** Each cap or wedge excluding the origin from its interior has $Q\ge0$. If it meets the concentric ball of radius $t\le 1$, then

$$
 Q\ge \min(0.0648,\ E(t)),\qquad
 E(t)=\frac{\alpha}{3}
 -0.05002\big(1-(1-t^2)^{3/2}\big)
 -0.0321t^3+0.01249t^4 . \tag{4}
$$

The centered wedge has $Q=\alpha/3$. The next three steps prove the claim, including the case when a wedge meets the ball but its edge misses.

### 4.1. The closest point lies on the edge

Project along the edge onto the unit disk. In the disk, with radial variable $r$, the signed density for $Q$ relative to planar area is

$$
 \frac1{2\pi}\left(\frac1{\sqrt{1-r^2}}-2\sqrt{1-r^2}\right).
$$

Indeed the sphere projects in two sheets and the ball has chord length $2\sqrt{1-r^2}$. In the disk let $P$ be the vertex of the projected sector and $d=|P|<1$. If $P$ is closest to zero, every unit ray direction $v$ of that sector has $z=P\cdot v\ge0$. On the ray at distance $s$ from $P$ put $u=\sqrt{s^2+2zs}$ and $H=\sqrt{1-d^2}$. Then $r^2=d^2+u^2$. Apart from the constant $1/(2\pi)$, the contribution per unit angle equals

$$
 I(z)=\int_0^H K(u)u\left(1-\frac{z}{\sqrt{u^2+z^2}}\right)du,\qquad
 K(u)=\frac1{\sqrt{H^2-u^2}}-2\sqrt{H^2-u^2}.
$$

The increasing function $K$ has integral $\pi(1-H^2)/2\ge0$. Its integral against any nonnegative increasing bounded weight is therefore nonnegative, by splitting at its sign change or by the integral Chebyshev inequality. The weight in $I$ has this property, so $I\ge0$. Also, for $z>0$,

$$
 -I'(z)=\int_0^H K(u)\frac{u^3}{(u^2+z^2)^{3/2}}\,du\ge0
$$

by the same observation. The derivative is justified by domination by $|K|$, and $I$ extends continuously to zero. Thus the contribution increases with the absolute angle from the outward radial direction $P/d$. Among intervals of length $\theta$ in the allowed semicircle it is smallest for the interval symmetric about $P/d$. This follows by moving an off-center interval toward its center of symmetry and comparing its two ends. The case $d=0$ is immediate from rotation symmetry.

### 4.2. Evaluate the symmetric lower bound

Write the general wedge inequalities as $n_1\cdot U\le x$, $n_2\cdot U\le y$ with $n_1\cdot n_2=\gamma=-1/3$. Put $\sigma=\sqrt{1-\gamma^2}$ and $Z=\sqrt{1-(x^2-2\gamma xy+y^2)/\sigma^2}$. When the edge crosses the open ball put

$$
 b_x=\arccos\frac{\gamma x-y}{\sigma\sqrt{1-x^2}},
 \qquad b_y=\arccos\frac{\gamma y-x}{\sigma\sqrt{1-y^2}} .
$$

The partial derivative of $F$ with respect to $x$ is $b_x/(2\pi)$ by the uniform latitude coordinate in Section 2. The corresponding derivative of $V$ is the normalized area of a circular segment, $3(1-x^2)(b_x-\sin b_x\cos b_x)/(4\pi)$. This follows by subtracting the signed triangle area from a sector of angle $2b_x$. Since $\sin b_x=Z/\sqrt{1-x^2}$,

$$
 2\pi Q_x=x^2 b_x+(\gamma x-y)Z/\sigma,\qquad
 2\pi Q_y=y^2 b_y+(\gamma y-x)Z/\sigma . \tag{5}
$$

For the symmetric outward sector at distance $d$, both thresholds are $-d/\sqrt3$. Denote its value by $Q_*(d)$. Substitution gives

$$
 Q_*'(d)=-\frac{\sqrt2}{3\pi}d\sqrt{1-d^2}
 -\frac{d^2}{3\sqrt3\pi}\arccos
 \frac{\sqrt{2/3}\,d}{\sqrt{1-d^2/3}} .
$$

Bound the arccosine above by $\pi/2-\sqrt{2/3}\,d$ using $\arcsin u\ge u$. Integrating from zero yields

$$
 Q_*(d)\ge \frac{\alpha}{3}
 -\frac{\sqrt2}{9\pi}\big(1-(1-d^2)^{3/2}\big)
 -\frac{d^3}{18\sqrt3}+\frac{\sqrt2}{36\pi}d^4
 \ge E(d).
$$

The checker verifies the three outward roundings. $E$ is decreasing on $[0,1]$, so $E(d)\ge E(t)$ for $d\le t$. Nonnegativity follows independently from Section 4.1.

### 4.3. The closest point lies on a face

Choose that face first, so $x=-a$ with $0\le a<1$, and the normal foot satisfies the other inequality, $y\ge a/3$. At $y=a/3$ the closest point lies on the edge, at distance $a$. As $y$ increases from $a/3$ to $a/3+\sigma\sqrt{1-a^2}$ use (5). Beyond that endpoint the edge no longer cuts the ball. On each plane $n_2\cdot U=y$ its disk in the ball is then either wholly in or wholly out of the first halfspace. Thus $Q_y$ is either $y^2/2$ (the full disk and full latitude) or zero until $y=1$, after which $Q$ is constant. This covers the possibility that the second condition still cuts off a separate cap. All functions are continuous at tangencies.

It remains to control the range of (5). For $y\le3a$ the derivative $Q_y$ is nonnegative. For $y\ge3a$ we have $b_y\ge\pi/2$ and $Z\le1$, whence

$$
 2\pi Q_y\ge \pi y^2/2-y/\sqrt8 .
$$

This is nonnegative for $y\ge k=1/(\pi\sqrt2)<0.226$. On the only remaining range $3a\le y\le k$, compare to $x=0$. Throughout $-a\le x\le0$ we have $Z>0.96$ by squaring, and

$$
 2\pi Q_x\le \pi |x|^2-(8/3)|x|\,(0.96)\le0,
$$

since $y\ge3|x|$ and $\sigma<1$. Hence $Q(-a,y)\ge Q(0,y)$. Integrating the preceding lower bound for $Q_y$ at $a=0$ from zero to the minimum of its primitive at $k$ gives

$$
 Q(0,y)\ge \alpha/3-k^3/24>0.0648 .
$$

Consequently the value is always at least $\min(Q_*(a),0.0648)$, using Section 4.1 at $y=a/3$. A cap alone is included by taking $y=1$. This proves the claim.

### 4.4. Tradeoff between two void volumes

First take a ball of radius $R$ cut only by wedges and caps, with one centered wedge. Use units of $R$. Put
$$
 (t_1,\ldots,t_5)=(0.0974,0.1346,0.2101,0.3600,0.7160),
 \qquad \varepsilon=0.0007413,\qquad \lambda=0.014 .
$$
Write $U(s)$ for the void volume in the ball of radius $s$ divided by the volume of the **unit** ball. We will prove
$$
 (1-\lambda)U(t_5)+\lambda U(1)\ge\varepsilon. \tag{6}
$$
This follows by monotonicity if $U(t_5)\ge\varepsilon$. Otherwise take any $z$ with $U(t_5)/\varepsilon<z\le1$. More than $j$ pieces must meet the open ball of radius $t_j z^{1/3}$ for each $j=1,\ldots,5$. Otherwise Section 3 gives $U(t_5)\ge\delta_j t_j^3 z\ge\varepsilon z$. Starting with the centered wedge, select one new piece at each radius. The smaller $z$ is, the closer these pieces come to the center.

Here is the quantitative gain. Write $E_0$ for (4) with $\alpha$ replaced by its lower bound $0.1959132$, and put
$$
 d_j=\min(0.0648,E_0(t_j)),\quad
 b_j=0.05002t_j^2\sqrt{1-t_j^2}+0.0321t_j^3-\tfrac43\,0.01249t_j^4 .
$$
Then $E_0(t_j z^{1/3})\ge E_0(t_j)+b_j(1-z)$. Indeed the increment of the power $3/2$ in $(1-t_j^2 z^{2/3})^{3/2}$ is at least $\frac32\sqrt{1-t_j^2}\,t_j^2(1-z^{2/3})$, and $1-z^{2/3}\ge\frac23(1-z)$. For the quartic term use $1-z^{4/3}\le\frac43(1-z)$. All $b_j$ are nonnegative. The score after taking the minimum with $0.0648$ is therefore at least $d_j+\min(0.0648-d_j,b_j)(1-z)$.

The checker bounds $d_j$ and $b_j$ from below by rounding the radical down. Denote the rounded values by $\tilde d_j,\tilde b_j$. The same score bound holds with these values, since its right hand side is nondecreasing in both arguments. The checker finds
$$
 C=0.1959132/3+\sum_j\tilde d_j-1/3>0.00058647>2\varepsilon/3,\qquad
 G=\sum_j\min(0.0648-\tilde d_j,\tilde b_j)>0.03615 .
$$
Every other piece has nonnegative score. Hence $2U(1)/3\ge C+G(1-z)$ by summing the six scores. Let $z$ decrease to $U(t_5)/\varepsilon$. Since $3\lambda G/2>(1-\lambda)\varepsilon$, this gives (6). Only the outer ball incurs the larger overlap cost below, so the small value of $\lambda$ helps in counting.

### 4.5. Shift the vertex exclusion regions

Here we extend (6) to a ball where a third plane can cut. Take $R=0.864r$ with $4R<\sqrt{2/3}$. For each packing vertex $v$, let $e$ be the unit vector along the altitude **into** its tetrahedron. Assume the measuring center is at distance greater than $r$ from every shifted point $v+0.44R e$. Assume also that the starting tetrahedron supplies a centered wedge. These are the hypotheses used in Section 5.

Use units of $R$ with measuring center zero, and write $d=0.44$, $k=1/0.864$, $t=t_5$. Consider any tetrahedron meeting the open ball. Its four inward signed distances at the center sum to the altitude divided by $R$, by barycentric coordinates. The largest exceeds 1. Drop that condition throughout the measuring ball. Order the others as $-a\le b\le c$, with $0\le a<1$ since no body contains the origin in its interior. When $c\ge1$ we already have a cap or wedge. Suppose $c<1$.

Write $m_1,m_2,m_3$ for the inward unit normals in this order, and $v$ for the intersection vertex in the rescaled coordinates. Thus $m_i\cdot(-v)$ are $-a,b,c$. The sum of the three normals is $e$ and the off-diagonal dot products are $-1/3$. The inverse Gram matrix is $3/4$ times the identity plus $3/4$ times the all-ones matrix. Our assumption gives

$$
 G(a,b,c)=|v+d e|^2
 =\tfrac32(a^2+b^2+c^2-a(b+c)+bc)-2d(-a+b+c)+d^2 > k^2 .
$$

This is a convex quadratic. Denote the distance to the three-halfspace intersection by $s$. It is less than 1, so a nearest point lies where the fourth condition is inactive.

**Nearest points.** If $b\ge a/3$, the perpendicular foot on the first plane satisfies both other constraints and $s=a$. Otherwise the closest point for the first two constraints lies on their common line. Put $w=a-b$, and let $p$ be distance to that line. The axial coordinate $Z$ of zero measured from $v$ along the line in the direction entering the third halfspace is

$$
 p^2=\tfrac34w^2+\tfrac38(a+b)^2,\qquad
 Z=\sqrt{3/2}(c-w/2).
$$

Indeed the projection of $m_3$ onto the span of $m_1,m_2$ is $-(m_1+m_2)/2$, leaving an axial component of length $\sqrt{2/3}$. The expression for $p$ is the two-normal inverse Gram formula. Since $0\le a+b\le2w$ here,

$$
 2p/3\le w\le2p/\sqrt3.
$$

If $Z\ge0$, the edge foot satisfies the third inequality and $s=p$. If $Z<0$, the closest point is the vertex. To see this, the vector from the edge foot to zero belongs to the cone of the first two outward normals. The direction along the edge into the third halfspace is a positive combination of all three inward normals by the projection formula. Adding $Z$ times this direction thus puts $-v$ in the outward normal cone at $v$. In all edge calculations we have

$$
 G=p^2+Z^2-2d(\sqrt{2/3}Z-w/2)+d^2. \tag{7}
$$

### 4.6. Pieces meeting the inner ball

Suppose $s\le t$. A vertex as closest point would imply $|v+d e|\le t+d<k$. In the edge case with $b<a/3$ and $Z\ge0$, maximize (7) over $0\le Z\le\sqrt{3/2}(1-w/2)$ by convexity. At zero, $|v|=p\le t$ gives the same contradiction. At the other endpoint use $p\le t$, leaving the upper bound

$$
 t^2+\tfrac32(1-w/2)^2-2d(1-w)+d^2.
$$

This convex expression is less than $k^2$ at $w=0$ and $0.83$, which bracket $0\le w\le 2t/\sqrt3$. Thus every three-plane piece meeting the inner ball has $s=a$, $b\ge a/3$.

Moreover $c>t$. Otherwise $0\le a\le t$ and $b,c\in[a/3,t]$. Each pair of endpoint choices for $b,c$ is affine in $a$, so test the convex quadratic at those choices and $a=0,t$. All eight values are less than $k^2$. Every ball of radius at most $t$ therefore contains only wedges and caps, so the rank argument of Section 4.4 works there.

Assume $U(t)<\varepsilon$ as in that argument. For $a$ in each row of the following tables the checker proves $b+c>1+B_0$, and hence $b>B_0$. In fact on the square $[a/3,1]^2$ clipped by $b+c\le1+B_0$, the possible maximizing vertices up to exchange are $(a/3,a/3),(a/3,1),(B_0,1)$, since $a/3<B_0<1$. At both endpoints of the row in $a$ each gives $G<k^2$, which suffices by convexity.

**Shallow first plane.** Starting at zero the successive upper endpoints of $a$ and corresponding $B_0$ are

$$
 (0.075,0.419),\quad(0.185,0.460),\quad(0.275,0.520),\quad(0.335,0.550),\quad(0.360,0.570).
$$

Write $h$ for the upper endpoint and $u=B_0$. This piece cuts a pure cap at radius $u$, because $b>u$. All pieces there are caps or wedges as just shown. Putting aside this cap, we can still choose three other neighbors entering by $t_2,t_3,t_4$, respectively. Indeed each such smaller ball has at least $j$ neighbors by the rank argument, and removing the cap loses at most one. In units of the ball of radius $u$ the checker verifies

$$
 \alpha/3+(1-(h/u)^3)/6+
 \sum_{j=2}^4\max\{0,\min(0.0648,E(t_j/u))\}
 >1/3+2\varepsilon/(3u^3).
$$

This contradicts the score bound since $U(u)\le U(t)$. Hence $a>0.36$ in this case.

**Deeper first plane, still meeting the inner ball.** On the outer sphere start with the cap due to the first plane. Each other plane reduces its score by at most the **surface fraction** it removes, since removing interior volume increases the score at fixed surface fraction. The next table gives the upper endpoint of each successive row starting at $0.36$, the clearance parameter $B_0$, and an upper bound $f$ for the proportion of each removed latitude belonging to the first cap.

$$
\begin{array}{ccc}
0.40&0.560&0.455\\
0.45&0.545&0.426\\
0.50&0.525&0.398\\
0.55&0.510&0.372\\
0.60&0.500&0.348\\
0.65&0.490&0.324\\
0.68&0.460&0.300\\
0.70&0.440&0.285\\
0.716&0.430&0.275
\end{array}
$$

To see this, let $l,h$ be the lower and upper endpoints of a row. On a latitude at coordinate $u\ge B_0$ in either remaining outward normal, the first normal coordinate has mean $-u/3$ and amplitude $\sqrt{8/9}\sqrt{1-u^2}$. The proportion at coordinate at most $-a$ is at most $f$ provided

$$
 \frac{3l-u}{\sqrt{8(1-u^2)}}\ge\cos(\pi f).
$$

The numerator is positive. The squared minimum on $B_0\le u<1$ is $(3l-B_0)^2/(8(1-B_0^2))$ when $lB_0\ge1/3$, and $(9l^2-1)/8$ otherwise, by differentiation. The checker verifies the comparison by an upper Taylor bound on cosine. If the ratio exceeds 1 the relevant arc is empty.

Thus the actual $Q$ is at least

$$
 (1-h^3)/6 - f(2-b-c)/2 \ \ge\ (1-h^3)/6-f(1-B_0)/2 .
$$

The checker bounds this below by $E(l)>0$ in each row. A piece chosen at radius $t_j z^{1/3}$ has $l\le s=a\le t_j z^{1/3}$ so $E(l)\ge E(t_j z^{1/3})$. These are the required bounds for the selected pieces.

### 4.7. Three-plane pieces that miss the inner ball

It remains to prove $Q\ge0$, equivalently $V\le3F/2$, for each three-plane piece with $s>t$. We give the details since a single plane clipping a fiber can remove one of its two sphere endpoints.

**Vertex inside the closed unit ball.** The portion in the ball is swept out by rays from $v$ in the three-plane cone. On each ray with positive length $L$ in the ball, the contribution to $V$ per solid angle is $L^3/(4\pi)$, and the contribution to $F$ is at least $L^2/(4\pi)$ by radial projection from $v$. Both ends of the segment belong to the closed unit ball and their midpoint has norm at least $t$. Thus $L\le2\sqrt{1-t^2}<3/2$ by the parallelogram identity. This proves the claim, including a vertex on the sphere by using just the inward rays.

Now assume $|v|>1$, so the closest point is on a face or edge.

**Closest on a face.** Slice at $m_1\cdot X=u$ with $a\le u<1$. Write $B$ for the occupied fraction of the disk there and $P$ for the occupied fraction of its circumference. The other two inequalities give a planar wedge in the disk. We use $B\le2P$.

To verify this planar fact, rescale to a unit disk. If the wedge apex is in the disk, sweep rays from it as above. Area per angle is $L^2/2$ and circumference length per angle is at least $L$. The bound follows from $L\le2$ after normalizing by $\pi$ and $2\pi$. If the apex is outside, the two cutting chords cannot cross. For positive area, either there is a redundant constraint or the two excluded circular segments have disjoint interiors. Indeed each chord that bounds the intersection must lie on the retained side of the other line. For excluded half-angles $b_1,b_2$ use zero for a missing segment. Then $b_1+b_2\le\pi$ and

$$
 B=P+\frac{\sin(2b_1)+\sin(2b_2)}{2\pi},\qquad
 P=1-(b_1+b_2)/\pi .
$$

The numerator is at most $2\sin(b_1+b_2)\le2(\pi-b_1-b_2)$. This proves the planar bound, also trivial for an empty disk. The contributions per $du$ to $V,F$ are $3(1-u^2)B/4$ and $P/2$. Their ratio when defined is at most $3(1-u^2)\le3(1-t^2)<3/2$.

**Closest on an edge.** We have $Z\ge0$ and $s=p$. In fact $p>\sqrt3/2$. Otherwise $|v|^2=p^2+Z^2>1$ implies $Z>1/2$. Maximize (7) at $Z=1/2$ and $\sqrt{3/2}(1-w/2)$. At the first endpoint, $p^2\le3/4$ and $w\le1$ give $G\le1+d-0.816d+d^2<k^2$. At the other endpoint the expression

$$
 p^2+\tfrac32(1-w/2)^2-2d(1-w)+d^2
$$

is convex on $t\le p\le0.867$, $2p/3\le w\le1$. At all four vertices it is less than $k^2$. This contradicts the shifted clearance and proves the assertion.

Project along the edge line onto the unit disk. An occupied fiber at projected radius $u$ has $u\ge p$ by the two incident halfspaces. Its length is at most $2\sqrt{1-u^2}$, and at least one sphere endpoint survives, since only one further halfspace can cut the fiber. Per unit projected area its contributions to $V,F$ are thus bounded above by $3(2\sqrt{1-u^2})/(4\pi)$ and below by $1/(4\pi\sqrt{1-u^2})$, respectively. Their ratio is at most $6(1-u^2)\le3/2$.

This finishes the sign proof. Every selected piece meets the inner ball and satisfies the required rank bound, and every other piece has nonnegative score. Equation (6) now follows exactly as in Section 4.4.

## 5. Global charge to edge length

Work with a finite packing of $N$ regular unit tetrahedra. All lengths of edges are counted separately per body, including when two edges coincide. For levels $j=1,\ldots,340$ set

$$
 r_j=j/5000,\qquad m_j=\max(0.124,2.40r_j),\qquad R_j=0.864r_j .
$$

First we need a length estimate, used both to exclude vertices and to bound repeated counting.

### 5.1. Length within distance $r$ of an arbitrary point

Trim $m$ from both ends of each unit edge. We will use three tests indexed by $(M,t)$ where $m\ge Mr$ and we measure occupied area on the sphere of radius $H=tr$ about a test point $v$. Set $X=r/H$.

| Test | $M$ | $t$ | $g$ |
|---|---:|---:|---:|
| Shifted vertex | 2.40 | 2.59 | 0.164934 |
| Inner void ball | 2.94 | 3.15 | 0.174833 |
| Outer void ball | 2.11 | 2.24 | 0.154695 |

Then $2r<m<1/2$, $r<H$, $2H+2r<0.816$. Two trimmed adjacent edges on the same tetrahedron are separated by at least $m$ by the angle of $60^\circ$. Opposite edges have separation $1/\sqrt2$. Hence at most one trimmed edge per body comes within $r$ of a fixed point $v$.

For one such edge let $d=rz$ be the distance from $v$ to its infinite line and $b=\sqrt{1-z^2}$. Write $l$ for the length of this trimmed edge within distance $r$ of $v$, so $l\le2rb$. On the sphere of radius $H$ about $v$, first ignore the two faces not incident to the edge. By GEK Lemma 3.3 the remaining wedge covers fraction at least

$$
 G(Xz)=A-0.289Xz+0.075(Xz)^2,\qquad A=0.1959132<\alpha .
$$

This follows from the bound $\alpha-u/(2\sqrt3)+\sqrt2u^2/(6\pi)$ at $u=d/H$ since the edge line meets the closed concentric ball of radius $d$. Use continuity at equality. Take the tangent of $G(Xz)$ in $z$ at $k=0.289X/A$. This gives

$$
 G(Xz)\ge a-cz,\qquad a=A-0.075(Xk)^2,\quad c=0.289X-0.15X^2 k .
$$

Let $g$ be $\sqrt{a^2-c^2}$ rounded down to six decimal places, as in the table. By Cauchy–Schwarz $gb+cz\le a$. Consequently if neither remaining face cuts the sphere the covered fraction is at least $g l/(2r)$.

**Allowance for an end face.** At most one of the two other planes can cut the sphere. Their inward signed distances sum to $\sqrt{2/3}$ on the edge, and can decrease by at most $2r$ in total since $v$ is within $r$ of the edge. Both distances are positive because each is at least $\sqrt{2/3}\,m-r>0$.

If one plane cuts, put the origin at the endpoint opposite that plane. Use axial coordinate along the edge from this endpoint, and let $Y$ be the component of $v$ along the inward bisector of the wedge, perpendicular to the edge. The axial coordinate of $v$ can be written $m+ur$ with $u\ge-b$. The length fraction $l/(2r)$ is at most $(b+u)/2$ by imposing just the trim at this endpoint. The cutting plane has inward signed distance

$$
 q=\sqrt{2/3}(m+ur)-Y/\sqrt3
$$

at $v$. Indeed its unit inward normal has axial component $\sqrt{2/3}$ by the altitude and transverse component $-1/\sqrt3$ along the bisector by symmetry. The other two vertices project onto the edge midpoint, which also fixes the sign.

In Section 2 the linear term for this infinite wedge at radius $H$ is $Y/(2\sqrt3 H)$ because the sum of the two inward unit normals points along the bisector and has length $2/\sqrt3$. The absolute nonlinear correction is at most $(d/H)^2/(2\pi)$ by the integral representation. Removing the whole cap of fraction $(1-q/H)/2$ overestimates the loss. **The terms in $Y$ cancel.** Actual coverage is at least

$$
 A-1/2+0.408(m+ur)/H-0.16(r/H)^2 z^2 .
$$

**A cone at the end of an edge.** Put $w=b+u\ge0$. The axial coordinate $Z$ of $v$ satisfies

$$
 Z/r=m/r-b+w\ge M-1+z^2/2+w.
$$

The preceding end-face bound can fall below $gw/2$ when $w$ is small. In that case we use a cone of directions that is necessarily inside the tetrahedron up to the measuring sphere.

Let $P_0$ be the perpendicular foot of $v$ on the edge line. It is inside the edge segment since $m>r$ at both ends. From $P_0$ take rays inside the infinite wedge. A unit ray direction $U$ has scalar product with the inward end-face normal at least $\sqrt{2/3}(U_{\rm ax}-0.708)$ since the transverse normal component has length $1/\sqrt3$ and $0.708>1/\sqrt2$. The signed distance of $P_0$ from the end face is $\sqrt{2/3}Z$. If the ray reaches the measuring sphere at length $L$, the condition

$$
 U_{\rm ax}\ge0.708-Z/L
$$

therefore suffices. The other end plane does not cut the sphere and contains $v$ on its inward side.

**Split the directions by azimuth.** Write $a=U\cdot(v-P_0)$. For fixed azimuth around the edge, its sign is constant apart from the two poles, since $v-P_0$ is transverse. By the quadratic formula $L=a+\sqrt{H^2-d^2+a^2}$. For $a\le0$ use $H-d\le L\le H$. For $a>0$ use $\sqrt{H^2-d^2}\le L\le H+d$. This avoids combining the shortest possible projection with the longest possible ray when they point in different directions.

For any upper bound $c\in[-1,1]$ on the cutoff at fixed azimuth, axial coordinates at least $c$ occupy fraction $(1-c)/2$ at that azimuth. Mapping to the measuring sphere retains a factor at least $(L/H)^2$ pointwise. Indeed the map is one-to-one from the interior point $P_0$. For a ray reaching a surface element $dS$ with outward normal $\nu$, the solid angle at $P_0$ is $(U\cdot\nu)dS/L^2$, by perpendicular projection. Use $U\cdot\nu\le1$. The azimuths in the wedge comprise fraction $\alpha$ of a full turn, so a common lower bound for both signs, multiplied by $\alpha$, gives a lower bound on the covered fraction.

For clarity, the checker uses 100 closed intervals $[z_0,z_1]$ of length $0.01$ covering $[0,1]$. Put $B_0=M-1+z_0^2/2$. The earlier end-face bound minus $gw/2$ is at least

$$
 A-1/2+0.408 B_0/t-0.16(z_1/t)^2+
 (0.408/t-g/2)w.
$$

This is increasing. If it starts below zero we check the interval from 0 to the smaller of 2 and its zero. Respectively for the two azimuth classes use these pairs of upper cutoff and lower projection factor

$$
 (c,f)=\left(0.708-\frac{B_0+w}{t},(1-z_1/t)^2\right),
 \qquad
 \left(0.708-\frac{B_0+w}{t+z_1},1-(z_1/t)^2\right).
$$

For both pairs the checker verifies $-1\le c\le1$ and $A(1-c)f/2\ge gw/2$ at both endpoints. All comparisons are affine in $w$, so they hold throughout the interval. For $w>2$ the increasing bound is used if its zero is at most 2. If the zero exceeds 2, use the estimate at 2 with the actual axial coordinate at least as large, giving at least $g$ and hence at least $g l/(2r)$ since $l\le2r$. This completes the proof for all three tests.

If the bodies with affected edges can together cover at most fraction $p$ of this sphere, it follows that the total length in question is at most $2rp/g$. Boundaries shared by two bodies have zero spherical area.

### 5.2. Choosing a ball for each edge point

At level $j$ take $r=r_j$, $m=m_j$, $R=R_j$. Delete from the trimmed edges all points within distance $r$ of any shifted vertex $v+0.44R e$, with the altitude direction $e$ of Section 4.5. The body of this vertex cannot supply an affected edge. A point on one of its own trimmed edges is at least $m$ from the original vertex for incident edges, or $\sqrt3/2$ for nonincident edges, both greater than $r+0.44R$.

It also consumes at least fraction $0.054$ of the sphere about the shifted point with $H=2.59r$. Indeed the vertex directions into the body have spherical fraction $(3\alpha-1/2)/2$ by spherical excess. Every such unit direction makes dot product at least $\sqrt{2/3}$ with $e$. This holds on each of the three edge generators by the altitude, hence on positive combinations by the triangle inequality. The opposite face cannot cut the sphere since $H+0.44R$ is below the altitude. Write $D=0.44R/H<0.15$. Each of the vertex rays reaches this sphere after traveling a distance at least

$$
 H\left(D\sqrt{2/3}+\sqrt{1-D^2/3}\right)\ \ge\
 H(1+0.756 D).
$$

This follows by the quadratic formula and $\sqrt{1-x}\ge1-x$. By the same radial projection as in Section 5.1, their fraction of the measuring sphere is at least $(3\alpha-1/2)(1+0.756D)^2/2>0.054$.

Thus the affected edges together have at most $p=0.946$ of the sphere available. Even with repeated charges at the $4N$ vertices, surviving length is at least $N\ell_j$ where

$$
 \ell_j=6(1-2m)-8r(0.946)/0.164934>0 .
$$

For each survivor $x$ its own tetrahedron cuts the ball of radius $R$ in a centered wedge since the other two planes are at least $\sqrt{2/3}\,m>R$ away. No body contains $x$ in its interior. All shifted points are farther than $r$ from $x$, and $4R<\sqrt{2/3}$, so Sections 4.5–4.7 apply.

The surviving sets are nested decreasing even with the shift. For each vertex the exclusion ball has radius $r$ and its center moves on a fixed line at speed $0.44(0.864)<1$ per unit increase of $r$. Thus every earlier exclusion ball is contained in each later one. The trims are nondecreasing too. For each point surviving at least one level choose its largest surviving index $J(x)$. Telescoping with $R_0=0$ gives

$$
 \int R_{J(x)}^3\,dx
 \ge N\sum_{j=1}^{340}\ell_j(R_j^3-R_{j-1}^3)=NS ,
$$

where $dx$ is edge length. Indeed each increment is counted on precisely the survivors at level $j$.

### 5.3. Repeated counting of void

Let $R_*=R_{340}$, $\rho_*=t_5R_*$. Fix a void point $y$. All contributing edges have been trimmed by at least $0.124$. Apply Section 5.1 at $v=y$, $m=0.124$, $p=1$, with $r=\rho_*$ and $r=R_*$ separately. Denote the resulting coefficients by $g_s,g_l$. The total edge length whose chosen inner or outer balls contain $y$, with respective weights $1-\lambda,\lambda$ in (6), is at most

$$
 M=2(1-\lambda)\rho_*/g_s+2\lambda R_*/g_l .
$$

Integrate (6) in original units over edge points and exchange the integrals. All sets are measurable, with finitely many levels. The void in the $R_*$-neighborhood of the edges has volume at least $NS\varepsilon(4\pi/3)/M$. Dividing by the occupied volume $N\sqrt2/12$ gives a lower bound $\beta$ on the void-to-occupied ratio. The corresponding fraction of all space that must be empty, $\beta/(1+\beta)$, is greater than $1/45000$.

For an infinite packing take the finite subfamily meeting a ball of radius $L$. Finiteness follows from positive volume and bounded diameter. Its whole volume and all the void charged for this subfamily lie inside radius $L+1+R_*$. Only emptiness relative to the finite subfamily is needed for this comparison. Thus the original occupied volume inside radius $L$ is at most the enlarged ball's volume divided by $1+\beta$. The enlargement factor tends to 1 uniformly in the center. The same argument works for cubes. Taking the upper limit and supremum gives the claimed upper bound.

## 6. Reproduction and rounding

I selected the test measures by floating-point numerical optimization. The verifier takes them as rational witnesses and checks the two-variable inequalities over the entire threshold regions. It then checks the derivative estimates, the five radii, the joint surface and volume inequality, the three-plane cases, every trimming level, all three length estimates and the final ratio. In addition to the arctangent calculation of Section 3.5, I use alternating series for Machin's formula $\pi=16\arctan(1/5)-4\arctan(1/239)$ and cosines in the latitude bounds. Square roots are bounded by integer square roots or by squaring nonnegative bounds. The upper endpoint is rounded outward.

The program checks the arithmetic. The continuum arguments, geometry and passage to arbitrary packings require mathematical review.
