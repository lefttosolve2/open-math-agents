# Empty volume in packings of regular tetrahedra

I get the following interval for the supremal upper density, allowing arbitrary rotations and translations.

$$
\frac{4000}{4671}\ \le\ \phi_T\ \le\ \frac{39999}{40000}.
$$

The contribution is the upper endpoint. It gives a minimum void fraction of $1/40000$. This falls well short of the requested milestone of $0.01$. The lower endpoint is the published [Chen–Engel–Glotzer packing, Theorem 1](https://arxiv.org/abs/1001.0586), expressly allowed in the brief. No claim of optimality is made.

## Method and sources

I use the edge-ball framework of [Gravel, Elser and Kallus, arXiv:1008.2830](https://arxiv.org/pdf/1008.2830), abbreviated GEK. In particular I use their Lemma 3.3 and the reduction in the proof of Lemma 4.2. For three pieces I couple the displacements of the two neighbors and reduce the problem to a single-variable slice estimate. For four and five pieces, I rank the neighbors by their nearest distances. I use the covered fractions of a sphere and its ball together to treat distant edge lines. In the four-piece test I couple the neighbors to the one with the farthest edge line and use binary subdivisions with weighted tests on several concentric balls and spheres. For arbitrary numbers of neighbors I test the volume of a ball against surface fractions at several radii, including a larger sphere. The resulting lower bound uses just the void in the smaller ball. Each inner ball receives credit for the void in the region that the final neighbor cannot reach. A two-variable interval calculation covers all possible orientations and offsets. I move the regions excluded around the vertices toward the interiors of their tetrahedra. A separate argument for the three-plane case allows larger measuring balls with that shifted clearance. Finally I integrate over edge length, using cancellation of transverse displacements and a separate cone of directions to handle spheres cut by a face at the end of an edge.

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
- Each surface value costs less than 80 units from the formula since $|x|/r,|y|/r\le1$. Each solid value costs less than 110 since $r\le1$ and the coefficients of the two segment factors have absolute value at most $1/2$ each. The leading volume term and at most 24 additional terms with sum of weights below or equal to 64, plus integer divisions, are covered by the added 40,000 units. When subtracting core credit the program uses PI minus one and rounds the credit down. For a signed integer table entry $b$ it uses $\mathrm{PI}\, b-|b|$ as a lower bound for $\pi S b$ before dividing by $10^7$.

## 4. A larger sphere bounding void in a smaller ball

Here there is no restriction on the number of neighboring tetrahedra. Take a measuring ball of radius $R=5r/6$ with $4R<\sqrt{2/3}$ for unit edges, and suppose its owner supplies a centered wedge. For each tetrahedron vertex $v$ let $e$ be the unit vector along the altitude **into** its tetrahedron. Assume the measuring center is farther than $r$ from every point $v+0.41R e$. These are the hypotheses used in Section 5.

Set the center to zero and work in units of $R$. Let $U(l)$ be uncovered volume up to radius $l$, divided by the volume of the **unit** ball. The claim is
$$
 U(t)\ \ge\ \varepsilon,\qquad
 t=0.790,\quad \varepsilon=0.000995 . \tag{3}
$$
In particular the larger sphere provides a constraint on coverage. We will only have to count overlap of the balls of radius $t$.

### 4.1. Geometry of an additional face

Use $d=0.41$ and $k=6/5$. Consider any tetrahedron meeting the open ball. Its four inward signed distances at the center sum to the altitude divided by $R$, by barycentric coordinates. The largest exceeds 1. Drop that condition throughout the measuring ball. Order the others as $-a\le b\le c$, with $0\le a<1$ since no body contains the origin in its interior. When $c\ge1$ we already have a cap or wedge. Suppose $c<1$.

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
 G=p^2+Z^2-2d(\sqrt{2/3}Z-w/2)+d^2. \tag{4}
$$

Suppose $s\le t$. If the closest point were the vertex then $|v+de|\le t+d=k$, impossible. In the edge case with $Z\ge0$, maximize (4) over $0\le Z\le\sqrt{3/2}(1-w/2)$ by convexity. At zero use $p\le t$ to get $|v+de|\le k$ as before. At the other endpoint the expression
$$
 p^2+\tfrac32(1-w/2)^2-2d(1-w)+d^2
$$
is convex in $p,w$. The checker verifies it is below $k^2$ on the vertices of the triangle $0\le p\le t$, $2p/3\le w\le1.155p$. This triangle contains the required range. Thus every three-plane piece under consideration has $s=a$ and $b\ge a/3$.

For each of the following intervals in $a$ we exclude $b\le B_0$ and $c\le C_0$ holding simultaneously.

| $a$ | $B_0$ | $C_0$ |
|---|---:|---:|
| $[0,.240]$ | .44 | 1 |
| $[.240,.398]$ | .55 | 1 |
| $[.398,.790]$ | .50 | 1 |
| $[.398,.790]$ | .75 | .85 |
| $[.398,.790]$ | .80 | .80 |
| $[0,.790]$ | .55 | .55 |

Indeed the checker verifies $G<k^2$ at both endpoints of $a$ with $b\in\{a/3,B_0\}$ and $c\in\{a/3,C_0\}$. Convexity first in $b,c$ and then along each resulting affine choice proves the exclusion. In particular $c>.55$ by the last row and $b\le c$. Out to radius .55 every body other than the owner is a wedge, a cap or absent.

As in Section 3.2 we may initially enlarge distant two-plane wedges in the **unit** ball to caps and delete swallowed pieces. This preserves the centered wedge and the geometric restrictions on all remaining three-plane pieces. The enlargement can only decrease $U(t)$. We perform it before making any selections below. At smaller radii we keep any two-plane pieces with both planes cutting even if their edge misses.

### 4.2. Testing a ranked list

Assume $U(t)<\varepsilon$. Write
$$
 (t_1,t_2,t_3,t_4,t_5)=(.108,.149,.232,.398,.790).
$$
For $i\le4$ at least $i$ neighbors enter the open ball of radius $t_i$. Otherwise the bounds $\delta_i$ with $i$ pieces from Sections 1–3 would give $U(t)\ge\delta_i t_i^3\ge\varepsilon$. This uses only radii below .55. We will justify the fifth rank after treating early three-plane pieces.

Here is the test used three times below. Normalize distances by the radius of the test ball and volumes by its volume. The leading volume is measured to $T\le1$, using the notation $F_l,V_l$ of Section 3.1. For each neighbor define
$$
 J=V_T-\sum_i p_iF_{r_i}-\sum_j q_jV_{l_j},
 \qquad K=T^3-\sum_i p_i-\sum_j q_j l_j^3 .
$$
All weights are nonnegative. The lists in the program have the same scaling as in Section 3.3. In the last selected slot only, use
$$
 J'=J-\delta\sum_j q_j\min(l_j,s)^3
$$
where $s$ is that slot's actual entry distance. Elsewhere set $J'=J$. In each use the open ball up to $\min(l_j,s)$ has the smaller piece count specified below, so its void is at least $\delta\min(l_j,s)^3$ in these units. If all unselected neighbors have $J\le0$, then void to $T$ is at least
$$
 (1-\alpha)K-\sum_{\text{selected}}J'. \tag{5}
$$
This follows by expanding the expression as in Section 3.1, since surface deficits are nonnegative and the stated core credits are valid. The verifier checks each upper bound for $J'$ by Section 3.5 with the leading volume and its derivatives evaluated at $T$ instead of one. There is no coupling penalty in these tests.

### 4.3. Ruling out early three-plane pieces

Consider a three-plane piece with $s=a\le.398$. By the first two rows of Section 4.1 it is a pure cap up to radius $r_0=.44$ if $a\le.240$, and up to $.55$ otherwise. In units of $r_0$ all other neighbors are wedges or caps. Put this designated cap first and take the three closest remaining neighbors in increasing entry order. Their distances are at most $t_2,t_3,t_4$ divided by $r_0$, because putting aside the cap loses at most one neighbor at any radius. Before the last of these enters, the owner, designated cap and two others give at most four pieces, so use $\delta=.0159$. The test uses $T=1$.

| $r_0$ | Cap distance at most | Three further distances at most | Rectangles | Lower bound after multiplication by $r_0^3$ |
|---:|---:|---|---:|---:|
| .44 | .546 | .339, .528, .905 | 1,115 | .001042943 |
| .55 | .724 | .271, .422, .724 | 709 | .001569662 |

Here and in the next test the bounds and weights are in the function called local_shell. For two-plane neighbors allow all thresholds $-s_{\max}\le x\le0$, $x\le y\le1$ subject to the entry bound. The option called restrict is false here, so there is no restriction on the line distance. A threshold above one can be dropped for a positive-volume piece and is covered by the cap test.

For all extra neighbors entering by .9 the verifier separately proves $J\le0$ on the full range. For more distant wedges project along the edge line, and for caps along any direction parallel to the plane. On an occupied fiber at projected radius $z$ the entire chord is occupied and $z\ge s>.9$. The normalized volume and sphere contributions per projected area are $3(2\sqrt{1-z^2})/(4\pi)$ and $2/(4\pi\sqrt{1-z^2})$, respectively. Their ratio $3(1-z^2)$ is below the weight on $F_1$ in both tests. All remaining subtractions have nonnegative weights. Thus (5) gives the tabulated bounds. Both exceed $\varepsilon$, contrary to $U(r_0)\le U(t)<\varepsilon$.

### 4.4. Five selected neighbors and arbitrary extra pieces

Every remaining three-plane piece meeting radius $t$ now has $a>.398$. The fifth row of Section 4.1 and $b\le c$ give $c>.80$, so even this piece is a wedge or cap up to $t$. The fifth entry bound follows since $\delta_5t^3\ge\varepsilon$. In unit coordinates take the five closest neighbors ordered by entry, $T=t$, and $\delta=.00202$. Before the fifth enters the ball contains at most five pieces counting the owner. All volume terms used for the credit have radii at most $t$.

For ordinary wedges and caps apply Section 3.5 with the line-distance bound of one following the preliminary reduction. The upper bounds for the five individual modified contributions in units of $10^{-7}$ are
$$
 -34736,\quad -34736,\quad -33795,\quad -30594,\quad -21449 .
$$
The first four can only be ordinary wedges and caps. For a three-plane piece in the fifth slot we need to correct only $F_1$, since every other measured radius is at most $t$. Use the two-plane formulas with $x=-a,y=b$ and bound the loss in $F_1$ from the third plane. On a latitude at coordinate $z\ge c$ in the third outward normal, the first inward coordinate has mean $z/3\le1/3<a$ and varies sinusoidally about that mean. At most half the latitude belongs to the first cap, so the loss is at most $(1-c)/4$.

If $b\le.75$ the table gives $b>.50,c>.85$. Otherwise use $b>.75,c>.80$. In the two checks called deep the checker uses $.398\le a\le.790$ and $b$ from the respective lower bound to one, without a line-distance restriction. The verifier tightens the required two-plane upper bound by the weight of $F_1$ times the respective loss allowance, rounded up. The nearest distance for the first two planes alone remains $a$. Thus the same fifth bound holds.

This fifth estimate applies individually to every further piece entering by $t$, because its proof uses only the range of that piece's parameters. Restoring the subtracted core term adds at most $.00202\sum_j q_j l_j^3$, which still leaves the bound negative. Only the actual fifth slot receives the credit in (5). Pieces farther away have $V_T=0$ and hence $J\le0$ directly. The 10,185 rectangles of the last test give a lower bound in (5) of at least $.000997875>\varepsilon$, a contradiction proving (3).

## 5. Global charge to edge length

Work with a finite packing of $N$ regular unit tetrahedra. All lengths of edges are counted separately per body, including when two edges coincide. For levels $j=1,\ldots,3440$ set

$$
 r_j=j/50000,\qquad m_j=\max(0.1214,2.33r_j),\qquad R_j=5r_j/6 .
$$

First we need a length estimate, used both to exclude vertices and to bound repeated counting.

### 5.1. Length within distance $r$ of an arbitrary point

Trim $m$ from both ends of each unit edge. We will use two tests indexed by $(M,t)$ where $m\ge Mr$ and we measure occupied area on the sphere of radius $H=tr$ about a test point $v$. Set $X=r/H$.

| Test | $M$ | $t$ | $g$ |
|---|---:|---:|---:|
| Shifted vertex | 2.33 | 2.51 | 0.162963 |
| Inner void ball | 2.68 | 2.89 | 0.170938 |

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

For both pairs the checker verifies $-1\le c\le1$ and $A(1-c)f/2\ge gw/2$ at both endpoints. All comparisons are affine in $w$, so they hold throughout the interval. For $w>2$ the increasing bound is used if its zero is at most 2. If the zero exceeds 2, use the estimate at 2 with the actual axial coordinate at least as large, giving at least $g$ and hence at least $g l/(2r)$ since $l\le2r$. This completes the proof for both tests.

If the bodies with affected edges can together cover at most fraction $p$ of this sphere, it follows that the total length in question is at most $2rp/g$. Boundaries shared by two bodies have zero spherical area.

### 5.2. Choosing a ball for each edge point

At level $j$ take $r=r_j$, $m=m_j$, $R=R_j$. Delete from the trimmed edges all points within distance $r$ of any shifted vertex $v+0.41R e$, with the altitude direction $e$ of Section 4.1. The body of this vertex cannot supply an affected edge. A point on one of its own trimmed edges is at least $m$ from the original vertex for incident edges, or $\sqrt3/2$ for nonincident edges, both greater than $r+0.41R$.

It also consumes at least fraction $0.0533$ of the sphere about the shifted point with $H=2.51r$. Indeed the vertex directions into the body have spherical fraction $(3\alpha-1/2)/2$ by spherical excess. Every such unit direction makes dot product at least $\sqrt{2/3}$ with $e$. This holds on each of the three edge generators by the altitude, hence on positive combinations by the triangle inequality. The opposite face cannot cut the sphere since $H+0.41R$ is below the altitude. Write $D=0.41R/H<0.15$. Each of the vertex rays reaches this sphere after traveling a distance at least

$$
 H\left(D\sqrt{2/3}+\sqrt{1-D^2/3}\right)\ \ge\
 H(1+0.756 D).
$$

This follows by the quadratic formula and $\sqrt{1-x}\ge1-x$. By the same radial projection as in Section 5.1, their fraction of the measuring sphere is at least $(3\alpha-1/2)(1+0.756D)^2/2>0.0533$.

Thus the affected edges together have at most $p=0.9467$ of the sphere available. Even with repeated charges at the $4N$ vertices, surviving length is at least $N\ell_j$ where

$$
 \ell_j=6(1-2m)-8r(0.9467)/0.162963>0 .
$$

For each survivor $x$ its own tetrahedron cuts the ball of radius $R$ in a centered wedge since the other two planes are at least $\sqrt{2/3}\,m>R$ away. No body contains $x$ in its interior. All shifted points are farther than $r$ from $x$, and $4R<\sqrt{2/3}$, so Section 4 applies.

The surviving sets are nested decreasing even with the shift. For each vertex the exclusion ball has radius $r$ and its center moves on a fixed line at speed $0.41(5/6)<1$ per unit increase of $r$. Thus every earlier exclusion ball is contained in each later one. The trims are nondecreasing too. For each point surviving at least one level choose its largest surviving index $J(x)$. Telescoping with $R_0=0$ gives

$$
 \int R_{J(x)}^3\,dx
 \ge N\sum_{j=1}^{3440}\ell_j(R_j^3-R_{j-1}^3)=NS ,
$$

where $dx$ is edge length. Indeed each increment is counted on precisely the survivors at level $j$.

### 5.3. Repeated counting of void

Let $R_*=R_{3440}$ and $\rho_*=0.790R_*$, using the inner radius factor of Section 4. Fix a void point $y$. All contributing edges have been trimmed by at least $0.1214$. Apply Section 5.1 at $v=y$, $m=0.1214$, $p=1$, with $r=\rho_*$. We have $m\ge2.68\rho_*$. The total edge length whose chosen balls of radius $tR_{J(x)}$ contain $y$ is at most
$$
 M=2\rho_*/0.170938 .
$$

Integrate (3) in original units over edge points and exchange the integrals. All sets are measurable, with finitely many levels. The void in the $R_*$-neighborhood of the edges has volume at least $NS\varepsilon(4\pi/3)/M$. Dividing by the occupied volume $N\sqrt2/12$ gives a lower bound $\beta$ on the void-to-occupied ratio. The corresponding fraction of all space that must be empty, $\beta/(1+\beta)$, is greater than $1/40000$.

For an infinite packing take the finite subfamily meeting a ball of radius $L$. Finiteness follows from positive volume and bounded diameter. Its whole volume and all the void charged for this subfamily lie inside radius $L+1+R_*$. Only emptiness relative to the finite subfamily is needed for this comparison. Thus the original occupied volume inside radius $L$ is at most the enlarged ball's volume divided by $1+\beta$. The enlargement factor tends to 1 uniformly in the center. The same argument works for cubes. Taking the upper limit and supremum gives the claimed upper bound.

## 6. Reproduction and rounding

I selected the test measures by floating-point numerical optimization. The verifier takes them as rational witnesses and checks the two-variable inequalities over the entire threshold regions. It then checks the derivative estimates, the five radii, the joint surface and volume inequality, the three-plane cases, every trimming level, both length estimates and the final ratio. In addition to the arctangent calculation of Section 3.5, I use alternating series for Machin's formula $\pi=16\arctan(1/5)-4\arctan(1/239)$ and cosine for the dihedral angle. Square roots are bounded by integer square roots or by squaring nonnegative bounds. The upper endpoint is rounded outward.

The program checks the arithmetic. The continuum arguments, geometry and passage to arbitrary packings require mathematical review.
