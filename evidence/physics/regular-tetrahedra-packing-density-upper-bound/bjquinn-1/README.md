# Empty volume in packings of regular tetrahedra

I get the following interval for the supremal upper density, allowing arbitrary rotations and translations.

$$
\frac{4000}{4671}\ \le\ \phi_T\ \le\ \frac{199999}{200000}.
$$

The contribution is the upper endpoint. It gives a minimum void fraction of $5\times10^{-6}$. This falls well short of the requested milestone of $0.01$. The lower endpoint is the published [Chen–Engel–Glotzer packing, Theorem 1](https://arxiv.org/abs/1001.0586), expressly allowed in the brief. No claim of optimality is made.

## Method and sources

I use the edge-ball framework of [Gravel, Elser and Kallus, arXiv:1008.2830](https://arxiv.org/pdf/1008.2830), abbreviated GEK. In particular I use their Lemmas 3.3 and 3.5 and the reduction in the proof of Lemma 4.2. For three pieces I couple the displacements of the two neighbors and reduce the problem to a single-variable slice estimate. For four and five pieces, I rank the neighbors by their nearest distances. I use the covered fractions of a sphere and its ball together to treat distant edge lines. For nearby lines I combine void in a shell with the extra void in an inner ball that the last neighbor cannot reach. A two-variable interval calculation covers all possible orientations and offsets. A separate argument treats the case of three cutting planes so we can use larger balls. Finally I integrate over edge length, using cancellation of transverse displacements and a separate cone of directions to handle spheres cut by a face at the end of an edge.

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
  (0.804,\ 0.304,\ 0.08,\ 0.0058,\ 0.0008).
$$

Throughout this section pieces are caps and wedges as in Section 1.

### 3.1. Order the pieces by nearest distance

Use induction for $n=4,5$. Suppose the void is smaller than $\delta_n$. There must be exactly $n$ pieces by the previous bound. Order the other $n-1$ pieces by distance $s_j$ from the origin after setting aside the centered wedge. Break ties arbitrarily.

| $n$ | $t_1,\ldots,t_{n-1}$ | $h$ | $u_1,\ldots,u_{n-1}$ |
|---|---|---|---|
| 4 | 0.194, 0.268, 0.417 | 0.85 | 0.229, 0.316, 0.491 |
| 5 | 0.100, 0.139, 0.216, 0.517 | 0.662 | 0.152, 0.210, 0.327, 0.781 |

Piece $j$ in the ordering must meet the open ball of radius $t_j$. Otherwise that ball contains at most $j$ positive-volume pieces, forcing void at least $\delta_j t_j^3\ge\delta_n$ in units of the full ball volume. All pieces thus meet the open ball of radius $h$. The $u_j$ are rounded up from $t_j/h$.

For a single piece let $F_r$ be its covered fraction of the sphere of radius $r$, and $V_r$ its volume inside radius $r$ **divided by the volume of the unit ball**. Take $V_0=0$. Use a shell of inner radius $l$ and sphere samples with nonnegative weights $p_i$ to form

$$
 J=V_1-V_l-\sum_i p_i F_{r_i},\qquad K=1-l^3-\sum_i p_i .
$$

The centered wedge contributes $\alpha K$. Since uncovered surface fractions are nonnegative, the shell void in units of the full ball volume is at least $(1-\alpha)K-\sum_{j=1}^{n-1} J_j$. This works also when $K<0$.

### 3.2. A cap or a distant edge line

If any neighbor is a cap or has its edge line farther than $h$, restrict to radius $h$. In the latter case replace that wedge by a cap as in GEK Lemma 4.2. Here are details to account for the other pieces. If one of the two defining planes does not cut this ball or is redundant, the wedge is already a cap there. Otherwise the two plane disks are disjoint, since the edge misses. Both disks must have relative interior on the boundary of the surviving wedge, so the two regions excluded by its planes inside the ball are disjoint. Retain the exclusion containing the origin in its closure, and fill the opposite excluded region. Any other piece lies on just one side, since its connected interior is disjoint from the wedge. Delete pieces swallowed by the enlargement. The centered wedge stays because its closure contains zero.

This cannot remove any piece in the configuration under consideration. If it did, the void in the original ball would be at least the void in the enlarged configuration at radius $h$, at least $\delta_{n-1} h^3>\delta_n$. The selected cap thus has some original rank $j$, with plane distance at most $t_j$. All other pieces retain their proximity bounds, without reordering.

In units of $h$ take $l=0$, with just one sphere sample of weight $p=1.42$ at radius 1. For the selected cap at plane distance $a\in[0,u_j]$ we have $J=C(a)-p(1-a)/2$. Use its maximum at the two endpoints by convexity. For each of the other ranks the following upper bounds on $J$ hold in **millionths**, verified in Sections 3.4–3.5. These include both caps and wedges.

| $n$ | Rank 1 | Rank 2 | Rank 3 | Rank 4 |
|---|---:|---:|---:|---:|
| 4 | −75600 | −75600 | −62000 | |
| 5 | −75000 | −75000 | −75000 | −23000 |

For every choice of the cap rank the checker applies these bounds to $h^3((1-\alpha)(1-p)-\sum J_j)$. This gives more than $\delta_n$ in the original volume units, a contradiction. Here $1-p<0$, so we use the **lower** bound on $\alpha$.

### 3.3. All edge lines within $h$

Now use the original unit ball. Write $s=s_{n-1}$ for the distance of the last piece. The open ball of radius $\min(l,s)$ contains at most $n-1$ pieces. Consequently **in addition to the shell** we can count a core void of at least $\delta_{n-1}\min(l,s)^3$. For radius zero take the additional term to be zero. To count it exactly once, replace just the final rank's $J$ by

$$
 J_{\mathrm{last}}^\prime=J_{\mathrm{last}}-\delta_{n-1}\min(l,s)^3 .
$$

The tests below use ordinary radii $l$ and bounds for $s$. In the sample column each pair means $(10000 r_i,10000 p_i)$. The final column gives upper bounds in millionths on the contributions by rank, with the final entry including the core subtraction.

| $n$ | Range of $s$ | $l$ | Samples | Upper bounds |
|---|---|---|---|---|
| 4 | $[0,0.417]$ | 0.60 | (6350,361), (7900,4389), (8000,2789) | 6130, 6280, 5970 |
| 5 | $[0,0.390]$ | 0.30 | (3200,93), (3650,144), (6600,6520), (6800,2094) | 17420, 17440, 17470, 17465 |
| 5 | $[0.390,0.450]$ | 0.41 | (4150,67), (4500,100), (6800,3550), (7150,4924) | 13220, 13280, 13405, 13135 |
| 5 | $[0.450,0.480]$ | 0.45 | (4500,75), (4900,137), (7150,4652), (7300,3669) | 10965, 11015, 11145, 10755 |
| 5 | $[0.480,0.517]$ | 0.50 | (5400,452), (7600,7924) | 7390, 7420, 7500, 6960 |

These ranges cover every possible $s$. In each row $K>0$. Subtracting the sum of the rank bounds in actual units from $(1-\alpha)K$ gives more than $\delta_n$. This proves the induction subject to the table checks below.

### 3.4. Formulas valid for the whole search region

Use thresholds $n_1\cdot X\le x$, $n_2\cdot X\le y$ with $x\le y$ and $n_1\cdot n_2=-1/3$. Since the origin is outside the interior we have $x\le0$. For a piece entering within distance $T$ we have $x\ge -T$. The nearest point is the perpendicular foot on the first face when $y\ge -x/3$. Otherwise the closest point lies on the line of intersection, since the second normal foot violates the first constraint for $x\le y$ in this case. Thus the squared distance is

$$
 s_j^2=x^2+\max(0,-x-3y)^2/8 .
$$

In Section 3.2 use $T=u_j$ and $y\le 1$. Replace larger second thresholds by 1 and use $y=1$ for a cap. In Section 3.3 use $T=t_j$ with the further restriction $9(x^2+y^2)+6xy\le8h^2$ from the inverse Gram matrix for the line distance. Thus $y\le h$. Enforce also the indicated band for the final rank. Rotating the whole piece about the origin leaves $J$ invariant, so these two thresholds suffice.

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

The verifier visits closed rectangles in $(x,y)$ for each rank. Use $x\in[-T,0]$, $y\in[-T,1]$ or $[-T,h]$ as specified above. Trim using $x\le y$. For a rectangle $[x_0,x_1]\times[y_0,y_1]$, the nearest-distance formula is decreasing in both variables on $x\le0$, so its extrema are bounded by evaluation at $(x_1,y_1)$ and $(x_0,y_0)$. Reject rectangles outside the required distance range. In Section 3.3 use also separate lower bounds on the squares and $\min(x_0 y_1,x_1 y_1)$ as a lower bound on $xy$ to reject rectangles entirely outside the line-distance ellipse.

At each surviving rectangle evaluate $2\pi J$ at a central grid point. Bound both partial derivatives throughout the rectangle and add the maximum possible increase along the two coordinate segments from that point. For the last rank in Section 3.3 subtract a lower bound for the core term multiplied by $2\pi$, using the larger of the band minimum and the nearest distance at $(x_1,y_1)$ rounded down to the coordinate grid, capped at $l$. If the upper bound does not yet pass, split the longer coordinate and repeat on both closed halves. Open gaps between grid points are covered by the derivative bounds. An unresolved rectangle below the minimum subdivision size causes rejection.

For the $x$ partial intersect the $x$ interval with $[-r,r]$. The function $B$ is increasing because $B'(v)=2\sin^2 v$. Evaluate the lower and upper angle bounds by maximizing and minimizing the cosine argument for $b$. For a positive numerator its maximum uses the smallest denominator, and for a negative numerator its maximum uses the largest. The minimum follows the reverse rule. Using the full range of $H$ with these bounds encloses both derivatives. Include zero if the interval touches the exterior. When the denominator bound is zero, use the appropriate clipped endpoint according to sign, including zero angle for a zero numerator in the lower bound. The $y$ partial is handled symmetrically.

**Integer rounding.** Coordinates use units of $1/C$, $C=10^8$, so every input endpoint and probe radius is exact. Angles, $2\pi$ times the measures, and their scaled derivative bounds use units of $1/S$, $S=10^{12}$. The integer PI differs from $\pi S$ by less than 1 as checked via the alternating series in the program.

- For an unclipped cosine $n/\sqrt m$, compute the acute reference angle from an arctangent of the smaller of $\sqrt{m-n^2}/|n|$ and its reciprocal. Square roots and divisions round this argument down within one unit using integer square root. The zero numerator and the clipped cases are treated directly.
- The arctangent table on $k/32$ is computed with 24 terms, after subtracting $\pi/4$ by the addition formula if the argument exceeds $1/2$. The omitted term is below one unit, so the rounded table error is below 3 units. The residual tangent after subtracting the closest lower tabulated angle has size at most $1/32$. It is rounded down within one unit. The degree-7 alternating series has error at most $S/(9\cdot32^9)<1$ in scaled units. Rounding its squared argument costs less than one further unit because the polynomial in that square has derivative bounded by 1 there. The three integer term divisions cost at most three units. Using the unit Lipschitz bound for arctangent and allowing for quadrant changes gives less than 20 units total.
- For an unclipped argument, $\sin b\cos b=n\sqrt{m-n^2}/m$. The rounded radical and signed integer division together cost at most two units since $|n|/m\le1$. Thus 25 units cover the angle or segment factor. Derivative endpoints are padded by 100 units before scaling by the remaining nonnegative factors. All subsequent divisions for bounds round outwards, including when a signed term is subtracted.
- Each surface value costs less than 80 units from the formula since $|x|/r,|y|/r\le1$. Each solid value costs less than 110 since $r\le1$ and the coefficients of the two segment factors have absolute value at most $1/2$ each. Two solid values and up to five surface samples with total weight at most 1.5, plus integer divisions, are covered by the added 1,000 units. When subtracting core credit the program uses PI minus one and rounds the credit down. For a signed table entry $b$ in millionths it uses $\mathrm{PI}\, b-|b|$ as a lower bound for $\pi S b$.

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

### 4.4. Forcing a choice between two void volumes

Take a ball of radius $R$ cut only by wedges and caps, with one centered wedge. Use units of $R$. Put

$$
 (t_1,\ldots,t_5)=(0.0712,0.0985,0.1537,0.3685,0.7131),
 \quad \varepsilon=0.00029,\quad \eta=0.0043 .
$$

Write $U(s)$ for the void volume in the ball of radius $s$ divided by the volume of the **unit** ball. Suppose $U(t_5)<\varepsilon$. More than $j$ pieces must meet the open ball of radius $t_j$ for each $j=1,\dots,5$. Otherwise the at-most-$j$ bound $\delta_j$ of Section 3 would give $U(t_j)\ge\delta_j t_j^3\ge\varepsilon$. Starting with the centered wedge, select one new piece at each radius. These six pieces have total $Q$ at least

$$
 \alpha/3+\sum_{j=1}^5\min(0.0648,E(t_j))
 >1/3+0.0029558>1/3+2\eta/3.
$$

Every other piece contributes nonnegatively. The upper bound at the start of Section 4 forces $U(1)>\eta$. With $\lambda=\varepsilon/\eta$ we have in either case

$$
 (1-\lambda)U(t_5)+\lambda U(1)\ge\varepsilon. \tag{6}
$$

If $U(t_5)\ge\varepsilon$, use monotonicity. Otherwise the second term suffices.

### 4.5. Enlarging the ball even when three planes can cut it

We will use (6) with a centered wedge in a ball of radius $R=0.675r$ when every packing vertex is farther than $r$ from the center and $4R<\sqrt{2/3}$. I claim that (6) still holds under these weaker hypotheses. It suffices to assume $U(t_5)<\varepsilon$, since otherwise (6) is immediate. All distances in this subsection are in units of $R$.

Consider a unit tetrahedron meeting the open ball. Its four inward signed distances at the ball center add to the tetrahedron altitude divided by $R$, by barycentric coordinates. Thus the largest distance exceeds 1. If the third smallest distance is at least 1 we already have a cap or wedge. Otherwise order the first three distances as $-a\le b\le c<1$. No solid contains the center in its interior, so $0\le a<1$.

The three planes meet at a tetrahedron vertex. The squared distance to this vertex is $3/2$ times

$$
 D(a,b,c)=a^2+b^2+c^2-a(b+c)+bc .
$$

Indeed the outward normals have Gram matrix with diagonal 1 and off-diagonal $-1/3$, whose inverse is $3/4$ times the identity plus $3/4$ times the all-ones matrix. The vertex clearance gives $D>2/(3\cdot0.675^2)>1.463$.

**Signs of the thresholds.** If all three are nonpositive, the sum of their absolute values is at most 1. Sum the three plane inequalities at a point of the tetrahedron inside the ball and use the fact that the three outward normals sum to a unit vector. This gives $D\le1$. If $b=-d\le0\le c$, meeting the first two halfspaces in the ball requires $a^2+d^2+2ad/3\le8/9$. Indeed the two prescribed outward projections must be at most $-a,-d$, and the inverse two-normal Gram matrix gives this minimum norm constraint. It implies $ad\le1/3$ and $a^2+d^2+ad\le1$. This last sum is also at most $a+d$, using $(a+d)^2$ when $a+d\le1$. Evaluating $D$ at $c=0,1$ and using convexity again gives $D\le1$. Thus $0<b\le c<1$.

**Clearance test.** Each row below specifies an interval of $a$ and a number $B_0$. The checker verifies

$$
 D(a,B_0,1)<1.463
$$

at both endpoints. It follows that $b+c>1+B_0$ and therefore $b>B_0$. Indeed on the polygon $0\le b,c\le1$, $b+c\le1+B_0$, convexity gives a maximum at a vertex. The only possibilities besides the two permutations of $(B_0,1)$ have $D\le1$. Convexity in $a$ permits checking only interval endpoints.

**Shallow first plane.** For the first seven rows the following pairs give the successive upper endpoints of $a$, starting at zero, and the corresponding $B_0=s$:

$$
 \begin{array}{cccc}
(0.04,0.343),&(0.10,0.374),&(0.17,0.418),&(0.24,0.465),\\
(0.30,0.508),&(0.34,0.541),&(0.36,0.560).\end{array}
$$

At radius $s$ this body cuts a pure cap because $b>s$. All bodies in this smaller ball cut only caps and wedges by GEK Lemma 3.5, since $3(0.675)s<\sqrt2$. Apply the Section 3 proximity argument to the $t_j<s$. At each such radius at least $j$ pieces besides the centered wedge have entered, since $U(t_5)<\varepsilon$. On setting aside the particular cap, at least $j-1$ others remain. Thus for $j=2,3,\ldots$ with $t_j<s$ one can select a different such piece at each radius.

In units of the ball of radius $s$, a cap at distance $a/s$ has $Q=(1-(a/s)^3)/6$ by the cap formulas. With $h$ the upper endpoint of the row the checker verifies

$$
 \alpha/3+(1-(h/s)^3)/6+
 \sum_{j\ge2,\ t_j<s}\max\{0,\min(0.0648,E(t_j/s))\}
 >1/3+2\varepsilon/(3s^3).
$$

This contradicts the upper bound on the sum of the scores because $U(s)\le U(t_5)<\varepsilon$. Consequently $a>0.36$ whenever the third plane cuts.

**Consequences for the inner balls.** No body that meets the open ball of radius $t_5$ can have $c<t_5$. Indeed that would require $0.36\le a\le t_5$ and $0\le b,c\le t_5$. The checker bounds $D$ at all eight box corners, giving a contradiction by convexity. Hence all the balls used to require the five additional pieces in Section 4.4 still have only caps and wedges.

**Deeper first plane.** On the outer sphere, start with the cap due to the first plane. The two other planes can reduce its score by at most the **surface fraction** removed from this cap, since removing interior volume increases the score at fixed surface fraction. In the next eight rows the entries are the successive upper endpoints of $a$ starting at $0.36$, the clearance parameter $B_0$, and an upper bound $f$ on the fraction of each removed latitude that belongs to the first cap.

$$
\begin{array}{ccc}
0.40&0.559&0.455\\
0.50&0.578&0.426\\
0.60&0.617&0.375\\
0.70&0.648&0.333\\
0.80&0.670&0.270\\
0.88&0.679&0.200\\
0.94&0.672&0.120\\
1&0.664&0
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

The last bound is nonnegative in every row and at least $E(l)$ whenever $l\le t_5$. A piece selected at a radius $t_j$ has $l\le a\le t_j$, so $E(l)\ge E(t_j)$. All the lower bounds used on the outer sphere in Section 4.4 therefore remain valid. This proves (6) for the enlarged ball.

## 5. Global charge to edge length

Work with a finite packing of $N$ regular unit tetrahedra. All lengths of edges are counted separately per body, including when two edges coincide. For levels $j=1,\ldots,332$ set

$$
 r_j=j/5000,\qquad m_j=\max(0.12,2.6r_j),\qquad R_j=0.675r_j .
$$

First we need a length estimate, used both to exclude vertices and to bound repeated counting.

### 5.1. Length within distance $r$ of an arbitrary point

Trim $m$ from both ends of each unit edge. For the values of $r,m$ used in the checker set

$$
 H=2.65r\ \text{for vertex tests},\quad H=\min(4r,1.34(m-r))\ \text{for void tests},\quad X=r/H .
$$

Then $2r<m<1/2$, $r<H$, $2H+2r<0.816$. Two trimmed adjacent edges on the same tetrahedron are separated by at least $m$ by the angle of $60^\circ$. Opposite edges have separation $1/\sqrt2$. Hence at most one trimmed edge per body comes within $r$ of a fixed point $v$.

For one such edge let $d=rz$ be the distance from $v$ to its infinite line and $b=\sqrt{1-z^2}$. Write $l$ for the length of this trimmed edge within distance $r$ of $v$, so $l\le2rb$. On the sphere of radius $H$ about $v$, first ignore the two faces not incident to the edge. By GEK Lemma 3.3 the remaining wedge covers fraction at least

$$
 G(Xz)=A-0.289Xz+0.075(Xz)^2,\qquad A=0.1959132<\alpha .
$$

This follows from the bound $\alpha-u/(2\sqrt3)+\sqrt2u^2/(6\pi)$ at $u=d/H$ since the edge line meets the closed concentric ball of radius $d$. Use continuity at equality. Take the tangent of $G(Xz)$ in $z$ at $k=0.289X/A$. This gives

$$
 G(Xz)\ge a-cz,\qquad a=A-0.075(Xk)^2,\quad c=0.289X-0.15X^2 k .
$$

Let $g$ be $\sqrt{a^2-c^2}$ rounded down to six decimal places for void tests. For vertex tests use the checked lower bound $g=0.1662$ instead. By Cauchy–Schwarz $gb+cz\le a$. Consequently if neither remaining face cuts the sphere the covered fraction is at least $g l/(2r)$.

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

For the two tests at a void point in Section 5.3, put $H=\min(4r,1.34(m-r))$. At $u=-b$ this lower bound is nonnegative, since $b\le1-z^2/2$, $(1/2-A)H\le0.408(m-r)$ and $0.204 H\ge0.16 r$. Its slope in $u$ is $0.408r/H\ge g/2$. It is therefore at least $g(b+u)/2\ge g l/(2r)$ in these tests.

**A larger sphere for the tests at vertices.** For these take $m\ge2.6r$, $H=tr$ with $t=2.65$, $g=0.1662$. Put $w=b+u\ge0$. The axial coordinate $Z$ of $v$ satisfies

$$
 Z/r=m/r-b+w\ge 1.6+z^2/2+w.
$$

The preceding end-face bound can fall below $gw/2$ when $w$ is small. In that case we use a cone of directions that is necessarily inside the tetrahedron up to the measuring sphere.

Let $P_0$ be the perpendicular foot of $v$ on the edge line. It is inside the edge segment since $m>r$ at both ends. From $P_0$ take rays inside the infinite wedge. A ray with unit direction $U$ reaches the measuring sphere after distance at most $H+d$. Its scalar product with the inward end-face normal is at least $\sqrt{2/3}(U_{\rm ax}-0.708)$ since the transverse normal component has length $1/\sqrt3$ and $0.708>1/\sqrt2$. The signed distance of $P_0$ from the end face is $\sqrt{2/3}Z$. Thus all such rays with

$$
 U_{\rm ax}\ge0.708-Z/(H+d)
$$

remain inside that halfspace to the sphere. The other end plane does not cut the sphere and contains $v$ on its inward side.

If $c\in[-1,1]$ is any upper bound for the displayed cutoff, the directions with $U_{\rm ax}\ge c$ in the wedge have spherical fraction $\alpha(1-c)/2$ by the uniform axial coordinate. Mapping these directions to the sphere centered at $v$ retains a factor at least $(1-d/H)^2$ of their fraction. Indeed the map is one-to-one from the interior point $P_0$. For a ray of length $L$ meeting a surface element $dS$ with outward normal $\nu$, the solid angle at $P_0$ is $(U\cdot\nu)dS/L^2$, by perpendicular projection. Use $U\cdot\nu\le1$ and $L\ge H-d$.

For clarity, the checker uses 100 closed intervals $[z_0,z_1]$ of length $0.01$ covering $[0,1]$. Put $B_0=1.6+z_0^2/2$. The earlier end-face bound minus $gw/2$ is at least

$$
 A-1/2+0.408 B_0/t-0.16(z_1/t)^2+
 (0.408/t-g/2)w.
$$

This is increasing. If it starts below zero we check the interval from 0 to the smaller of 2 and its zero. There set $c=0.708-(B_0+w)/(t+z_1)$. The checker verifies $-1\le c\le1$ and

$$
 A(1-c)(1-z_1/t)^2/2\ \ge\ gw/2
$$

at both endpoints. All three comparisons are affine in $w$, so they hold throughout the interval. For $w>2$ the increasing bound is used if its zero is at most 2. If the zero exceeds 2, use the estimate at 2 with the actual axial coordinate at least as large, giving at least $g$ and hence at least $g l/(2r)$ since $l\le2r$. This completes the proof for the vertex tests as well.

If the bodies with affected edges can together cover at most fraction $p$ of this sphere, it follows that the total length in question is at most $2rp/g$. Boundaries shared by two bodies have zero spherical area.

### 5.2. Choosing a ball for each edge point

At level $j$ use $r=r_j$, $m=m_j$, $R=R_j$. From the trimmed edges delete points within distance $r$ of any packing vertex. When $v$ is a vertex, its own tetrahedron cannot supply an affected edge because $m>r$ and nonincident edges are at least $\sqrt3/2$ away. The vertex cone covers sphere fraction $(3\alpha-1/2)/2>0.0438$ by spherical excess for a triangle with three angles $\theta$. The opposite face cannot reach this sphere since $H$ is below the altitude. So $p=1-0.0438$ suffices. Even with repeated charges at the $4N$ vertices, the surviving edge length is at least $N\ell_j$ where

$$
 \ell_j=6(1-2m)-8r(1-0.0438)/g>0 .
$$

For each survivor $x$ its own tetrahedron cuts the ball of radius $R$ in a centered wedge since the other two planes are at least $\sqrt{2/3}\,m>R$ away. No body contains $x$ in its interior. Every vertex is farther than $r$ from $x$, and $4R<\sqrt{2/3}$, so Section 4.5 applies.

The surviving sets are nested decreasing. For each point surviving at least one level choose its largest surviving index $J(x)$. Telescoping with $R_0=0$ gives

$$
 \int R_{J(x)}^3\,dx
 \ge N\sum_{j=1}^{332}\ell_j(R_j^3-R_{j-1}^3)=NS ,
$$

where $dx$ is edge length. Indeed each increment is counted on precisely the survivors at level $j$.

### 5.3. Repeated counting of void

Let $R_*=R_{332}$, $\rho_*=t_5R_*$. Fix a void point $y$. All contributing edges have been trimmed by at least $0.12$. Apply Section 5.1 at $v=y$, $m=0.12$, $p=1$, with $r=\rho_*$ and $r=R_*$ separately. Denote the resulting coefficients by $g_s,g_l$. The total edge length whose chosen inner or outer balls contain $y$, with respective weights $1-\lambda,\lambda$ in (6), is at most

$$
 M=2(1-\lambda)\rho_*/g_s+2\lambda R_*/g_l .
$$

Integrate (6) in original units over edge points and exchange the integrals. All sets are measurable, with finitely many levels. The void in the $R_*$-neighborhood of the edges has volume at least $NS\varepsilon(4\pi/3)/M$. Dividing by the occupied volume $N\sqrt2/12$ gives a lower bound $\beta$ on the void-to-occupied ratio. The corresponding fraction of all space that must be empty, $\beta/(1+\beta)$, is greater than $0.000005$.

For an infinite packing take the finite subfamily meeting a ball of radius $L$. Finiteness follows from positive volume and bounded diameter. Its whole volume and all the void charged for this subfamily lie inside radius $L+1+R_*$. Only emptiness relative to the finite subfamily is needed for this comparison. Thus the original occupied volume inside radius $L$ is at most the enlarged ball's volume divided by $1+\beta$. The enlargement factor tends to 1 uniformly in the center. The same argument works for cubes. Taking the upper limit and supremum gives the claimed upper bound.

## 6. Reproduction and rounding

I selected the test measures by floating-point numerical optimization. The verifier takes them as rational witnesses and checks the two-variable inequalities over the entire threshold regions. It then checks the derivative estimates, the five radii, the joint surface and volume inequality, the three-plane cases, every trimming level, both multiplicity estimates and the final ratio. In addition to the arctangent calculation of Section 3.5, I use alternating series for Machin's formula $\pi=16\arctan(1/5)-4\arctan(1/239)$ and cosine at the two test angles. Square roots are bounded by integer square roots or by squaring nonnegative bounds. The upper endpoint is rounded outward.

The program checks the arithmetic. The continuum arguments, geometry and passage to arbitrary packings require mathematical review.
