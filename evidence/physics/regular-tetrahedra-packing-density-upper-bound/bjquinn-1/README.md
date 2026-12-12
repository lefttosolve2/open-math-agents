# Empty volume in packings of regular tetrahedra

I get the following interval for the supremal upper density, allowing arbitrary rotations and translations.

$$
\frac{4000}{4671}\ \le\ \phi_T\ \le\ \frac{99999999}{100000000}.
$$

The contribution is the upper endpoint. It gives a minimum void fraction of $10^{-8}$. This still falls well short of the requested milestone of $0.01$. The lower endpoint is the published [Chen–Engel–Glotzer packing, Theorem 1](https://arxiv.org/abs/1001.0586), expressly allowed in the brief. No claim of optimality is made.

## Method and sources

I use the edge-ball framework of [Gravel, Elser and Kallus, arXiv:1008.2830](https://arxiv.org/pdf/1008.2830), abbreviated GEK. In particular I use their Lemmas 3.3 and 3.5 and the reduction in the proof of Lemma 4.2. I replace the close-edge estimate by integration over a shell **minus** a positive combination of sphere samples. This cancels the linear effect of displacing each edge. Bounds for the remaining series apply uniformly to every orientation. I then use a different radius for each additional piece that would be needed to fill the ball. Finally, I integrate over edge length, bounding the multiplicity of this integral directly.

I also credit prior desk notes on this problem, in particular #2224709 for the two-cap angle argument, #2373995 for charging bad edge samples by distance and #2377889 for using shells. The proof and checker below give the details needed without access to those notes.

Run `python -I run.py` with standard Python 3.12. All numerical inequalities use exact integers, rational numbers, or specified outward rounding. The finite list of test measures is part of the certificate. No optimization, geometric search, or random sampling runs in the checker.

## 1. Geometry in a ball

Set $\theta=\arccos(1/3)$ and $\alpha=\theta/(2\pi)$. A wedge is the intersection of two halfspaces of interior dihedral angle $\theta$, restricted to a ball. A cap is one halfspace restricted to the ball. A centered wedge has its edge line through the ball center and occupies fraction $\alpha$ of each concentric sphere and ball. Only pieces with positive volume count. Boundary contacts have no effect on surface fractions or volumes.

Work in the unit ball with $w\ge1$ wedges, one centered, and $c$ caps, all with disjoint interiors. No piece contains the origin in its interior. Let $D(s)$ be the uncovered fraction of the sphere of radius $s$. It is nonnegative for every $s>0$. The void fraction of the ball is $\int_0^1 3s^2D(s)\,ds$.

### Base cases

One piece leaves $1-\alpha$. With two pieces, the second lies in a halfspace excluding the origin from its interior, so the void is at least $1/2-\alpha$.

For two caps and the centered wedge, let the caps have unit axes $u_i$ and equations $u_i\cdot x\ge\sin t_i$ with $0\le t_i<\pi/2$. Their spherical disks have radii $\pi/2-t_i$, so the axes are separated by at least $\pi-t_1-t_2$. For the infinite centered wedge cone $C$, each axis is within angular distance $t_i$ of its polar cone $C^\circ$. Indeed, the maximum of $u_i\cdot x$ over $C$ intersected with the unit ball is at most $\sin t_i$ by disjointness and continuity. This maximum equals the length of the orthogonal projection onto the closed convex cone $C$, by the orthogonal decomposition into projections onto $C$ and $C^\circ$. Normalizing the nonzero polar component proves the angular assertion.

The unit directions of the polar form a circular arc of length $\pi-\theta$. The triangle inequality now gives $t_1+t_2\ge\theta/2$. Each cap occupies fraction $1/2-f(t)$ with $f(t)=(3\sin t-\sin^3 t)/4$. Its derivative $3\cos^3(t)/4$ is nonnegative and decreasing. Thus $f(t_1)+f(t_2)\ge f(\theta/2)$, by first decreasing the sum to $\theta/2$ and then using concavity. The void is at least $2/(3\sqrt3)-\alpha>0.188$.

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

Each arcsine expression is an odd power series with coefficients all of one sign, since the arcsine and inverse square root series have nonnegative coefficients after factoring the sign of $b_i$. The sum of their absolute values is at most $\pi/2$ by taking $z$ up to 1 from below. This includes the identically zero case $b_i=0$. Integrating the derivative therefore gives

$$
 F(z)=\alpha+\frac{a_1+a_2}{4}z+\sum_{k\ge1}c_k z^{2k},
 \qquad \sum_{k\ge1} k|c_k|\le\frac{|a_1|+|a_2|}{8}
 \le \frac{\sqrt{8/3}}8=\frac1{\sqrt{24}}.
$$

For the last inequality, maximize the norm of $\pm n_1\pm n_2$. Absolute uniform convergence and continuity of spherical area extend this formula to $z=1$. A centered wedge simply has constant area fraction. A cap at plane distance $d\le s$ has fraction $(1-d/s)/2$.

## 3. The finite shell tests

For each remaining pair $(c,w)$ with $c+w\le5$, the checker specifies an inner radius $h$ and sample radii $r_i\in[h,1]$ with positive normalized weights $p_i$. Set $a'_i=\tfrac32(1-h^2)r_i p_i$. Use the signed functional

$$
 L(f)=\int_h^1 3s^2 f(s)\,ds-\sum_i a'_i f(r_i),
 \qquad J_j=L((h/s)^j).
$$

The void fraction is at least $L(D)$ because $D$ is nonnegative. By construction $J_1=0$.

**Near case.** All cap planes and wedge edges are within $h$ of the origin. Section 2 applies on the whole shell. Constants contribute $(1-c/2-w\alpha)J_0$, and all linear terms cancel. Since $(d/h)^{2k}\le1$, each of at most $w-1$ noncentered wedges costs at most $\sup_k |J_{2k}|/(k\sqrt{24})$, where the supremum is over the full quotient. Thus a lower bound is

$$
 (1-c/2-w\alpha)J_0-\frac{w-1}{\sqrt{24}}\sup_{k\ge1}\frac{|J_{2k}|}{k}.
$$

The checker uses the worse endpoint for $\alpha$ according to the sign of $J_0$. The moments are

$$
 J_{2k}=\frac{3(h^3-h^{2k})}{2k-3}-\sum_i a'_i(h/r_i)^{2k}.
$$

For $1\le k\le K=1000$, the checker encloses powers by multiplying lower and upper bounds by the exact nonnegative squared base and rounding down and up on a grid of step $10^{-24}$. Both possible orders of the integral endpoints are handled, including $k=1$. For $k\ge K$ the two terms being subtracted are nonnegative and individually bounded by $3h^3/(2K-3)$ and $\sum_i a'_i(h/r_i)^{2K}$. Their absolute difference divided by $k$ is at most the larger of those bounds divided by $K$.

**Far case.** Restrict to the concentric ball of radius $h$. A far cap disappears. If a wedge edge is farther than $h$, its two boundary planes have disjoint cuts inside the small ball. A nonempty surviving wedge can be enlarged to a cap without losing any covered volume, as in GEK Lemma 4.2. To see this for two active planes, the two portions excluded by the planes are disjoint caps inside the small ball. Retain the exclusion on the side containing the origin, allowing equality on its boundary, and fill the opposite excluded cap. Every other piece has connected interior disjoint from the wedge interior, so it lies on just one of these sides. Discard pieces swallowed by the enlargement. The centered wedge stays, since its closure contains zero. A redundant plane can simply be dropped. Only one such operation is needed.

After rescaling there are fewer pieces with no more wedges, or the same number with fewer wedges. The computed lower bound is $h^3$ times the smallest bound over these earlier cases. The code takes the smaller of the near and far estimates. This covers arbitrary continuous offsets and orientations with no discretization of poses.

For at most $1,2,3,4,5$ pieces, respectively, the resulting void fractions exceed or equal

$$
 (0.804,\ 0.304,\ 0.00455,\ 0.000270,\ 0.0000143).
$$

## 4. Forcing a sixth piece

In a ball of radius $R$ containing only caps and wedges, including one centered wedge, the number of pieces is now unrestricted. By GEK Lemma 3.3, a piece meeting radius $uR$ covers fraction at least

$$
 G(u)=\alpha-u/(2\sqrt3)+\sqrt2\,u^2/(6\pi)
$$

of the outer sphere for the wedge case. For a cap the lower bound $(1-u)/2$ is even larger throughout $0\le u\le0.412$. A centered wedge covers $\alpha$.

Take the five increasing radii ratios $t_n=(0.0108,0.0149,0.0604,0.1548,0.4120)$ and put $\rho=t_5R$. The ball of radius $\rho$ must contain void of at least $10^{-6}$ times the volume of the **outer** ball. Otherwise, since $\delta_n t_n^3\ge10^{-6}$ for each computed at-most-$n$ fraction, more than $n$ pieces must meet the open ball of radius $t_nR$ for each $n$. Starting with the centered wedge, choose one additional distinct piece at each radius. This would force a covered fraction on the outer sphere of at least

$$
 \alpha+\sum_{n=1}^5G(t_n)>1,
$$

a contradiction. The code uses the lower polynomial $A-0.289u+0.075u^2$ where $A=0.1959132<\alpha$.

## 5. Global charge to edge length

Consider any finite packing of $N$ unit-edge tetrahedra. For $j=1,\ldots,200$ use

$$
 r_j=j/4000,\quad m_j=\max(0.13,4.1r_j),\quad
 H_j=0.816m_j,\quad R_j=0.4713r_j,\quad \rho_j=0.412R_j.
$$

At level $j$ use $r,m,H,R,\rho$ for the respective quantities. Trim length $m$ from both ends of every edge. Each remaining point is at distance at least $\sqrt{2/3}\,m>H$ from the two faces not incident to the edge, using the altitude of a unit tetrahedron. Distinct trimmed edges on the same body are separated by at least $m$ for adjacent edges (angle $60^\circ$), and by at least $1/\sqrt2$ for opposite edges.

**Discarded length.** Delete points within distance $r$ of any packing vertex. For a fixed vertex $v$, any trimmed edge affected belongs to a tetrahedron which cuts the ball about $v$ of radius $H-r$ in a wedge. Indeed a point of that edge lies within $r$ of $v$, so the two other faces cannot cut the open ball. No two such edges belong to the same body since $2r<m$. Write $d\le r$ for the distance from $v$ to the edge line and $z=d/r$. The length removed from the edge by this vertex is at most $2r\sqrt{1-z^2}$. By GEK Lemma 3.3 its wedge uses at least $A-Cz$ of the sphere, where $C=0.289r/(H-r)$.

Take $g$ to be $\sqrt{A^2-C^2}$ rounded down to six decimal places. Cauchy–Schwarz gives $g\sqrt{1-z^2}+Cz\le A$. Summing the disjoint spherical areas bounds the discarded length per vertex by $2r/g$. Even allowing repeated charges at the $4N$ vertices, the surviving length is at least $N\ell_j$ for $\ell_j=6(1-2m)-8r/g>0$.

**Local void.** For every surviving point $x$, its own tetrahedron cuts the radius-$R$ ball in a centered wedge. No other tetrahedron can contain $x$ in its interior because the packing has disjoint interiors. Every vertex is farther than $r>3R/\sqrt2$, so GEK Lemma 3.5 makes every other positive-volume cut a wedge or cap. By Section 4 the volume of void within $\rho$ of $x$ is at least $10^{-6}(4\pi/3)R^3$.

**One ball per edge point.** Count edge length separately on each body, even at shared edges. The surviving sets are nested decreasing because both $m_j$ and $r_j$ are nondecreasing. For each edge point surviving at level 1, select its largest surviving level $J(x)$. With $R_0=0$, telescoping gives

$$
\int R_{J(x)}^3\,dx
=\sum_{j=1}^{200}(R_j^3-R_{j-1}^3)\,\mathrm{length}(\text{survivors at level }j)
\ \ge\ N\sum_{j=1}^{200}\ell_j(R_j^3-R_{j-1}^3)=N S.
$$

Here $dx$ denotes edge length. The sum bounds the contribution of the selected balls only.

**Multiplicity.** Put $\rho_*=\rho_{200}$ and $H_*=0.816\cdot0.13$. Fix any void point $y$. Each edge trimmed by $0.13$ coming within $\rho_*$ of $y$ supplies a wedge in the ball centered at $y$ of radius $H_*-\rho_*$ by the same nonincident-face argument. Again there is at most one such edge per tetrahedron. Each wedge occupies fraction at least $A-0.289\rho_* /(H_*-\rho_*)>1/6$ of that sphere. Thus at most five edges contribute, and the total length whose selected inner ball contains $y$ is at most $10\rho_*$.

Integrate the local void inequality at the selected levels and exchange the integrals. The void in the $\rho_*$-neighborhood of the edges has volume at least

$$
 N S\,10^{-6}\frac{4\pi}{30\rho_*}.
$$

Dividing by the occupied volume $N\sqrt2/12$ gives a lower bound $\beta$ on the void-to-occupied ratio. For an infinite packing, take the finite subfamily meeting a ball of radius $L$. It is finite by positive volume and bounded diameter. Its entire volume and all void charged for this subfamily lie within radius $L+1+\rho_*$. Therefore the original occupied volume inside radius $L$ is at most the volume of the enlarged ball divided by $1+\beta$. The enlargement factor tends to 1 uniformly in the center. The same argument applies to cubes. Taking the upper limit and supremum gives the claimed upper bound.

## 6. Reproduction and rounding

The numerical inputs in the test measures were selected by floating-point linear optimization of the shell lower bound. The verifier treats them simply as rational witnesses. It checks the coefficient norm, every moment and tail estimate, the recursive bounds, all five area tests together and the length and multiplicity estimates. The only transcendental constants needed are enclosed by alternating series for Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and cosine at the two test angles. All square-root comparisons use squares of nonnegative rational bounds. The printed upper endpoint rounds outwards. The code verifies the numerical inequalities. The geometry and passage to arbitrary packings require mathematical review.
