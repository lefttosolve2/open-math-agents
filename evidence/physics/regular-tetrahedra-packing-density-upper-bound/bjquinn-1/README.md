# Empty volume in packings of regular tetrahedra

I get the following interval for the supremal upper density, allowing arbitrary rotations and translations.

$$
\frac{4000}{4671}\ \le\ \phi_T\ \le\ \frac{9999999}{10000000}.
$$

The contribution is the upper endpoint. It gives a minimum void fraction of $10^{-7}$. This falls well short of the requested milestone of $0.01$. The lower endpoint is the published [Chen–Engel–Glotzer packing, Theorem 1](https://arxiv.org/abs/1001.0586), expressly allowed in the brief. No claim of optimality is made.

## Method and sources

I use the edge-ball framework of [Gravel, Elser and Kallus, arXiv:1008.2830](https://arxiv.org/pdf/1008.2830), abbreviated GEK. In particular I use their Lemmas 3.3 and 3.5 and the reduction in the proof of Lemma 4.2. I replace the close-edge estimate by integration over a shell **minus** a positive combination of sphere samples. This cancels the linear effect of displacing each edge. An integral representation keeps the nonlinear terms together and bounds their combined effect uniformly in the orientation. I then use a different radius for each additional piece that would be needed to fill the ball. I allow a third face to cut the outer sphere, while the smaller balls still contain only caps and wedges. Finally, I integrate over edge length, bounding the multiplicity of this integral directly.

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

## 3. The finite shell tests

For each remaining pair $(c,w)$ with $c+w\le6$, the checker specifies an inner radius $h$ and sample radii $r_i\in[h,1]$ with positive normalized weights $p_i$. Set $a'_i=\tfrac32(1-h^2)r_i p_i$. Use the signed functional

$$
 L(f)=\int_h^1 3s^2 f(s)\,ds-\sum_i a'_i f(r_i),
 \qquad J_j=L((h/s)^j).
$$

The void fraction is at least $L(D)$ because $D$ is nonnegative. By construction $J_1=0$.

**Near case.** All cap planes and wedge edges are within $h$ of the origin. Section 2 applies on the whole shell. Constants contribute $(1-c/2-w\alpha)J_0$, and all linear terms cancel. To bound the rest, set

$$
 K(v)=L\left(\frac{(h/s)^2}{1+\sqrt{1-(1-v^2)(h/s)^2}}\right),\qquad 0\le v\le1 .
$$

In the last integral of Section 2 take $1-v^2=\lambda_i(u)(d/h)^2$. The remaining factor $(d/h)^2$ is at most 1. The sum of the absolute coefficients is at most $1/(2\pi)$ per displaced wedge. Thus the void fraction is at least

$$
 (1-c/2-w\alpha)J_0-\frac{w-1}{2\pi}\max_{0\le v\le1}|K(v)|.
$$

The checker takes the worse endpoint of the enclosure for $\alpha$, according to the sign of $J_0$.

**Enclosing a continuum of poses.** Write $q_l(v)=\sqrt{1-l+lv^2}$ and $f(q)=q+1/(1+q)$. The shell integral can be evaluated explicitly. Rationalize the integrand and integrate $3s\sqrt{s^2-(1-v^2)h^2}$ to obtain, with the endpoint $v=1$ understood by continuity,

$$
 \frac{K(v)}{h^2}
 =f(q_{h^2}(v))-h f(v)
   -\sum_i\frac{a'_i}{r_i^2}\frac{1}{1+q_{(h/r_i)^2}(v)} .
$$

Each outer function $f(q)$ or $1/(1+q)$ has first derivative bounded in absolute value by 1 and second derivative by 2 on $[0,1]$. Also $|q_l'|\le1$. For $l<1$, $q_l''=l(1-l)/q_l^3\le l/\sqrt{1-l}$. For $l=1$ use $q_l(v)=v$ and second derivative zero. Summing the absolute coefficients times $2+\sup|q_l''|$ gives a second derivative bound $M$ for $K/h^2$.

The grid is $v=j/N$ with $N=16384$. Between neighboring nodes the error from linear interpolation is at most $M/(8N^2)$ by the two-point interpolation remainder. At each node integer square root gives $\lfloor Tq_l\rfloor$ for $T=10^{15}$. For a term with coefficient $c$, using the rounded argument and then flooring the signed value in units of $1/T$ costs at most $(|c|+1)/T$. The checker adds these errors and the interpolation remainder to the maximum absolute grid value, then multiplies by $h^2$. Thus no possible offset or orientation is omitted.

**Far case.** Restrict to the concentric ball of radius $h$. A far cap disappears. If a wedge edge is farther than $h$, its two boundary planes have disjoint cuts inside the small ball. A nonempty surviving wedge can be enlarged to a cap without losing any covered volume, as in GEK Lemma 4.2. To see this for two active planes, the two portions excluded by the planes are disjoint caps inside the small ball. Retain the exclusion on the side containing the origin, allowing equality on its boundary, and fill the opposite excluded cap. Every other piece has connected interior disjoint from the wedge interior, so it lies on just one of these sides. Discard pieces swallowed by the enlargement. The centered wedge stays, since its closure contains zero. A redundant plane can simply be dropped. Only one such operation is needed.

After rescaling there are fewer pieces with no more wedges, or the same number with fewer wedges. The computed lower bound is $h^3$ times the smallest bound over these earlier cases. The code takes the smaller of the near and far estimates. This covers arbitrary continuous offsets and orientations with no discretization of poses.

For at most $1,2,3,4,5,6$ pieces, respectively, the resulting void fractions exceed or equal

$$
 (0.804,\ 0.304,\ 0.006502,\ 0.000747,\ 0.00007843,\ 0.00003638).
$$

## 4. Testing on a larger outer sphere

Put $A=0.1959132<\alpha$ and

$$
 G(t)=A-0.289t+0.075t^2 .
$$

For any wedge meeting the concentric ball of relative radius $t\le1$, GEK Lemma 3.3 gives a fraction of the outer sphere of at least $\alpha-t/(2\sqrt3)+\sqrt2\,t^2/(6\pi)\ge G(t)$. A cap meeting that ball covers at least $(1-t)/2\ge G(t)$ on $0\le t\le0.61$, since the difference decreases and is positive at $0.61$.

### Allowing a third face

Let $x$ be outside the interior of a unit-edge tetrahedron, and let $R$ satisfy $4R<\sqrt{2/3}$. Suppose every vertex is farther than $R/0.64$ from $x$ and the tetrahedron meets the open ball of radius $tR$ about $x$, where $0\le t\le0.61$. I claim that it covers at least $G(t)$ of the sphere of radius $R$, even when three faces cut this sphere.

Use units of $R$ and take $x$ as origin. Write the ordered signed distances to the face planes as $q_1\le q_2\le q_3\le q_4$, positive on the interior side. Thus a unit direction $U$ is covered when $n_i\cdot U\le q_i$ for all four outward normals. We have $-t\le q_1\le0$. The sum of the four distances is the altitude divided by $R$ by barycentric coordinates, so $q_4>1$. If $q_3\ge1$ the cap or wedge bound applies.

Suppose $q_3<1$. The squared distance in these units from the origin to the vertex on the first three planes is

$$
 D^2=\frac34\left(\sum_{i=1}^3 q_i^2+
                \left(\sum_{i=1}^3 q_i\right)^2\right)
 > 1/0.64^2 .
$$

Indeed the three normals have Gram matrix with diagonal 1 and off-diagonal $-1/3$. Its inverse is $3/4$ times the sum of the identity and the all-ones matrix.

If $q_3\le0$, then $\sum_{i=1}^3 |q_i|\le t$ by summing the inequalities for a point of the tetrahedron within radius $t$, since the three normals sum to a unit vector. This would give $D^2\le 3t^2/2$. If $q_2\le0\le q_3$, convexity bounds $D^2$ by its maximum over the corners of $[-0.61,0]^2\times[0,1]$. These are all too small.

It remains to consider $(q_1,q_2,q_3)=(-a,b,c)$ with $0\le a\le t$ and $0\le b\le c<1$. Necessarily

$$
 b+2c>2+1.03a .
$$

Otherwise put $s=2+1.03a$. For fixed $a$, the pair $(b,c)$ belongs to the triangle with vertices $(0,0),(0,s/2),(s/3,s/3)$. By convexity the maximum of $D^2$ occurs at a vertex. Each of these three choices depends affinely on $a$, so checking $a=0$ and $a=0.61$ suffices. All six tests contradict the lower bound on $D^2$.

The two planes with thresholds $(0,b)$ cover fraction at least $\alpha+b/4$. Indeed, increasing the second threshold from zero adds a strip of area fraction $b/2$. At least half of each latitude in the strip satisfies the first inequality because the conditional first coordinate is symmetric about $-q/3\le0$ at latitude $q\ge0$. Moving the first threshold to $-a$ loses at most $a/2$ and imposing the third plane costs at most $(1-c)/2$. Hence the covered fraction is at least

$$
 \alpha+\frac{b+2c-2}{4}-\frac a2
 \ge A-0.2425a\ge G(a)\ge G(t).
$$

### Forcing a seventh piece

Now take a finite packing with every vertex farther than $R/0.64$ from $x$ and with one centered wedge throughout the outer ball. No other tetrahedron can contain $x$ in its interior. Set

$$
 (t_1,\ldots,t_6)=(0.0216,0.0298,0.1072,0.2205,0.4673,0.6036),
 \quad \rho=t_6 R,\qquad \varepsilon=0.000008 .
$$

Since $3\rho/\sqrt2<R/0.64$, GEK Lemma 3.5 makes every positive-volume cut on each of these six smaller balls a wedge or cap. The ball of radius $\rho$ must contain void of at least $\varepsilon$ times the volume of the **outer** ball. Otherwise more than $n$ pieces must meet the ball of radius $t_nR$ for each $n$, since the exact at-most-$n$ estimates $\delta_n$ in Section 3 satisfy $\delta_n t_n^3\ge\varepsilon$. Starting with the centered wedge, choose one additional distinct piece at each radius. Their combined covered fraction of the outer sphere must be at least

$$
 \alpha+\sum_{n=1}^6 G(t_n) > 1.000655,
$$

which is impossible. Intersections on the boundaries of the tetrahedra have zero spherical area.

## 5. Global charge to edge length

Consider any finite packing of $N$ unit-edge tetrahedra. For $j=1,\ldots,216$ use

$$
 r_j=j/4000,\quad m_j=\max(0.136,3.8r_j),\quad
 H_j=0.816m_j,\quad R_j=0.64r_j,\quad \rho_j=0.6036R_j.
$$

At level $j$ use $r,m,H,R,\rho$ for the respective quantities. Trim length $m$ from both ends of every edge. Each remaining point is at distance at least $\sqrt{2/3}\,m>H$ from the two faces not incident to the edge, using the altitude of a unit tetrahedron. Distinct trimmed edges on the same body are separated by at least $m$ for adjacent edges (angle $60^\circ$), and by at least $1/\sqrt2$ for opposite edges.

**Bounding the length near a point.** Fix a point $v$ and a distance $r$. For a trimmed edge within distance $r$ of $v$, the associated tetrahedron cuts the ball of radius $H-r$ around $v$ in a wedge. The two nonincident face planes cannot enter this ball by the previous paragraph. No two such edges belong to one tetrahedron since $2r<m$. Write $d\le r$ for the distance to the edge line and $z=d/r$. The length within distance $r$ is at most $2r\sqrt{1-z^2}$. The wedge occupies at least $G(Xz)$ of the sphere around $v$, where $X=r/(H-r)<1$, since the line itself meets the concentric closed ball of radius $d$. The estimate at contact follows by continuity.

Use the tangent to this quadratic in $z$ at $k=0.289X/A$. It gives

$$
 G(Xz)\ge a-bz,\qquad
 a=A-0.075(Xk)^2,\qquad b=0.289X-0.15X^2 k.
$$

Take $g$ to be $\sqrt{a^2-b^2}$ rounded down to six decimal places. Cauchy–Schwarz gives $g\sqrt{1-z^2}+bz\le a$. Thus if the affected edges use at most fraction $p$ of the sphere in total, the sum of the lengths within distance $r$ is at most $2rp/g$.

**Discarded length.** Delete points within distance $r$ of any packing vertex. When $v$ is a vertex, its own tetrahedron supplies no affected trimmed edge. Its incident edges start at distance $m>r$ after trimming, and each other edge is at least $\sqrt3/2$ away. In the ball of radius $H-r$ the vertex cone of this tetrahedron occupies fraction $(3\alpha-1/2)/2>0.0438$ of the sphere, by the spherical excess of the triangle with three angles $\theta$. Therefore $p\le1-0.0438$. Even allowing repeated charges at the $4N$ vertices, the surviving length is at least $N\ell_j$ with

$$
 \ell_j=6(1-2m)-8r(1-0.0438)/g>0 .
$$

**Local void.** For each surviving point $x$, its own tetrahedron cuts the ball of radius $R$ in a centered wedge since $R<H$. Every vertex is farther than $r=R/0.64$ from $x$. Section 4 therefore gives a void volume at least $\varepsilon(4\pi/3)R^3$ within distance $\rho$ of $x$.

**One ball per edge point.** Count edge length separately on each body, even at shared edges. The surviving sets are nested decreasing because both $m_j$ and $r_j$ are nondecreasing. For each edge point surviving at level 1, select its largest surviving level $J(x)$. With $R_0=0$, telescoping gives

$$
\int R_{J(x)}^3\,dx
=\sum_{j=1}^{216}(R_j^3-R_{j-1}^3)\,\mathrm{length}(\text{survivors at level }j)
\ \ge\ N\sum_{j=1}^{216}\ell_j(R_j^3-R_{j-1}^3)=N S.
$$

Here $dx$ denotes edge length. The sum bounds the contribution of the selected balls only.

**Multiplicity.** Put $\rho_*=\rho_{216}$ and $H_*=0.816\cdot0.136$. Fix any void point $y$. Each edge with a selected ball containing $y$ has been trimmed by at least $0.136$ and comes within $\rho_*$ of $y$. Apply the same length bound with $v=y$, $r=\rho_*$, $m=0.136$, $H=H_*$ and $p=1$. Write $g_*$ for the resulting chord coefficient. The total edge length whose selected inner ball contains $y$ is at most $2\rho_*/g_*$.

Integrate the local void inequality at the selected levels and exchange the integrals. The void in the $\rho_*$-neighborhood of the edges has volume at least

$$
 N S\,\varepsilon\frac{4\pi}{3}\frac{g_*}{2\rho_*}.
$$

Dividing by the occupied volume $N\sqrt2/12$ gives a lower bound $\beta$ on the void-to-occupied ratio. For an infinite packing, take the finite subfamily meeting a ball of radius $L$. It is finite by positive volume and bounded diameter. Its entire volume and all void charged for this subfamily lie within radius $L+1+\rho_*$. Therefore the original occupied volume inside radius $L$ is at most the volume of the enlarged ball divided by $1+\beta$. The enlargement factor tends to 1 uniformly in the center. The same argument applies to cubes. Taking the upper limit and supremum gives the claimed upper bound.

## 6. Reproduction and rounding

The numerical inputs in the test measures were selected by floating-point linear optimization of the shell lower bound. The verifier treats them simply as rational witnesses. It checks the kernel on its entire interval, the recursive bounds, the three-plane estimates, the six radii together and the length and multiplicity estimates. The only transcendental constants needed are enclosed by alternating series for Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and cosine at the two test angles. The checker bounds square roots by integer square roots or by squaring nonnegative rational bounds. The printed upper endpoint rounds outwards. The code verifies the numerical inequalities. The geometry and passage to arbitrary packings require mathematical review.
