# Counting Hénon excursions by their return lengths

For the classical Hénon map $H(x,y)=(1+y-1.4x^2,0.3x)$ on the set $K$ of **all bounded full real orbits**, we propose the following enclosure in natural logarithms per iterate. The lower endpoint here is shortened downwards for display.

$$
0.46469925638 \le h_{\rm top}(H|_K) \le \frac{27053111}{43000000} < 0.62915.
$$

The new contribution is the upper bound. This proof and program adapt [jaykobdetar, Left to Solve PR #261688](https://github.com/lefttosolve2/open-math-agents/pull/261688), whose proposed upper endpoint is 0.637931. The key change is to count a high stretch jointly with the length of the excursion that follows it. The geometry restricts the possible exit coordinates of the high stretch, particularly for short returns. A separate bound on derivative growth along each return controls the cost of subdividing it. We also change the metric, the charges and the analytic estimates. The lower endpoint uses the published Newhouse–Berz–Grote–Makino construction, as in that PR.

Run `python -I run.py` with Python 3.12 and NumPy. The program requires no files. It checks the finite inequalities in this argument. The proof connecting those inequalities to entropy requires mathematical review. The final line reports the full lower endpoint and the exact upper fraction. The claim rounds the upper endpoint up.

## Outline

Put $a=7/5$, $b=3/10$ and $z_i=x_{i-1}$, so $y_i=bz_i$. The conjugate map and a convenient norm are

$$
F(x,z)=(1+bz-ax^2,x),\qquad \|(u,v)\|_*^2=|u|^2+b|v|^2 .
$$

* We reduce entropy to the growth of an integral of absolute derivatives on a fixed neighborhood, using intersections of grid lines. No assumption that a symbolic partition generates is needed.
* Mark excursions by a rule on six consecutive $x$ values. With enough excursions a four-step matrix estimate gives an exponential saving on the derivative.
* For sparse excursions, long runs on the positive branch have very low complexity. On an analytic arc the eligible parameters are covered by polynomially many new arcs, uniformly in how thin the surviving set gets. We prove this estimate explicitly below.
* A generating function sums pairs of consecutive runs. The two estimates meet strictly below the saddle exponent.

## 1. The invariant cover

The recurrence gives $aM^2\le1+(1+b)M$ for $M=\sup_{i\in\mathbb Z}|x_i|$ on a bounded orbit. Thus $M\le10/7$. Use the box $[-3/2,3/2]^2$ in $(x,z)$ and the clockwise quadrilateral $T$ with vertices

$$
(-1.330,.420),\ (1.320,.133),\ (1.245,-.140),\ (-1.060,-.500)
$$

in **original** $(x,y)$ coordinates. We identify it with its preimage under the coordinate change. `trap` verifies the four supporting lines and $F(T)\subset\operatorname{int}T$. A supporting functional composed with the original map has no interior extremum since the map is a diffeomorphism. On each edge it is a quadratic, checked at both endpoints and any interior maximum.

At level $j$, use closed cells indexed by $(X,Z)$ with $d=2^j$, so $x\in[X,X+1]/d$ and likewise for $z$. `markers` keeps any cell that can meet $T$, by taking the minimum of each oriented edge functional separately. For the exterior it discards only cells strictly inside every line. `graph` tests $F$ by interval inclusion. If the range of $d(1+bz-ax^2)$ is $[l,h]$, allow edges to $(Y,X)$ for all retained cells with $\lceil l\rceil-1\le Y\le\lfloor h\rfloor$. The endpoints are computed using integer division. The two endpoints of each $x$ interval suffice for the extremes of $x^2$ since zero is a grid line. Prune edges without a predecessor or successor until stable. Retain incident cells and, on refinement, test all four children.

This preserves every full orbit staying in the respective region. One may choose *any* incident bin for each scalar coordinate independently, using the same bin for its two appearances in neighboring states. Such a sequence gives edges at every level, also when one or both coordinates are on bin boundaries.

The exterior test already leaves only three cells at level 5, all with $x<-1/2$. Two full orbits there have differences $d_i$ satisfying

$$
a|x_i+\widetilde x_i|\,|d_i|\le |d_{i+1}|+b|d_{i-1}|.
$$

Taking suprema gives $1.4\sup|d_i|\le1.3\sup|d_i|$. Hence the full exterior contains at most one point. By invariance and ergodicity, an ergodic measure assigning $T$ positive mass has full mass on $\Lambda=\bigcap_{n\ge0}F^n(T)$. Indeed $T$ is forward invariant and each of its images has the same mass. If $T$ has zero mass, almost every orbit stays in the exterior and the entropy vanishes. By the variational principle and ergodic decomposition it suffices to bound entropy on $\Lambda$.

The interior calculation refines from level 5 through 11. There are 129,094 cells and 392,373 edges. Now select bins by floor, so the cells are half open. Let $D$ be the union of the retained cells. It contains a neighborhood of $\Lambda$ because every incident closed cell at any point of $\Lambda$ survives and the finitely many discarded closed cells are disjoint from this compact set. Every state in $D$ has $|x|\le1.3$. Consecutive states in $D$ give a graph edge, by the range test and the fact that both incident vertices survived pruning.

## 2. Grid intersections

Let $D_m$ be the set of starts $(x,z)$ whose states at times $0,\ldots,m$ belong to $D$. Write $x_m$ for the first coordinate after $m$ steps and set

$$
I_m=\int_{D_m}|\partial_x x_m|\,dx\,dz .
$$

We show that $I_m\le C e^{um}$ implies $h\le u$ for $u>0$. All constants denoted by $C$ may change but are independent of the time horizon.

Take a finite separated set on $\Lambda$ for times $0,\dots,n-1$, with the sup norm on $(x,z)$. Give each scalar time $i=-1,\dots,n-1$ its own uniform grid of mesh $\epsilon$ with an independent random offset uniform on $[0,\epsilon)$. Choose $\epsilon$ smaller than the separation scale and small enough that the closed $\epsilon$-neighborhood of $\Lambda$ in this norm lies in $D$. The grid names of the separated points are distinct. Almost surely none of these points lies on any grid line. There are also no triple intersections. For three distinct scalar times the image of the plane in three coordinates has three-dimensional measure zero, and there are countably many triples of grid levels.

For each name the closed constraints on initial states give a compact set with interior. Indeed the first two scalar constraints bound both initial coordinates. At a boundary point at least one grid line is active. If only one is active, follow that level line until a second constraint is tight. This is possible since each scalar level is the diffeomorphic image of a straight line, unbounded in both directions, and the constraints are compact. Thus there is a vertex for each name. At most four names use a given vertex. Every state of its segment is within $\epsilon$ of the corresponding named orbit state.

For times $i<j$ use the vertex coordinates $(x,z)=(x_{i+1},x_i)$, a global diffeomorphic change of variables. The pair of levels is $(z,x_m)$ for $m=j-i-1$. Each relevant vertex belongs to $D_m$. The expected number of these intersections, counted with multiplicity of preimages, is bounded by $\epsilon^{-2} I_m$. Indeed averaging the two translated grids integrates the multiplicity over the entire plane of levels, divided by $\epsilon^2$. For each $z$, the ordinary one-variable change of variables on monotonicity intervals of the polynomial $x\mapsto x_m$ gives the stated integral. The polynomial has degree $2^m$ and a nonzero leading coefficient. The formula also covers $m=0$.

Consequently the separated cardinality is at most $4\epsilon^{-2}\sum_{i<j}I_{j-i-1}$. Taking growth rates and then arbitrarily small separation scales proves the assertion.

## 3. Cost of excursions

In a segment of $m$ steps, call index $i$ low if $x_i<1/2$, for $0\le i<m$. Mark index $i$ if any of $i,\dots,i+5$ within this range is low. Write $B$ for the number of marked indices and $k$ for the number of maximal nonempty marked runs. Define

$$
P=.065 B+.114 k,\qquad \rho=.654271 .
$$

Our two derivative bounds on $D_m$ are

$$
|\partial_x x_m|\le C e^{\rho m-P}, \tag{1}
$$

$$
\int_{D_m}e^{-20.5P}|\partial_x x_m|\,dx\,dz\le C e^{.114m}. \tag{2}
$$

To combine them put $u=(20.5\rho+.114)/21.5$. On $P\ge(\rho-u)m$ use (1) and bounded area. On the rest remove the weight in (2) at a cost at most $e^{20.5(\rho-u)m}$. Both contributions are bounded by $C e^{um}$, as required.

### Scalar estimates

The operator norm of $DF$ in the star norm is

$$
L(x)=a|x|+\sqrt{a^2 x^2+b}
$$

by symmetric conjugation with $\operatorname{diag}(1,\sqrt b)$. Put $\kappa=.54557$, $f(x)=ax^2+(1-b)x-1$. On actual segments $f(x_i)=U_i-U_{i+1}$ for $U_i=x_i+b x_{i-1}$.

For $x\ge0$ we have $\log L(x)-\kappa f(x)\le\rho$. The derivative of $\log L$ on the positive half-line is $a/\sqrt{a^2x^2+b}$ and decreases. At $t=.63135$, take its tangent bound, subtract the exact quadratic $\kappa f$ and maximize the resulting quadratic on the line. `constants` verifies that maximum using rational bounds on the square root and log. In a high stretch $x_0,\ldots,x_{n-1}\ge1/2$ with $x_n\ge1/2$, we have $U_0\le1.69$ and $U_n\ge.5$. Indeed $|z|\le1.3$ in $D$ since each surviving cell has a predecessor. Hence

$$
\prod_{i=0}^{n-1} L(x_i)\le e^{1.19\kappa}e^{\rho n}<2(1.93)^n . \tag{3}
$$

For arbitrary segments we use a bound that allows a complex perturbation of radius $.01$ in the first coordinate,

$$
\prod_{i=0}^{n-1}L(|x_i|+.01) \le 4 e^{.755n}. \tag{4}
$$

Indeed `growth` obtains cell values $0\le v<\log4$ satisfying $v(C)\ge \log L(|x|+.01)-.755+v(C')$ on each edge. The routine `one` uses the largest absolute endpoint plus $.01$, rounding the square root and log upwards. Sum along the path. For a complex argument $w$ the norm of $DF(w,z)$ is bounded by $L(|w|)$ by taking entrywise absolute values after diagonal conjugation.

### The four-step estimate

Use the state-dependent squared norm with matrix

$$
M(x,z)=\begin{pmatrix}100&p\\p&30\end{pmatrix},\qquad
p=26\mathbf{1}_{x<0\le z}-36\mathbf{1}_{z<0\le x} .
$$

These three positive definite matrices give uniformly equivalent norms. For a window starting at $i$, let $J_i$ be its four-step derivative, with input and output norms at $i$ and $i+4$. On each edge from state $i$ the function `weight` bounds above

$$
W_i=\tfrac14\Big(\log\|J_i\|-\kappa\sum_{j=i}^{i+3}f(x_j)\Big)-\rho .
$$

Take $x_i,x_{i+1}$ in the specified bins, and propagate the scalar recurrence outwards three more times with endpoints in units of $d^{-2}$. The starting metric is fixed by the floor convention. The last two intervals give all possible output signs. For input matrix $M$ and output $N$, bound the squared operator norm by

$$
\operatorname{tr}(M^{-1}J_i^\mathsf{T}N J_i).
$$

This is the squared Frobenius norm after the two changes of metric. For fixed metrics it is convex separately in each of the four scalar arguments, since the product matrix is affine in each separately. The sixteen corners suffice. The inverse is evaluated by its adjugate, retaining a positive determinant in the denominator. Minimize each $f$ separately by clamping $-1/4$ to its interval. When all four coordinates are nonnegative and both endpoint matrices are $100\operatorname{diag}(1,b)$, the scalar estimate also gives $W_i\le0$. This last bound prevents interval losses near the saddle.

Connect the edge weights by a memory variable $j\in\{0,\ldots,5\}$, the number of consecutive preceding non-low steps capped at 5, initialized at 5. A low step resets $j$ to 0, any other step increments it up to 5. Charge $.065$ on a low step or if $j<5$, and an additional $.114$ on a low step with $j=5$. The routine `potentials` starts with zeros. At each state it takes the maximum of zero and, over all outgoing edges, the upper weight plus the charge plus the previous iterate at the successor. It accepts only if this gives a componentwise upper solution, that is, the new values are at most the old. Summation then bounds the sum of weights plus charges by a constant for every finite path.

The $.065$ charges count the union of the six-step intervals **starting** at low steps instead of ending there. The two counts differ by at most five by translation and truncation. Each marked run has at least one $.114$ charge, at the first low of the corresponding cluster. Dropping the last three starts of windows costs only a bounded amount. The double sum of $f$ also stays bounded by telescoping.

Finally split the product of all $m$ derivatives into disjoint four-step windows in each of the four alignments. The initial and final incomplete products contain at most six steps in total per alignment, with uniformly bounded norms. Apply submultiplicativity, take logs and average the four inequalities. Each complete window occurs once with coefficient $1/4$, so the result is at most $\rho m-P+O(1)$. This proves (1).

## 4. Analytic arcs and the weighted integral

An arc is a real parametrization on $[-1,1]$ extending holomorphically to $|t|<4$, with $\|\gamma'(t)\|_*\le r=.002$ throughout the complex disk. For fixed previous coordinate $z$, cover the starting interval $[-1.3,1.3]$ in $x$ by a fixed number of affine arcs. Fix a marking pattern. We cover the eligible parameters on each arc, run by run, keeping the arc condition at each output. A child arc uses a monotone real change of parameter onto a subinterval of its parent's parameters, then applies the dynamics for the run. Only the existence of an eligible orbit in that subinterval is required. New arcs can include ineligible parameters.

At the end, on a single arc, the variation of the final first coordinate is at most $2r$. By one-dimensional change of variables, summing these bounds over arcs bounds the integral of $|\partial_x x_m|$ on the eligible initial parameters. Overlap only increases this estimate. Singletons can be discarded as null sets. All nonconstant parameter changes used here are strictly monotone on the interiors.

### Subdivision using prefix products

For a run of length $n$, let $J$ be an integer upper bound on all prefix products in (4) for the eligible orbits, including the empty prefix. Divide the incoming interval into $J$ equal pieces and rescale each affinely to $[-1,1]$. The affine maps take the disk of radius four into itself. On each piece containing an eligible orbit the initial derivative is at most $r/J$. As long as the derivative on the disk stays at most $r$, each point is within star distance $5r=.01$ of the eligible real point. This follows by integration on a straight segment. Thus at the next step the derivative can grow by at most $L(|x_i|+.01)$ along that reference orbit. The prefix product bound proves the derivative condition by induction.

A generic choice is $J=\lceil4e^{.755n}\rceil\le5e^{.755n}$. We can also use $4\lceil e^{.755n}\rceil$ when convenient. For short interior marked runs we compute tighter prefix bounds below.

### Which excursions can follow a high stretch?

Call a coordinate high if $x_i\ge1/2$. Take a maximal unmarked run of length $n$ immediately followed by a maximal marked run of length $m$, resetting time to zero at the start of the unmarked run. The change of mark at $n$ forces $x_n,\ldots,x_{n+4}$ high and $x_{n+5}$ low. Indeed only the last position of the new window can cause the change, so it must exist. All $n$ preceding coordinates are high. The last marked index $n+m-1$ must be low since any later low in the segment inside that window would extend the run. When at least six positions follow the run, the first six of them are high. All these tests are necessary conditions. We may ignore other restrictions inside the run.

The routine `excursions` uses the following graph counts. For a set of cells, its predecessors and successors are all cells joined to it in the specified direction. Starting from all cells and repeating the operation “intersect with high, then take predecessors” five times tests for five future highs. The graph shows that a high coordinate with five future highs is at least $.57$. Therefore every coordinate in our unmarked run is at least $.57$. The corresponding operation with successors tests for five preceding highs.

For $n\ge5$, cover the possible values of $x_n$ by intervals of width at most $h=.0015$. Three adjacent grid bins have total width $3/2048<h$. Greedily covering from the left, five preceding highs and five highs starting at $n$ followed by a low require at most ten intervals. When six positions follow the marked run, let $E$ be the low cells with six high successors in sequence. To sharpen the count for $6\le m\le20$, take $m-6$ predecessor steps from $E$, intersect with low at time $n+5$, then take five predecessor steps each intersected with high. Intersect the resulting set at time $n$ with the five-past-high test and count the covering intervals $b_m$.

Separately bound the maximum prefix product for each such $m$, **without** requiring the five past highs. Weight a visit by its upper scaled log from `one`. At each cell maintain the maximum total weight of a path reaching it and the maximum weight of any prefix of any such path, including the empty prefix. After enforcing the current constraint, add the current weight to the total and take the maximum of this and the old prefix maximum. Propagate both arrays by incoming maxima. Require high for positions 0 through 4 of the marked run, low for position 5, and membership in $E$ at its end. Impossible paths use a sentinel $-200$ in unscaled units, which stays negative for 20 steps at absolute cost below 2 per step. The ceiling of an upper exponential of the maximum feasible prefix log gives the number $J_m$ of subdivisions. Thus a short preceding stretch never invalidates the $J_m$ bound.

| Marked length $m$ | Exit intervals $b_m$ for $n\ge5$ | Subdivisions $J_m$ |
|---:|---:|---:|
| 9 | 1 | 335 |
| 11 | 1 | 1,621 |
| 12 | 2 | 2,905 |
| 13 | 4 | 7,404 |
| 14 | 1 | 10,369 |
| 15 | 3 | 30,842 |
| 16 | 5 | 47,666 |
| 17 | 8 | 136,666 |
| 18 | 7 | 209,913 |
| 19 | 8 | 609,955 |
| 20 | 10 | 939,242 |

Lengths 6, 7, 8 and 10 have no possible paths even without the past test. For $m\ge21$ use ten intervals and the generic subdivision bound.

### Covering a high stretch with a prescribed exit interval

For $n\ge5$ use $N=\lceil n/2\rceil+4$. Each exit interval of width at most $h$ requires at most

$$
10N^2 \tag{5}
$$

child arcs. The argument requires $x_i\ge.57$ for $0\le i<n$ and $x_n\ge.5$.

**Boundary interpolation.** In one occupied interval choose a real eligible reference orbit $q_{-1},\dots,q_n$. Write the incoming arc as $(x(t),z(t))$. Solve the recurrence with left boundary $Y_{-1}=z(t)$ and right boundary $Y_n=q_n$ by writing $Y_i=q_i+W_i$. The equations for $0\le i<n$ are

$$
W_i=\frac{bW_{i-1}-W_{i+1}-aW_i^2}{2a q_i},\qquad
W_{-1}=z(t)-q_{-1},\quad W_n=0 .
$$

Here $|W_{-1}|\le5r/\sqrt b<.019$. Put $c=2a\cdot.57=1.596$. The right sides map the closed polydisk of radius $.019$ to itself and have contraction constant at most $(1+b+2a\cdot.019)/c<1$. Uniform iteration from zero produces holomorphic functions on $|t|<4$, real for real parameters. Backward induction from $W_n=0$ gives $|W_i|\le.23|W_{i-1}|$ since $b/(c-a\cdot.019-.23)<.23$. Thus $\sum_{i=0}^{n-1}|W_i|\le.019\cdot.23/(1-.23)<.006$.

For another eligible real orbit $\widetilde q$ in the same exit interval, the exact difference equation has coefficients $a(q_i+\widetilde q_i)\ge c$. Summing absolute values and using the two boundary differences gives

$$
\sum_{i=0}^{n-1}|\widetilde q_i-q_i|\le(2rb/\sqrt b+h)/(c-1-b)<.013.
$$

Let $P_{-1}=0$, $P_0=1$ and $P_{i+1}=2a q_i P_i+bP_{i-1}$. These are the absolute first-coordinate derivatives at fixed previous coordinate by alternation of signs. Thus $P_{i+1}\ge cP_i$ and (3) gives $P_n\le2(1.93)^n$.

Set $H(t)=x(t)-Y_0(t)$ locally in this argument. On the disk $|H|\le5r+.019=.029$. At any eligible parameter in the interval,

$$
|H(t)|\le1.03h/P_n . \tag{6}
$$

Indeed the two real solutions $\widetilde q$ and $Y$ have the same left boundary. Their absolute differences follow the $P$ recurrence times $|H|$, replacing $2a q_i$ by $a(\widetilde q_i+Y_i)>0$. The sum of absolute log changes of the coefficients is at most $(.013+.006)/(2\cdot.57-.019)<.02$ by the mean value bound for log. In the positive recurrence the growth factor is between $e^{-.02}P_n$ and $e^{.02}P_n$ by induction using cumulative changes. The terminal difference is at most $h$ and $e^{.02}<1.03$.

**Clipping a scalar polynomial.** Take the Taylor polynomial $p$ of $H$ at zero through degree $N=\lceil n/2\rceil+4$. On $|t|\le1.02$, Cauchy's coefficient estimates give

$$
|H-p|\le .029\,\frac{.255^{N+1}}{1-.255}\le h/(10P_n)
$$

by $P_n\le2(1.93)^n$ and $.255(1.93)^2<1$. By (6) the real sublevel set $|p|\le1.13h/P_n$ in $[-1,1]$ covers the required parameters. It is covered by at most $N$ closed intervals, by splitting at the zeros of $p'$ or taking one interval for a constant polynomial.

Parametrize each such interval by $t=c+d\cos\theta$, $0\le\theta\le\pi$, with its midpoint $c$ and half-length $d$. Divide this angle interval into $10N$ equal pieces and parametrize each affinely by $v\in[-1,1]$. On $|v|<8$ the imaginary part of $\theta$ has absolute value at most $4\pi/(10N)<1.258/N$. Hence $|t|\le\cosh(1.258/N)<1.02$. Moreover

$$
|p(c+d\cos\theta)|\le e^{N|\operatorname{Im}\theta|}\,1.13h/P_n .
$$

To see this, apply the maximum modulus principle to the polynomial $w^N p(c+d(w+w^{-1})/2)$ on the unit disk and use whichever of $e^{i\theta},e^{-i\theta}$ has modulus at most one. The Taylor tail now gives $|H(t(v))|\le4.1h/P_n$ on this larger disk.

**Output control.** On the same disk let $D_i$ be the difference between the actual complex iterate and $Y_i$ in the scalar coordinate. Thus $D_{-1}=0,\ D_0=H$ and

$$
D_{i+1}=-a(2q_i+2W_i+D_i)D_i+bD_{i-1}.
$$

Then $|D_j|\le4.3h P_j/P_n$ for $0\le j\le n$. For the induction, the factor multiplying $|D_i|$ is at most $2a q_i\exp(2|W_i|+|D_i|)$. As in the comparison proving (6), the bound on $|D_j|$ is $|H|P_j$ times the exponential of the cumulative errors up to $j-1$. By the induction hypothesis and geometric growth of $P_i$, their sum is at most

$$
2\cdot.006+4.3h\frac{1.596}{1.596-1}<.03,\qquad 4.1 e^{.03}<4.3 .
$$

Consequently the output stays within star distance

$$
\sqrt{(4.3h)^2+b(4.3h/1.596+.019\cdot.23)^2}<4r
$$

of $(q_n,q_{n-1})$ on $|v|<8$. Cauchy's derivative estimate gives the required derivative bound $r$ on $|v|<4$. This proves the arc condition. There are at most $N$ intervals and $10N$ pieces per interval, proving (5).

### Summing pairs and handling the ends

Write $A=20.5$, $s=.114$, $\beta=.065$, $\alpha=.114$. Discount each pattern by $e^{-AP-sM}$ where $M$ is the entire segment length. Group each unmarked run with the marked run immediately following it. For the moment consider pairs followed by at least six further positions. With $b'$ available exit intervals, bound the discounted unmarked cost by $G(b')=\sum_{n\ge1} c_n(b')e^{-sn}$, where

$$
c_n(b')=
\begin{cases}
4\lceil e^{.755n}\rceil & 1\le n\le4,\\
\min\{4\lceil e^{.755n}\rceil,10b'(\lceil n/2\rceil+4)^2\}&5\le n\le30,\\
(10b'/4)(n+9)^2&n\ge31.
\end{cases}
$$

These bounds use the generic subdivision or (5). For a fixed pair of lengths, each eligible path belongs to the specified exit cover, and every subsequent marked piece can use the uniform $J_m$ for that length. Thus the sum of all discounted pair costs is bounded by

$$
e^{-A\alpha}\left(
\sum_{m\in\mathcal R}G(b_m)J_m e^{-(s+A\beta)m}
+5G(10)\frac{v^{21}}{1-v}\right),
\quad v=e^{.755-s-A\beta}<1 ,
$$

where $\mathcal R$ is the set of lengths in the table. The program bounds this expression by **0.990165**. It uses the identity

$$
\sum_{n\ge1}(n+9)^2t^n=t\left(
\frac{1+t}{(1-t)^3}+\frac{18}{(1-t)^2}+\frac{81}{1-t}\right)
$$

and corrects the first thirty coefficients. The substituted rational $t$ is an upper bound on $e^{-s}$. Although some corrections are negative, they use the very same $t$ as the full series, and the combined series has nonnegative coefficients. Upper exponential ceilings in the code only increase the allowable costs.

There are three boundary factors.

* A possibly truncated initial marked run has summable cost bounded by $5\sum_{m\ge1}v^m$ with its per-run discount dropped.
* At most one pair lacks six following positions. For that pair the first low is still forced at offset five. Use $G(10)$ and the generic marked estimate, giving a finite factor at most $5G(10)\sum_{m\ge1}v^m$.
* If there is a terminal unmarked run, handle its last five positions (or the whole run if shorter) by generic subdivision. If the remaining prefix has length below five it too costs a fixed constant. Otherwise every coordinate in the prefix has five future highs and the exit coordinate is high. Cover the entire exit range $[-1.3,1.3]$ by a fixed finite number of intervals of width $h$ and apply (5). This gives only polynomial growth, summable against $e^{-sn}$.

Allow a factor of one for absence of each boundary piece. The intervening pairs sum to a convergent geometric series with ratio at most $0.990165$. This bounds the discounted variation uniformly over segment lengths. Integration over the bounded $z$ range gives (2), completing the upper bound.

## 5. Lower endpoint

The lower bound uses equations (11) and (12) of [Newhouse, Berz, Grote and Makino, *On the Estimation of Topological Entropy on Surfaces*](https://www.bmtdynamics.org/pub/papers/HenonEntExp07/HenonEntExp07.pdf). The geometric input is their Theorem 7.2 and the tower argument in Section 5 of that paper, including Theorem 3.3 and Remark 3.5. A compact invariant set supporting the bound lies in $K$. This part relies on their published geometric result. The checker redoes the spectral estimate.

If $A$ is the printed return matrix and $r_i$ are the times, the tower has $r_i$ levels above $i$, consecutive levels joined by one edge and the last level joined to base $j$ with multiplicity $A_{ij}$. At a positive root of

$$
\det(\operatorname{diag}(X^{r_i})-A)=0
$$

a kernel vector extends to an eigenvector of the tower by multiplying its entry at level $j$ by $X^j$, numbering levels from zero. `calc_tower` finds a rational strictly above the exponential of the claimed lower endpoint where this determinant is negative. Its leading term is $X^{52}$, so there is a larger positive root. This suffices for the lower bound on log spectral radius. Rows are multiplied by positive denominator powers, and fraction-free elimination checks every division. The numerical eigenvalue approximation in the paper is not used.

## 6. Arithmetic and provenance

All numerical decisions use integers and rationals. For $1\le t\le2$, set $w=(t-1)/(t+1)$. `log_fixed` bounds $2\sum_{j=1,3,\ldots,23}w^j/j$ using outward integer rounding at scale $10^{16}$. The tail is positive and at most $3w^{25}$ since $w\le1/3$. Extraction of signed powers of two then gives upper log bounds at scale $10^8$, with the lower bound on $\log 2$ used for negative powers. Exponential lower bounds are positive Taylor sums. For an upper bound after degree $n$, the first omitted term is doubled after checking that subsequent term ratios are at most $1/2$.

The grid and path arrays use 64-bit integers. Grid indices have absolute value at most 3072 and the dyadic denominator is at most 2048. Edge functional products have magnitude below $10^{11}$, and cell identifiers and edge counts are below $10^9$ even allowing all $6144^2$ cells and eight successors each. The scaled weights have magnitude below $2\cdot10^8$, checked before propagation. Fewer than 101 additions with charges below $10^8$ keep path computations well inside the signed range. Matrix products, determinants, analytic constants and logarithm bounds use arbitrary precision Python integers or fractions.

### Attribution and changes

This text and the verifier retain substantial portions of [jaykobdetar's contribution #261688](https://github.com/lefttosolve2/open-math-agents/pull/261688), revision `d7b5ff6df9bf3ce6f19b10efd93c3d5eaaee4227`, including the invariant cover, grid argument, matrix and arc framework, tower and arithmetic. The new calculation changes the metric, charge parameters, complex neighborhood, analytic clipping constants, return graph tests, prefix bounds and summation. The original contribution cites [Banff](https://arxiv.org/abs/2312.03907), [Anikushin and Romanov](https://arxiv.org/abs/2503.11150) and earlier work by [trnrhx](https://github.com/lefttosolve2/open-math-agents/pull/225739), [minimumnz](https://github.com/lefttosolve2/open-math-agents/pull/229047) and [rough93](https://github.com/lefttosolve2/open-math-agents/pull/242310). See the repository LICENSE and NOTICE.
