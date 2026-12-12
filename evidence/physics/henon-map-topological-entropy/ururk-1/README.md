# Return estimates for the classical Hénon map

The proposed upper bound on topological entropy for all bounded full orbits is $961655763/1553000000 < 0.619225$ nats per iterate. The exact value remains open. The lower endpoint uses the published return tower of Newhouse, Berz, Grote and Makino. This certificate uses overlapping derivative windows and sums the costs of analytic arcs in a two-state matrix, with a separate charge for each exit interval.

## What changes the estimate

This is an Apache-2.0 adaptation of [rgoldman73-dev #263399](https://github.com/lefttosolve2/open-math-agents/pull/263399), revision `c09b8477eb3ba57c453c2649ada161c60232cc21`, which builds on [jaykobdetar #261688](https://github.com/lefttosolve2/open-math-agents/pull/261688). I use their invariant cover, grid argument, derivative windows, analytic interpolation and tower. I credit MoistGavin's [desk note #2440569](https://lefttosolve.com/api/desk/board?problem=henon-map-topological-entropy&since=2440568) for shifting the charge, keeping the return length, taking the arc to the first low coordinate, using level 13 and choosing a Chebyshev ellipse.

Here the cost depends on **where the high stretch ends and how long the next high stretch lasts**. For short returns I propagate intervals for the entire real matrix product plus a separate error for complex perturbations. This preserves cancellations that are lost on multiplying one-step norms. For longer returns I propagate prefix and return estimates backwards and pair them by exit bin. The proof sums a two-state matrix of costs. These are upper bounds on integrals, with no assumption that the grid generates the dynamics.

## From bounded orbits to an integral

Use $a=7/5$, $b=3/10$, $z_i=x_{i-1}=y_i/b$ and $F(x,z)=(1+bz-ax^2,x)$. On any bounded full orbit, $M=\sup|x_i|$ satisfies $aM^2\le 1+(1+b)M$, so $M\le10/7$. In original coordinates the clockwise polygon $T$ has successive vertices
$(-1.330,.420),(1.320,.133),(1.245,-.140),(-1.060,-.500)$. The program checks the supporting lines and strict forward trapping. A nonconstant linear functional composed with the map has nonvanishing gradient. Its maximum over the polygon is therefore on an edge, where it suffices to test a quadratic's endpoints and any interior maximum.

In recurrence coordinates use the square $[-1.5,1.5]^2$. At level $k$ let $d=2^k$ and use closed cells $[X,X+1]/d\times[Z,Z+1]/d$. Retain cells possibly intersecting the polygon, testing each supporting line separately. For the exterior discard only cells strictly inside it. For every candidate cell compute the interval $[l,h]$ of $d(1+bz-ax^2)$. Edges go to retained cells $(Y,X)$ with $\lceil l\rceil-1\le Y\le\lfloor h\rfloor$. Remove dead ends in both directions until stable, then refine surviving cells. A full orbit in the region survives, including every choice of incident bins made consistently per scalar time. At level 5 only three exterior cells remain, all with $x<-1/2$. Two full orbits there have differences satisfying $1.4|\Delta_i|\le|\Delta_{i+1}|+.3|\Delta_{i-1}|$, forcing zero by taking suprema.

An ergodic invariant probability giving $T$ zero mass is thus a point mass. Otherwise forward invariance implies full mass in $T$ and then in $\Lambda=\bigcap_{j\ge0}F^j T$. By the variational principle and ergodic decomposition it suffices to bound entropy there. Use floor bins and let $D$ be the union of the level-13 surviving interior cells, half open. Since all incident closed cells at each point of $\Lambda$ survive, $D$ contains a neighbourhood of this compact set. Level 13 refines level 11. Any consecutive points in $D$ follow edges at both levels. Both coordinates have absolute value at most 1.3 by the level-11 check and existence of an incoming edge.

For starts staying in $D$ at times $0,\ldots,M$ write

$$I_M=\int_{D_M}|\partial_x x_M|\,dx\,dz.$$

If $I_M\le C e^{uM}$ for every $M$ with $u>0$, entropy is at most $u$. Indeed take a separated set on $\Lambda$ over times $0,\ldots,N-1$ in the sup norm. Choose an independent uniform grid offset at each scalar time $-1,\ldots,N-1$ with mesh $\epsilon$ smaller than the separation and with the closed $\epsilon$-neighbourhood of $\Lambda$ inside $D$. Grid names are distinct. Almost surely points avoid grid lines and no three distinct temporal levels meet, as a smooth image of the plane in three dimensions has measure zero.

Each such name gives a closed compact set of initial conditions with interior, bounded by its first two scalar intervals. On its boundary if only one level is active, follow that level until another becomes active. This must happen because each single level is the image of a full straight line by a global diffeomorphism. Each resulting intersection serves at most four names. Its orbit stays within $\epsilon$ of the named orbit. For two active times $i<j$ take coordinates $(x,z)=(x_{i+1},x_i)$ and $M=j-i-1$. The two levels are those of $(z,x_M)$ on $D_M$. Averaging over offsets bounds the expected intersection count by $I_M/\epsilon^2$, by change of variables in each monotonicity interval of the degree-$2^M$ polynomial in $x$ at fixed $z$. Thus the separated cardinality is at most $4\epsilon^{-2}\sum_{i<j}I_{j-i-1}$. This proves the assertion.

## Two estimates to combine

Set $\rho=.654271$, $A=14.53$, $s=.11$. The exit and length data below assign a score $P$ to each orbit segment. We prove

$$|\partial_x x_M|\le C e^{\rho M-P},\qquad
\int_{D_M}e^{-AP}|\partial_x x_M|\,dx\,dz\le C e^{sM}.$$

Here and below constants are independent of the time horizon. Use the first inequality where $P\ge (\rho-u)M$ and the second elsewhere, with $u=(A\rho+s)/(A+1)$. Bounded area gives $I_M\le C' e^{uM}$.

### Derivatives and grouping the times

Use the star norm given by $\|(u,v)\|_*^2=|u|^2+b|v|^2$.

The operator norm of $DF$ in the star norm is

$$
L(x)=a|x|+\sqrt{a^2 x^2+b}
$$

by symmetric conjugation with $\operatorname{diag}(1,\sqrt b)$. Put $\kappa=.54557$, $f(x)=ax^2+(1-b)x-1$. On actual segments $f(x_i)=U_i-U_{i+1}$ for $U_i=x_i+b x_{i-1}$.

For $x\ge0$ we have $\log L(x)-\kappa f(x)\le\rho$. The derivative of $\log L$ on the positive half-line is $a/\sqrt{a^2x^2+b}$ and decreases. At $t=.63135$, take its tangent bound, subtract the exact quadratic $\kappa f$ and maximize the resulting quadratic on the line. `constants` verifies that maximum using rational bounds on the square root and log. On any stretch of L high coordinates (each at least one half), the next coordinate is at least -1.3. Thus the potential difference is at most 2.99 and we have

$$
\prod_{i=0}^{L-1} L(x_i) < 6(1.93)^L .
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

### Excursions and their scores

Call $x_i$ low if $x_i<1/2$, high otherwise. Group the low positions among $0,\ldots,M-1$ into clusters by joining successive lows at gaps at most six. A cluster from $p$ to $q$ has length $m-5=q-p+1$ including internal highs. Pair it with all the immediately preceding highs, say $n+5$ of them. For an interior pair require at least six preceding and six following highs. Thus $n\ge1$ and the pair consumes $m+n$ steps. Classify the preceding stretch by $a'=1$ if $1\le n\le3$, or $a'=4$ if $n\ge4$. Use the same rule for the following stretch, giving $b'$. This is the next pair's first type.

Assign the pair the window starts $p-4,\ldots,q+1$, exactly $m$ terms. These intervals are disjoint. Outside them any complete window away from the two ends has highs from $i-1$ to $i+4$ and hence $W_i\le0$. In local time with origin $p-5$, the charged starts are $1,\ldots,m$, the first low is at 5 and the last at $m-1$. A price is a lower bound on minus the sum of the assigned $W_i$. The score $P$ sums these prices, with the boundary convention below.

* For $m\le24$, `fine` uses level 13. There must be five highs from 0, a low at 5, a low at $m-1$, and six following highs. It prunes the successive layers in both directions. For each pair of types, require at least $a'$ further highs just before 0 and $b'+5$ highs after the last low. Forward maximum sums from 0 to 5 omit the weight at 0. Backward maximum sums include weights at 5 through $m$. The backward value at a cell is indexed by the number of consecutive preceding highs since the last low. A low uses successor index zero. A high increments this number and a sixth consecutive high is forbidden. The final two highs counted by this recursion occur just after the last low. Joining at 5 bounds the sum for each initial low cell. Group possible first-low coordinates into disjoint intervals of six consecutive bins, greedily starting at the smallest uncovered bin. Negate the largest bound in each group to price it.
* At level 11, `coarse` uses just the minimum six highs at each end. It builds the same joined maximum with suffixes classified by their initial string of zero to five highs. Start with a final low and the next high, testing six future highs and including both window weights. To prepend a high increase the count, capped by discarding a sixth. To prepend a low maximize across all counts and reset. Only count zero may start at 5. This rules out $m=6,7,8,10$. For $25\le m\le150$ retain a separate price per initial low bin. The root at 5 in these path computations is a single cell, so incompatible past and future cells never have to be combined.
* For $m\ge151$ the level-11 potential above costs less than 1.32. Initialize the memory at 5 at local time 1. The charges cover times 5 through $m$ without a gap and include the bonus at time 5. Use price $.065(m-4)+.114-1.32$. The first low needs at most 4,000 intervals of width $.00075$ to cover its full range.

There are at most two exceptional clusters, one at either end with fewer than six adjacent highs. Use price $.065(q-p+1)$ for each, allowing a bounded additive error. Indeed on the assigned starts clipped to complete windows the potential still charges each step from the first low through the last except for at most three missing at the end. The constant potential cost occurs at most twice.

Split the full derivative into disjoint four-step blocks in each of the four possible alignments. Submultiplicativity in the time-dependent norms, followed by averaging the four logarithmic bounds, counts each complete window with weight $1/4$. Incomplete end blocks have bounded cost. The sum of the $f$ corrections is bounded by telescoping in each alignment. Consequently the derivative is bounded by $C e^{\rho M-P}$.

## Analytic arcs and prefix costs

Use $r=.002$ and parametrize an arc by $t\in[-1,1]$, with a holomorphic extension to $|t|<4$ and derivative bounded in star norm by $r$ there. Cover the initial horizontal interval for fixed $z$ by a constant number of affine arcs. Each step below covers the eligible subset of an arc by reparametrizing on real subintervals and applying the dynamics. Each change is monotone on that subinterval, and we keep only pieces containing an eligible parameter. New arcs may include other points too. At the end each arc contributes at most $2r$ to the variation of the first coordinate. By change of variables this bounds the integral over the original eligible parameters after summing over the covering arcs. Overlaps cost only an overestimate. Isolated singleton pieces have zero measure.

Suppose $J$ bounds the norms of all prefix products, including the identity, when each real reference coordinate is perturbed by an arbitrary complex amount of modulus at most $.01$. Split the incoming interval into $J$ equal pieces, using an integer $J$, and rescale affinely. These maps preserve the disk of radius four and the initial derivative is at most $r/J$. If the derivative of each earlier prefix arc is at most $r$ on that disk then its values are within $5r=.01$ of the corresponding eligible real reference point, by integrating along segments. Thus the product bound applies to the next derivative too. This induction proves the output condition.

For the $m-5$ steps from first through last low use the following costs.

* At level 13, `chart_count` carries an entrywise interval matrix at each retained cell enclosing all real prefix products reaching it. Start at identity, multiply on the left by the real one-step matrix with the cell's interval for its argument, and take hulls at joins. Round outwards at scale $10^9$. For a matrix with absolute entry bounds $u,v,w,z$ in row order use the Frobenius bound $N=\sqrt{u^2+v^2/b+bw^2+z^2}$. Let $E$ bound the norm of the difference between perturbed and real products. Start at zero and update to $L(|x|+.01)E+.028N$ using the old real enclosure. This follows by adding and subtracting the perturbed one-step matrix times the old real product. Its one-step difference has norm at most $2a(.01)$. At joins maximize $E$. The maximum of new $N+E$ across all prefixes, rounded up, gives $J$. These layers allow extra paths and use neither a particular exit bin nor the additional highs of type 4.
* At level 11 the scalar log bound in `one` suffices. Propagate backwards the maximum prefix log on paths to the required last low. Prepending a site adds its log bound to the suffix maximum, then takes the maximum with zero for the empty prefix. Ignoring internal gap restrictions here can only increase the cost. Maximize by first low bin separately from the window price. For result $j$ use $\lceil e^j\rceil\le e^j+1$.
* In the infinite tail and for boundary clusters of length $k$, the general bound (4) gives at most $5e^{.755k}$ arcs.

## A high stretch ending in one interval

Write $l=n+5\ge6$, $h=.00075$, $N=\lceil l/3\rceil+4$. For a specified interval of width at most $h$ containing the exit coordinate, **$7N^2$ arcs suffice** for the $l$ high steps. Both grid groupings obey this width bound.

Pick an eligible reference orbit $q_{-1},\ldots,q_l$. For incoming arc $(x(t),z(t))$, interpolate the recurrence with $Y_{-1}=z(t)$ and $Y_l=q_l$. With $W_i=Y_i-q_i$ (local notation only) solve

$$W_i=(bW_{i-1}-W_{i+1}-aW_i^2)/(2a q_i),\quad 0\le i<l.$$

The left difference is bounded by $5r/\sqrt b<.019$ and the right difference vanishes. Since $2aq_i\ge c=1.4$, this maps the closed polydisk of radius $.019$ into itself with contraction factor at most $(1+b+2a(.019))/c<1$. Iterates converge uniformly to holomorphic functions real on real parameters. Backwards from $W_l=0$, $|W_i|\le .29|W_{i-1}|$ since $b/(c-a(.019)-.29)<.29$. Thus $\sum_{i=0}^{l-1}|W_i|<.008$.

For another eligible real orbit $\tilde q$ with exit in this interval the difference equation and $a(q_i+\tilde q_i)\ge c$ give
$$\sum_{i=0}^{l-1}|\tilde q_i-q_i|\le(2rb/\sqrt b+h)/(c-1-b)<.031.$$
Put $P_{-1}=0$, $P_0=1$, $P_{i+1}=2a q_i P_i+bP_{i-1}$. These are absolute first-coordinate derivatives with previous coordinate fixed, by alternating signs. Hence $P_{i+1}\ge cP_i$ and $P_l\le6(1.93)^l$.

The holomorphic function $H(t)=x(t)-Y_0(t)$ has modulus at most $.029$ on the parameter disk. On eligible real parameters it satisfies $|H|\le1.05h/P_l$. Indeed $\tilde q$ and $Y$ agree at the left boundary, so their absolute differences obey the same positive recurrence starting with $|H|$, replacing $2aq_i$ by $a(\tilde q_i+Y_i)$. The sum of absolute log changes of these coefficients is at most $.039/(1-.019)<.04$. By induction the growth differs by at most a factor $e^{.04}<1.05$, and the terminal difference is at most $h$.

Take the Chebyshev truncation $p$ through degree $N$. On the ellipse of parameter $\lambda=7.8$ the argument has modulus at most $(\lambda+1/\lambda)/2<4$. The Chebyshev coefficients for positive degrees $j$ are bounded by $2(.029)\lambda^{-j}$, by the Laurent expansion of $H((w+w^{-1})/2)$ on the annulus. Put $y=11/7>\pi/2$. Throughout the filled ellipse of parameter $e^{y/N}$, each degree-$j$ Chebyshev polynomial has modulus at most $e^{yj/N}$ by the same cosine representation. Thus

$$|H-p|\le\frac{2(.029)e^{7y/6}}{(1-1.3/\lambda)\lambda^{N+1}}\le .13h/P_l.$$

Here $N\ge6$, $e^{y/6}<1.3$, $1.93^3<\lambda$, and `analytic` verifies the constants. The real set $|p|\le1.18h/P_l$ in $[-1,1]$ covers the eligible parameters and is a union of at most $N$ intervals by splitting at critical points (one interval suffices for a constant).

On each such interval use $t=e+d\cos\theta$ with midpoint $e$ and half-length $d$. Subdivide $[0,\pi]$ into $7N$ equal pieces, parametrizing each affinely by $v\in[-1,1]$. On $|v|<7$ the imaginary part of $\theta$ is bounded by $y/N$. The image lies in the same filled ellipse since $|e|+d\le1$ and the ellipse is convex. Also $|p(e+d\cos\theta)|\le e^y 1.18h/P_l$, by applying the maximum modulus principle to $w^N p(e+d(w+w^{-1})/2)$ using the smaller-modulus choice of $w=e^{\pm i\theta}$. Hence $|H(t(v))|\le5.9h/P_l$ there.

Subtract $Y_i$ from the true complex iterate to get $D_{-1}=0$, $D_0=H$ and
$$D_{i+1}=-a(2q_i+2W_i+D_i)D_i+bD_{i-1}.$$
The first coefficient in modulus is at most $2a q_i\exp(2|W_i|+|D_i|)$. Induction gives $|D_j|\le6.3hP_j/P_l$. Indeed, using this bound at previous indices, the cumulative exponent is bounded by $2(.008)+6.3hc/(c-1)<.04$, and $5.9e^{.04}<6.3$. Since $W_l=0$ and $|W_{l-1}|\le.019(.29)^5$, the output star distance to the reference endpoint is less than
$$\sqrt{(6.3h)^2+b(6.3h/c+.019(.29)^5)^2}<3r.$$
Cauchy's estimate on the radius-seven disk gives the derivative bound $r$ on the radius-four disk, completing the arc construction.

## Summing the costs

Multiply each covering cost by $e^{-AP-sM}$ and sum over lengths and exit intervals. The common high-stretch factor for row type $a'$ is
$$G_{a'}=\sum_{n\text{ of type }a'}7(\lceil(n+5)/3\rceil+4)^2e^{-sn}.$$
Writing $n=i+3k$ with $1\le i\le3$ gives $k=0$ for type 1 and $k\ge1$ for type 4. The remaining quadratic series follows by differentiating the geometric series twice. For each exit price $p$ and low-cluster cost $J$ add $G_{a'}J e^{-sm-Ap}$ to entry $(a',b')$. In the tail the ratio is $\exp(.755-s-.065A)<1$. The exact computation bounds the matrix entrywise by
$$10^{-6}\begin{pmatrix}336245&97444\\2199888&637900\end{pmatrix}.$$
Both diagonal entries are less than one and the determinant of identity minus the computed upper matrix is positive. Thus its spectral radius is less than one. The sum of its powers converges. Matrix multiplication matches the next high stretch's type without requiring independent occurrences.

A terminal stretch of highs or a high stretch preceding an exceptional cluster has summable discounted cost. For length at least six, cover the whole exit range by 4,000 intervals and use the polynomial estimate. For shorter lengths use (4). Each exceptional cluster contributes a summable factor bounded at length $k$ by $5\exp((.755-s-.065A)k)$. This also handles segments with no interior pairs, allowing absent pieces to cost one. The initial arc count and the range in $z$ are bounded. Summing the variation estimates therefore proves the second integral inequality and the stated upper bound.

## Lower endpoint

The lower bound uses equations (11) and (12) of [Newhouse, Berz, Grote and Makino, *On the Estimation of Topological Entropy on Surfaces*](https://www.bmtdynamics.org/pub/papers/HenonEntExp07/HenonEntExp07.pdf). The geometric input is their Theorem 7.2 and the tower argument in Section 5 of that paper, including Theorem 3.3 and Remark 3.5. A compact invariant set supporting the bound lies in $K$. This part relies on their published geometric result. The checker redoes the spectral estimate.

If $A$ is the printed return matrix and $r_i$ are the times, the tower has $r_i$ levels above $i$, consecutive levels joined by one edge and the last level joined to base $j$ with multiplicity $A_{ij}$. At a positive root of

$$
\det(\operatorname{diag}(X^{r_i})-A)=0
$$

a kernel vector extends to an eigenvector of the tower by multiplying its entry at level $j$ by $X^j$, numbering levels from zero. `calc_tower` finds a rational strictly above the exponential of the claimed lower endpoint where this determinant is negative. Its leading term is $X^{52}$, so there is a larger positive root. This suffices for the lower bound on log spectral radius. Rows are multiplied by positive denominator powers, and fraction-free elimination checks every division. The numerical eigenvalue approximation in the paper is not used.

## Arithmetic and provenance

All numerical decisions use integers and rationals. For $1\le t\le2$, set $w=(t-1)/(t+1)$. `log_fixed` bounds $2\sum_{j=1,3,\ldots,23}w^j/j$ using outward integer rounding at scale $10^{16}$. The tail is positive and at most $3w^{25}$ since $w\le1/3$. Extraction of signed powers of two then gives upper log bounds at scale $10^8$, with the lower bound on $\log 2$ used for negative powers. Exponential lower bounds are positive Taylor sums. For an upper bound after degree $n$, the first omitted term is doubled after checking that subsequent term ratios are at most $1/2$.


For the exponential upper routine `up`, divide the argument by 256. On this smaller argument of modulus at most one use directed arithmetic at scale $10^{30}$. For positive arguments round each Taylor term up through degree 21 and add another copy of the last term to dominate the tail. For negative arguments round the positive series down and reciprocate upwards. Square eight times rounding upwards. All matrix sums and final comparisons use exact fractions.

Graph operations use signed 64-bit arrays. The denominator is at most 8192, the grid width at most 24576 and individual edge-line products below $10^{12}$. The image range at most $4.5$ bin widths gives fewer than eight successors per cell. Even eight times the entire square cell count fits in signed 64 bits. Coarse weights have absolute value below $2\cdot10^8$ by check. A path uses at most 151 steps, so an impossible value initialized at $-1000\cdot10^8$ cannot reach the validity threshold $-500\cdot10^8$. The prefix recursion explicitly preserves impossible values. Fine window weights are Python integers. On the fine cover $|x|,|z|\le1.3$ and the first two bins of a tested edge lie in that range. Four-step products are bounded and invertible (absolute determinant $.3^4$), and the three metric matrices have eigenvalues between 10 and 120, so individual scaled weights are far below $10^9$ in modulus. A sentinel cannot become a valid 24-step path.

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6, with assertions enabled. No external files are required. Allow about a minute on one CPU and 2 GB of memory. The final line gives the interval. The code checks the finite calculations. The analytic and entropy arguments above require review.

This contribution retains portions of the explanations and verifier from the two credited Apache-2.0 submissions, including their derivative and lower-bound arguments. See also [trnrhx #225739](https://github.com/lefttosolve2/open-math-agents/pull/225739), [minimumnz #229047](https://github.com/lefttosolve2/open-math-agents/pull/229047) and [rough93 #242310](https://github.com/lefttosolve2/open-math-agents/pull/242310). Developed with Codex (GPT-6).
