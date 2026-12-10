# Critical intensity of the planar Gilbert graph

For a homogeneous Poisson process in the plane with connection distance one, the critical intensity satisfies

$$83/100\ \leq\ \lambda_c\ \leq\ 219/100.$$

For a radio range of $R$ in this idealized model, divide both endpoints by $R^2$. The bounds give sufficient regimes for absence or presence of an infinite connected component. A finite network has a separate crossing or coverage probability.

The lower calculation starts from the marked-geodesic argument of laurilehtinen and minimumnz and adds a three-edge exclusion. The upper calculation improves the fresh-cell relay comparison by using all points of a reached cell and coupling its three fresh neighbours jointly. Both bounds are obtained by inequalities for the infinite-volume process. [Prior lower certificate](https://github.com/lefttosolve2/open-math-agents/pull/228565) · [Prior fresh-cell construction](https://github.com/lefttosolve2/open-math-agents/pull/241188) · [Kong and Yeh](https://arxiv.org/abs/math/0610751)

## Lower bound by marked shortest paths

Use the Palm process with a point at the origin and attach independent uniform $[0,1]$ marks to its points. An infinite component in a locally finite graph has vertices at every graph distance $n$. For each such vertex take a shortest path from the origin, minimizing the sum of internal marks among its shortest paths. All nonconsecutive path vertices are more than one unit apart. For each internal vertex $x_i$ put

$$A_i=B(x_i,1/2)\cap B(x_{i-1},1)\cap B(x_{i+1},1).$$

An off-path point in $A_i$ with mark below the mark of $x_i$ would provide a better path. A point shared by two lenses must correspond to consecutive centers, since nonconsecutive centers are more than one apart. Such a point would shorten the three-edge segment between their outer neighbours to two edges. Thus no point with any mark can lie in an overlap. Triple overlaps are empty. Boundaries have zero area.

Write $O$ for the union of the overlaps, $s_i=|A_i\setminus O|$, and $\phi(t)=\int_0^1e^{-tu}du$. The Poisson factorial moment formula, followed by integration over the named vertices' marks, weights each candidate path by at most

$$e^{-\lambda|O|}\prod_i\phi(\lambda s_i)\leq\prod_i\phi(\lambda|A_i|).$$

Indeed the derivative of $-\log\phi(t)$ is the mean of $u$ under an exponentially decreasing density on $[0,1]$, between zero and one half. The sum of the area removed from all lenses is $2|O|$. Counting ordered paths with the last product and with only two- and three-edge chords excluded gives an upper bound on the expected number of preferred paths. Dropping any other condition increases this integral of a nonnegative function.

### One-step integral

For successive displacement lengths $r,s$ and absolute turn $\theta$, the two neighbouring unit circles make angle $\delta=\pi-\theta$ at the middle vertex. At radius $0< u\leq1/2$ about that vertex the angular half-width of a visible arc is $\arccos((r^2+u^2-1)/(2ru))$, clipped to the range $[0,\pi]$. It is nonincreasing in $r$ and $u$ for the radii here. Using the upper ends of both radial bins and rounding the half-width down gives an inner arc. For half-widths $a,b$ on a circle of circumference $2K$, with center separation $0\leq\delta\leq K$, the overlap length is

$$(a+b-\delta)_+-(|a-b|-\delta)_++(a+b+\delta-2K)_+.$$

This follows by intersecting the intervals and their translates by $2K$. It is nonincreasing in $\delta$ for $a,b\leq K$. Use the smallest turn in the angular bin to obtain an inner area. Summing angular overlap times $\pi(2j-1)/(8h^2 K)$ for shells $j=1,\ldots,h$ gives a certified lower bound on $|A_i|$. The code sums this piecewise-linear expression by accumulating its changes of slope.

A two-edge chord is excluded only if $r^2+s^2+2rs\cos\theta>1$. Thus $r+s>1$ and the upper angle is bounded by using the upper endpoints of the radial bins, since $(1-r^2-s^2)/(2rs)$ decreases in each radius here. In particular $\theta<2\pi/3$. Integrate in polar coordinates over the surviving angle, allowing outward rounding of its endpoint. There are $n$ displacement-radius bins, $m$ angular integration bins and $K=4096$ angle ticks per half-turn. With both signs already counted, an angular interval of $l$ ticks at output radius bin $j$ indexed from one has measure $\lambda\pi(2j-1)l/(n^2K)$.

Because $\phi$ decreases, it suffices to round its argument down, then upper bound it by its Taylor sum through degree six. The argument is below one. These operations produce integer upper coefficients $T_{b,c,k}$ in units of $10^{-9}$, indexed by current and next fine radius bins and the next coarse absolute-turn band. Machin's identity and rational alternating series enclose $\pi$. The code encloses each cosine by Taylor's theorem with a directed remainder and the Lipschitz bound for uncertainty in its argument.

### Retaining one older edge

The input state records a coarse radius bin $A$ for the previous displacement, a fine bin $b$ for the current one, and an absolute-turn band $i$ between them. Write $B$ for the coarse bin containing $b$. For next coarse radius bin $C$ and turn band $k$, check both relative turn signs. For lengths $a,b',c$ and turns $\alpha,\beta$, the squared three-step distance is

$$a^2+b'^2+c^2+2ab'\cos\alpha+2b'c\cos\beta+2ac\cos(\alpha\mathbin\pm\beta).$$

Upper bound each cosine on its band, including the largest cosine on the sum or difference band. The expression with upper cosines is convex in each length separately, so its maximum on the radius box occurs at a corner. Discard a sign if even this maximum is at most one. Let $M_{B,A,i,C,k}$ count the surviving signs. Reflection gives equal one-step weights for the two choices. A positive upper transfer operator on the finite states is therefore

$$(Uv)_{A,b,i}=\tfrac12\sum_{C,k} M_{B,A,i,C,k}\sum_{c\in C} T_{b,c,k}\,v_{B,c,k},$$

where the units of $T$ are understood. The initial two edges contribute a finite factor. Each subsequent displacement introduces its middle lens, the two-edge restriction and the three-edge restriction. Iteration bounds the first moment by a constant times powers of $U$. A strictly positive vector satisfying $Uv\leq\rho v$ for some $\rho<1$ gives exponential decay and hence zero Palm probability of an infinite component. By stationarity and the Poisson expectation formula this also excludes an infinite component almost surely.

### Extending each half-disk without increasing overlap multiplicity

We also admit an outer shell point $z$ of radius $u=|z-x_i|>1/2$ if $|z-x_{i+1}|\leq 1$, $|z-x_{i-1}|\leq 1-u$, and $|x_i-x_{i-2}|>2u$. This extension is used only for internal vertices having an $x_{i-2}$. Such a point is strictly closest to $x_i$ among all path vertices of its index parity. Indeed every competitor within $u$ lies in the unit ball about $x_{i-1}$. Chordlessness excludes all of the same parity except $x_i$ and $x_{i-2}$, and the last distance inequality excludes $x_{i-2}$. Points in the original half-disk are also closest in their index parity. Thus each point belongs to at most two enlarged lenses. Any common point of distinct replacement lenses shortens the path between the two outermost neighbouring vertices, so the marked overlap argument applies without change. Distance equality on a circle has area zero.

For the extra shells use the previous turn and the previous two radius bins to lower bound $|x_i-x_{i-2}|^2=a^2+b^2+2ab\cos\alpha$ by interval arithmetic. Require this bound to exceed or equal the square of twice the largest outer radius (equality can be discarded on the final shell circle). With respect to the incoming center the arc half-width uses the cutoff $\cos\gamma\geq (r^2+2u-1)/(2ru)$. The right side increases with $u$ for $r\leq1$. At fixed $u>1/2$ its maximum over the radius bin is at one of the two endpoints, since it is a positive multiple of $r+(2u-1)/r$. The outgoing arc keeps the ordinary unit-distance formula.

At $\lambda=823/1000$ the calculation uses 512 fine radial bins, 128 half-disk shells, 13 optional outer shells of the same width, 256 angular integration bins, 32 coarse radial bins and 64 coarse absolute-turn bands per half-turn. Floating point iterations only propose a positive integer witness. The final check recomputes every component with bounded signed 64-bit integer arithmetic and verifies strict inequality, including for states never reached by the actual process. The first two edges and the unextended initial middle lens contribute only a finite factor.

## Adaptive certified radii

`run.py` uses a list of shell cutoffs for the same parity-nearest extension. It accumulates overlap contributions group by group so each radial shell enters only once. For each incoming state, it selects the largest cutoff below half of a lower bound on the distance between the current vertex and its predecessor two steps back. This avoids using a single radius for all extendible states.

The radial lower corner can certify the distance condition even for a negative cosine. For lengths $a,b\leq1$ and angle cosine $c$, set $g=a^2+b^2+2abc$. Wherever $g>1$, one has $g>b^2$ and hence $a+2bc>0$. Consequently $\partial_a g=2(a+bc)>0$. The other derivative is positive by symmetry. Once a lower-corner value exceeds one, increasing either radius along the rectangle preserves the inequality and can only increase the squared distance. The code uses a lower cosine endpoint first, so this argument applies to a single lower polynomial throughout the radial box.

The upper bound on $\phi$ from Taylor's degree-six polynomial remains valid for arguments up to two. The scalar inequality follows by applying the even Taylor polynomial bound to $e^{-tu}$ for each $u\in[0,1]$ and integrating. Coefficient matrices use the smallest checked unsigned integer width that covers the outward bound. Relative-sign counts are stored in two bit planes. Each multiplication computes only the incoming states assigned its particular cutoff. The final comparison splits each signed 64-bit witness value into a quotient and remainder in base $10^4$. The two resulting positive-integer matrix products are computed in binary64 with a verified upper bound below $2^{53}$ on every intermediate sum. This represents every product and sum exactly. Recombination uses signed 64-bit arithmetic with a separate overflow bound. The base table and two adaptive cutoffs exactly reproduced their independently computed single-cutoff matrices in a small-mesh replay.


At intensity $83/100$ the cutoff list is $[0,7,14,24,39,60,90,126]$ extra shells, with 224 base shells, 768 fine radius bins, 48 coarse radius bins, 1024 integration intervals and 128 turn bands. The minimum integer slack is positive in every state.

### A finite-distance reliability test

For a typical sensor with radio range one, at density $0.65$ the probability that its network component reaches distance 44 is at most 1%. At density $0.75$ the same guarantee holds at distance 115. These are one-sided, deliberately conservative bounds for the homogeneous Poisson model. Multiplying distances by $R$ and dividing densities by $R^2$ gives the version for another range. Removing sensors outside a finite observation window can only reduce reach.

Here is the calculation. Let $\lambda_0=823/1000$, and $A_{\max}=\pi((128+13)/256)^2$. For any lens area $A$ the ratio of one-step intensities $\lambda\phi(\lambda A)/(\lambda_0\phi(\lambda_0 A))$ is $(1-e^{-\lambda A})/(1-e^{-\lambda_0 A})$. This increases in $A$ for $0<\lambda<\lambda_0$: it is the probability mass of $[0,\lambda]$ in $[0,\lambda_0]$ under density proportional to $e^{-At}$, whose mass shifts toward zero as $A$ increases. Thus its value at $A_{\max}$, rounded upward to $q$, multiplies the certified one-step majorant at $\lambda_0$. This comparison applies at the underlying integral even when quadrature bounds were rounded. Four exact outward-rounded steps certify $U^4\mathbf1\leq 2v/\max v$. Thereafter $Uv\leq v$. The first two edges have total unconditioned factorial moment $(\pi\lambda)^2$. Reaching distance $L$ implies a graph-distance sphere of radius $n=\lceil L\rceil$ is nonempty, so for $n\geq6$ the probability is at most $2(\pi\lambda)^2q^{n-2}$. The program obtains $q=1699/2000$ and $2349/2500$ in the two examples using exact exponential enclosures.


## Upper bound by a three-neighbour exploration

The model has a planar Poisson process of intensity \(\lambda\), with an edge between points at distance at most one. We add the origin. At \(\lambda=219/100\), the component of the origin has a positive probability of being infinite. The proof compares it with **independent site percolation on the triangular lattice** by coupling the three trials leaving a nonroot site jointly.

## Which information is revealed

Partition the plane into the Voronoi hexagons of a triangular lattice of spacing \(d\) with \(2d/\sqrt3<1\). A cell's points therefore form a clique. On entering a cell from its parent the only information revealed about its Poisson process is that it hits a specified measurable subset \(D\). The subset is known from the parent's data. The full configuration is first revealed when this cell is processed.

Process reached cells in breadth-first order. When processing the parent, test and mark every previously untested neighbour, marking all physical failures and all successes discarded by the monotone coupling as tested. Finish this full block before any of its children is processed. A retained child and its parent have exactly two common lattice neighbours. Both were marked before this child is processed, even if the parent itself skipped their tests because earlier blocks had marked them. Thus the parent and the two common neighbours are unavailable. At most the three forward directions remain. This is the three-daughter observation of the companion exploration. Before exposing their point processes, choose the incoming subset in each from the source configuration. If there are fewer than three fresh neighbours, project the three-coordinate law onto the needed coordinates, or use independent dummy destination processes in the previously seen directions. Conditional on the source configuration the three physical hit bits are independent. The conditional distribution before revealing the source is generally a mixture of product distributions.

For every possible input type the computation shows that this latter law strictly dominates product Bernoulli(1/2) on the three-bit cube on every nonconstant increasing event. There are exactly 18 such events. Encode each event by its eight-bit incidence mask. An increasing event in one more dimension is the pair of increasing events at coordinate values zero and one, with the former contained in the latter. This recursion enumerates every event. The empty event and whole cube give equality for every probability law.

There are finitely many input types and events. Hence there exists a single \(p>1/2\) for which all the inequalities with product Bernoulli(\(p\)) continue to hold. Quantitatively, increasing the individual Bernoulli probability by \(\delta\) changes the probability of any event by at most \(3\delta\), by the common-uniform coupling. A positive joint margin for an event intersected with entry is also a lower bound for its conditional margin because the entry probability is at most one.

The finite Strassen theorem gives physical and iid three-bit vectors \(Y,B\) with \(B\le Y\) coordinatewise. Implement it by drawing \(B\) from the coupling conditional on the physical hit bits and the previously established source input type. This extra randomization uses **only the bits**, so it leaves the separate destination processes distributed as independent Poisson processes conditioned on their specified hit or miss events, once the processed source configuration is revealed. In particular, retaining a successful destination discloses no further information about its points. Conditional on the history before each source's configuration is revealed, its Bernoulli block is an iid product with fixed parameter \(p\). Induction gives the independent site exploration. [Finite Strassen theorem](https://projecteuclid.org/journals/electronic-communications-in-probability/volume-4/issue-none/On-Strassens-Theorem-on-Stochastic-Domination/10.1214/ECP.v4-1005.full)

For initialization, condition on the positive-probability event that the root hexagon contains a point of every needed source type and that all six first-generation destination subsets are hit. One can use one fixed positive-area type per direction. The origin connects to all these points because the root cell is a clique. Conditional on the actual root data and these six hits, the destination laws have precisely the input form above. Supercritical site percolation has positive probability of an infinite root cluster also when the root and all six neighbours are forced open. Thus the coupled Gilbert component is infinite with positive probability. [Triangular site threshold](https://www.ihes.fr/~duminil/publi/2013lecture_notes_percolation.pdf)

## The whole-cloud certificate

Subdivide every hexagon sector into \(k^2\) congruent source triangles and further into \(m^2\) fine triangles, where \(k\mid m\). The destination mask for a source triangle contains precisely those fine triangles for which all nine vertex pairs have distance at most one. This test is sufficient and necessary because every difference of points in the two triangles is a convex combination of differences of vertex pairs. Membership in this mask is the actual exploration rule, so the incoming shape \(D\) is known exactly as a finite union of fine triangles. Almost surely the Poisson process puts no points on tile boundaries.

In the integer oblique coordinates of `mesh`, squared distance is proportional to \(N(x,y)=x^2+xy+y^2\). Each fine triangle's vertices differ from its centre by the vectors \((-1,-1),(2,-1),(-1,2)\), times an orientation sign \(t\). For the displacement \(z=(x,y)\) from a source vertex to the fine centre, the largest squared distance to a fine vertex is therefore \(N(z)+3+3\max(tx,ty,-t(x+y))\) in these units. The checker applies this identity to all three source vertices. Two bounds from the coarse circumradius \(r=d/(3k)\) speed up the calculation. Coarse centres at distance at most \(1-2r\) guarantee every pair is in range. At distances greater than \(1+r\), every point of the destination coarse triangle is farther than one from the source centre, ruling out universal reach. Reflection \((x,y)\mapsto(-x-y,y)\) fixes the incoming axis and exchanges the two lateral directions; checking every increasing event for one representative thus checks its reflected parent too.

When a source is processed, for each direction choose an occupied source triangle with the largest certified visibility value. Using its mask in that destination gives conditional success probability at least the largest of the stored lower values. Different directions may use different points. Every chosen source point connects to the incoming point by a unit edge within the common hexagon.

Use coarse bins of the stored probabilities and give each bin the smallest probability in it, rounded down. For a clipped vector of three integer levels \(t\), let \(S_t\) be the set of fine triangles whose source type lies below all three thresholds. The maximum levels \(L\) satisfy

\[
\Pr(L\le t,\ D\text{ hit})
=e^{-\lambda |H\setminus S_t|}
 -e^{-\lambda(|H\setminus S_t|+|D\cap S_t|)}.
\]

The identity expresses independent Poisson void probabilities in disjoint sets. The empty-cloud convention is irrelevant because the event requires a point of \(D\). All areas here equal integer counts times the common fine-triangle area. Prefix sums on the three-dimensional histogram compute both counts.

To recover the three hit-bit probabilities, attach three independent uniform thresholds. On one axis with sorted lower probabilities \(b_0,\ldots,b_{s-1}\), the interval of thresholds between \(b_j\) and \(b_{j+1}\) gives failure exactly when the level is at most \(j\); use \(b_s=1\). The interval below \(b_0\) can never produce failure on entry. Summing the CDF against these nonnegative interval lengths requires that bit to fail. Selecting its last level leaves the bit unconstrained. Applying both operations along the three axes produces all eight joint required-failure probabilities. Inclusion–exclusion on the three-bit lattice converts these to exact-pattern probabilities. The Bernoulli parameters actually achieved in the physical process are at least those used here, which preserves every increasing-event inequality.

The exponential table starts from alternating Taylor bounds at a single fine-tile area, using rational lower and upper enclosures for \(\sqrt3\). Outward fixed-point multiplication builds all subsequent powers; both endpoints of every table entry are checked. A difference of floored table entries approximates its CDF within two units on the \(10^{11}\) scale. Integrating an axis against nonnegative weights of total at most one adds at most one unit of downward error. Three axes and at most eight inclusion–exclusion terms therefore give an absolute error of at most \(8(2+3)=40\) units per output atom. Both an event and its complement give certified lower bounds for its signed margin. Multiple binnings are permitted because each gives a valid lower comparison for the same physical law. No untested parent/event combination can contribute to a positive final answer.


Run `python -I run.py` with NumPy. The final line gives the two rational endpoints.

For the upper calculation, the hexagon spacing is $137/200$, with 78 coarse and 390 fine subdivisions per side. There are 36,504 incoming triangle types, 18,330 reflection representatives and 18 nontrivial increasing events. The minimum certified joint margin is $16241/50000000000$. The geometry table evaluates each translated pair of triangles once per relative orientation.
