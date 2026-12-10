# Exact lower and upper bounds for the classical Hénon map

For \(H(x,y)=(1+y-7x^2/5,3x/10)\) on the compact set \(K\) of bounded full orbits, the verifier certifies
\[
0.46469925638150\le h_{\mathrm{top}}(H|_K)\le 1309/2000.
\]
This updates the draft with an independently verified upper bound. [PR #225739](https://github.com/lefttosolve2/open-math-agents/pull/225739) and [PR #229047](https://github.com/lefttosolve2/open-math-agents/pull/229047) are pending and give narrower upper endpoints using adapted matrix metrics.

Run the combined verifier inside the project's Python sandbox.

~~~sh
python3 -I run.py
~~~

## Lower endpoint

Newhouse, Berz, Grote and Makino give the return times \(r_i\) and crossing multiplicities \(A_{ij}\) in equations (11) and (12) of [On the estimation of topological entropy on surfaces](https://www.bmtdynamics.org/pub/papers/HenonEntExp07/HenonEntExp07.pdf). Section 5 constructs the return tower from those data, and Theorem 7.2 supplies the geometric enclosure properties. The program creates \(r_i\) levels for each source rectangle. Each level except the last has one edge to the next level. The last has \(A_{ij}\) edges to the first level for rectangle \(j\). Section 5 applies Theorem 3.3 and Remark 3.5 to this tower to obtain the lower bound \(\log\rho(B)\) from its nonnegative adjacency matrix \(B\). The planar entropy bound applies to a compact invariant subset by Remark 2.2. That subset lies in \(K\), so entropy monotonicity gives the same lower bound on \(K\).

The program iterates \(B\) on a vector of ones to generate positive integer weights. For the resulting positive vector \(v\), it verifies \(qv\le Bv\le Qv\) componentwise for rationals \(q,Q\). Iterating the inequalities bounds \(\rho(B)\) between \(q\) and \(Q\). This uses integer arithmetic and holds for any positive vector satisfying the inequalities.

For \(x>1\), write \(y=(x-1)/(x+1)\). The first \(m\) terms of \(2\sum_{j\ge0} y^{2j+1}/(2j+1)\) bound \(\log x\) below. The positive remainder is at most \(2y^{2m+1}/((2m+1)(1-y^2))\). Rational comparisons at \(q\) and \(Q\) enclose the printed tower's \(\log\rho(B)\) between \(0.46469925638150\) and \(0.46469925638151\). Section 5 prints a numerical approximation of \(0.4646992601904559\), which is outside this enclosure. The lower endpoint here uses the matrix entries and return times printed in the paper.

## Bounded orbits and recurrence localization

Write \(x_n\) for the first coordinate. Then \(y_n=3x_{n-1}/10\) and \(x_{n+1}=1+3x_{n-1}/10-7x_n^2/5\). For \(M=\sup_n|x_n|\) along a bounded full orbit this implies \(7M^2/5\le1+13M/10\) and hence \(M\le10/7<3/2\).

We partition \([-3/2,3/2)\) into half-open bins of equal width through twelve binary refinements. A state records its current and previous bins. Its image has previous bin exactly the current one. The possible next current bins are bounded using the extremal values of the previous coordinate and the current coordinate squared, all in integer arithmetic. At every step we retain states in strongly connected components with directed cycles. Next we refine orthogonally by a factor of sixteen in the one-dimensional bins that meet a small rational neighborhood of the positive fixed point, expanding the kept states into the corresponding child states. The same integer transition construction works for the resulting nonuniform bins.

For an ergodic invariant measure, the states of positive measure belong to one cyclic strongly connected component. For any two such states, ergodicity gives a forward segment from the first to the second that lies almost everywhere in the union of the positive-measure states. This accounts for every invariant ergodic measure during each refinement and pruning step. State membership remains unique on grid boundaries by the half-open convention.

We can discard components whose current coordinate lies wholly on either one side \(x\le-1/2\) or \(x\ge1/2\). For two bounded full orbits in such a component, the difference \(d_i=x_i-\widetilde x_i\) satisfies
$$d_{i+1}=-\frac75(x_i+\widetilde x_i)d_i+\frac3{10}d_{i-1}.$$
The coefficient's modulus is at least \(7/5\), so \(\sup_i|d_i|\le(13/14)\sup_i|d_i|\) and the two orbits coincide. The same conclusion applies to the orbit and its own shift, so the unique full orbit, if present, is fixed. Such components have zero measure entropy. The checker retains the other components for the derivative estimate.

## Projective tangent certificate

Give a tangent vector \(v\) the norm \( |v_x|+(13/25)|v_y| \). The weight is close to the inverse unstable multiplier of the positive fixed point, which reduces derivative variation with angle in its vicinity. The partition of the projective line uses the rational unit-square boundary charts from [PR #226560](https://github.com/lefttosolve2/open-math-agents/pull/226560), representing a line by an affine vector on each angular sector. The sectors split at every change of coordinate sign, and their images use the upper semicircle lift of \(DH(x,y)v\). In the chart beyond the vertical input ray we negate the representative, keeping its first coordinate nonnegative throughout the sector. The derivative output then has a nonnegative second coordinate. At an endpoint the two horizontal directions denote the same projective point, accounted for by circular indexing.

The upper semicircle output coordinate is nondecreasing in \(x\), since \(DH(x,y)v\times \partial_x(DH(x,y)v)=21v_x^2/25\). It is decreasing in the input angle since \(\det DH=-3/10\). Thus two corners of the source box and angular sector enclose the target sector range. The source norm is positive and affine in the angular parameter on the sector, while the norm of the image is convex in that parameter for fixed \(x\). Their ratio has its maximum at an endpoint. For fixed angular parameter the norm of the image is convex in \(x\), so all four corners bound the expansion ratio. The verifier rounds this maximum upward to a dyadic grid.

Let \(a_s\) denote the grid upper bound for a spatial-sector state \(s\). The program proposes a positive integer weight \(P_s\), then verifies
$$a_s P_t \le (19241/10000)P_s$$
for every allowed transition \(s\to t\). Spatial maxima and circular angular-range maxima give exactly the maximum successor value for each state. Each angular query is covered by its two endpoint subintervals of the largest power-of-two length that fits inside it. Every fixed-width integer multiplication is checked against its exact signed integer limit before verification. Floating-point iteration only proposes the weights.

Telescoping bounds the top Lyapunov exponent on each kept component by \(\log(19241/10000)\). The negative log absolute determinant ensures that only the top exponent can be positive. Ruelle's inequality and the variational principle therefore give the entropy bound on the entire \(K\). A rational series with a geometric remainder verifies \(\log(19241/10000)<1309/2000\).

See [Anikushin and Romanov](https://arxiv.org/abs/2503.11150) for the adapted-metric context and [PR #226560](https://github.com/lefttosolve2/open-math-agents/pull/226560) for the earlier graph and projective certification approach.
