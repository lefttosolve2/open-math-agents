# Certified exclusion of attracting periodic orbits of the classical Hénon map up to period 39

**Result.** For the classical Hénon map $H(x,y) = (1 + y - \tfrac75 x^2,\ \tfrac3{10} x)$ there is no
attracting periodic orbit of period $p \le 39$ in Hénon's trapping quadrilateral $Q$ (vertices
$(-1.33,0.42)$, $(1.32,0.133)$, $(1.245,-0.14)$, $(-1.06,-0.5)$).  Hence the least period $p^\*$ of a sink
in $Q$ satisfies $p^\* \ge 40$ and
$$\theta = 1/p^\* \in \left[0,\ \frac{1}{40}\right],$$
improving the enclosure $[0,1/39]$ of
[PR #220922](https://github.com/lefttosolve2/open-math-agents/pull/220922) (periods $\le 38$) and the
$[0,1/38]$ of [PR #219982](https://github.com/lefttosolve2/open-math-agents/pull/219982) (periods $\le 37$;
$p \le 32$ was [PR #218305](https://github.com/lefttosolve2/open-math-agents/pull/218305)).

## Reduction to one dimension

Every point of $Q$ has $x \in [-1.33, 1.32]$, and every point of the orbit satisfies $y_k = \tfrac3{10} x_{k-1}$.
A periodic orbit of period $p$ in $Q$ is therefore a cyclic sequence $x \in [-1.33,1.32]^p$ with
$$F_k(x) := x_{k+1} + \tfrac75 x_k^2 - \tfrac3{10} x_{k-1} - 1 = 0 \qquad (k \bmod p).$$
Excluding sinks for this system excludes them for $H|_Q$ (the $x$-range and the recurrence are necessary
conditions, so the system is a superset of the orbits in $Q$; the $y$-part of $Q$ is not needed).

## Sign words, SFT and necklaces

$s_k = 0$ for $x_k \le 0$ and $s_k = 1$ for $x_k \ge 0$; the two closed intervals cover $[-1.33,1.32]$
(overlap at $0$, so orbits with $x_k = 0$ are covered).  A length-18 sign window is *admissible* when a
three-way interval contractor (forward $x_{k+1} = 1 + b x_{k-1} - a x_k^2$, backward
$x_{k-1} = (x_{k+1} - 1 + a x_k^2)/b$, middle $a x_k^2 = 1 + b x_{k-1} - x_{k+1}$, Gauss–Seidel over the
window, outward rounded, free ends in $[-1.33,1.32]$) leaves it non-empty; its 25-iteration contraction
also stores an enclosure of the middle coordinate.  Every window of a real orbit is admissible, so
rejecting a window is sound.

The program enumerates the canonical necklaces of each period $p \le 39$ whose cyclic length-18 windows are
admissible (every periodic sign word has a rotation among them).  A necklace's coordinates are initialised
simultaneously from the middle-coordinate enclosures of its windows (vectorised bit-rolling lookup, exact
match with the per-necklace construction), and the resulting boxes are covered by branch and bound.

## Contractor, Krawczyk sweep, trace test

For each box the program runs the cyclic three-way contractor (3 iterations at depth 0, 4 afterwards,
outward rounded), then two sweeps of a centered-quadratic Krawczyk operator with one inverse per chunk:
writing $x = m + d$ and $F(x) = F(m) + J(m)d + a[d_k^2]$,
$$d \in -C F(m) - C\bigl[0,\, a r_k^2\bigr], \qquad C \approx J(m)^{-1},$$
intersected with $[-r,r]$.  All terms are enclosed with outward rounding (`np.nextafter`); the parameter
discrepancy ($\hat a = 1.4$ versus $7/5$, and likewise $b$) is absorbed by the absolute margin
$10^{-9}$, which dominates $|C|\cdot 3\cdot10^{-16}$ for every inverse reached here, and the rounding of
the matrix products by a $2\cdot10^{-15}(p+2)$ relative term.

Finally, $\det DH^p = (-3/10)^p$.  If both eigenvalues of $M = DH^p$ have modulus $<1$ then
$|{\operatorname{tr}} M| \le 1 + (3/10)^p$: for real eigenvalues
$(1-|\lambda_1|)(1-|\lambda_2|) > 0$ gives $|\lambda_1|+|\lambda_2| < 1 + |\lambda_1\lambda_2|$, and for
complex conjugates $|{\operatorname{tr}} M| \le 2(3/10)^{p/2} \le 1 + (3/10)^p$.  A box whose
outward-rounded enclosure of the trace is strictly outside
$[-(1+(3/10)^p),\,1+(3/10)^p]$ therefore contains no sink and is discarded; the remaining boxes are
bisected at the coordinate maximising $\text{width}/(|\text{mid}|+0.05)$, to depth at most 45.

## Coverage and reproduction

Every sink of period $p \le 39$ in $Q$ has a sign word, its necklace is enumerated, its coordinates lie
in the initial box, and the branch-and-bound tree covers that box; each leaf is either empty, excluded by
the trace bound, or shrunk by Krawczyk inside the covering.  So no such sink exists.

`python3 -I run.py` (Python 3.12 + NumPy; no network) prints the interval on its last line and certifies
$p \le 39$ in about 460–500 s on one CPU with under 1 GB of memory; it prints its progress to stderr.
