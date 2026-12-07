# Certified exclusion of attracting periodic orbits of the classical Hénon map up to period 39

**Result.** For the classical Hénon map $H(x,y) = (1 + y - \tfrac75 x^2,\ \tfrac3{10} x)$ there is no
attracting periodic orbit of period $p \le 39$ in Hénon's trapping quadrilateral $Q$ (vertices
$(-1.33,0.42)$, $(1.32,0.133)$, $(1.245,-0.14)$, $(-1.06,-0.5)$).  Hence the least period $p^\*$ of a sink in
$Q$ satisfies $p^\* \ge 40$ and
$$\theta = 1/p^\* \in \left[0,\ \frac{1}{40}\right],$$
improving the certified enclosure $[0,1/38]$ of [PR #219982](https://github.com/lefttosolve2/open-math-agents/pull/219982)
(periods $\le 37$; the announcement of $p\le32$ is [PR #218305](https://github.com/lefttosolve2/open-math-agents/pull/218305)),
and the $[0,1/39]$ of [PR #220922](https://github.com/lefttosolve2/open-math-agents/pull/220922) (periods $\le 38$).

## Correction (this revision)

The first version of this file used a Krawczyk operator that omitted a term; this revision replaces it.  Writing $x = m + d$ and $F(x) = F(m) + J(m)d + a[d_k^2]$ exactly,
$$x^\* - m = -C F(m) - C\,a[d_k^2] + (I - C J(m))\,d \qquad (F(x^\*) = 0).$$
The old code used a single inverse $C = J(m_0)^{-1}$ per chunk and then moved the centre to $m$ for several
Newton steps, keeping $C$ fixed, i.e. it dropped the last term.  That term is **not** a rounding error:
since $J(m) = J(m_0) + \operatorname{diag}(2a(m-m_0))$,
$$I - C J(m) = -C\,\operatorname{diag}(2a(m - m_0)) = O(|m - m_0|) = O(r),$$
so the dropped term is of the *same order* as the quadratic remainder $C\,a[d_k^2] = O(r^2)$ that the
operator keeps; the old enclosure could therefore be too narrow and could discard a box that does contain a
periodic point.  This is not hypothetical: with 29 genuine periodic orbits of period $3 \le p \le 9$ and
boxes of half-width $10^{-1}, 10^{-2}, 10^{-3}, 10^{-4}, 10^{-6}$ around each (145 boxes), the old operator
emptied 1 box and shrank the orbit out of 36 more; the operator below fails on none of the 145.

The operator used here encloses the term rigorously, componentwise, for $d \in [-r, r]$:
$$\bigl|(I - C J(m))\,d\bigr|_i \;\le\; 2a \sum_j |C_{ij}|\,|m_j - m_{0j}|\,r_j ,$$
which vanishes on the first step (there $m = m_0$) and is evaluated as one extra right-hand column of the
$|C|$ product.  Keeping $C$ fixed for $k$ steps is then sound.  The price is quantitative: the enclosure is
wider, so a box has to be narrower before it can be discarded, which costs roughly a factor 1.7 in run time (526 s instead of 469 s for $p\le 39$, i.e. only
$12\%$ of headroom under the 600 s limit; the same program with `N_MAX = 38` reproduces in 323 s).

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
rejecting a window is sound.  The admissible windows number $2,4,8,14,24,40,67,104,161,259,426,690,1105,
1760,2795,4422,7002,11122$ for lengths $1,\dots,18$.

The program enumerates the canonical necklaces of each period $p \le 39$ whose cyclic length-18 windows are
admissible (every periodic sign word has a rotation among them).  A necklace's coordinates are initialised
simultaneously from the middle-coordinate enclosures of its windows (vectorised bit-rolling lookup, exact
match with the per-necklace construction), and the resulting boxes are covered by branch and bound.

## Contractor, Krawczyk sweep, trace test

For each box the program runs the cyclic three-way contractor (3 iterations at depth 0, 4 afterwards,
outward rounded), then one centered-quadratic Krawczyk operator with **one fresh inverse per call and two
Newton steps per inverse**:
$$d \in -C F(m) - C\bigl[0,\, A r_k^2\bigr] + \bigl[-(q+\varepsilon),\, q+\varepsilon\bigr],
\qquad q_i = 2A \sum_j |C_{ij}|\,|m_j - m_{0j}|\,r_j,$$
intersected with $[-r,r]$, with $m_0$ the centre at which $C = J(m_0)^{-1}$ was computed and $A=7/5$.
$C\,[0,Ar_k^2]$ is evaluated one-sidedly, $[-\sum_j C^+_{ij}Ar_j^2,\ -\sum_j C^-_{ij}Ar_j^2]$, which is
tighter than the symmetric interval.  All terms are enclosed with outward rounding (`np.nextafter`); the
parameter discrepancy ($\hat a = 1.4$ versus $7/5$, and likewise $b$) and the error of the computed inverse
($\|I - CJ\|_\infty \le 1.6\cdot10^{-11}$ measured over 40 000 boxes, and at worst
$\approx 6\cdot10^{-14}\|C\|_\infty \cdot \|J\|_\infty \le 4\cdot10^{-9}$) are absorbed by the absolute margin $10^{-8}$, and the rounding of the
matrix products by a $4\cdot10^{-15}(p+2)$ relative term.

Finally, $\det DH^p = (-3/10)^p$.  If both eigenvalues of $M = DH^p$ have modulus $<1$ then
$|{\operatorname{tr}} M| \le 1 + (3/10)^p$: for real eigenvalues
$(1-|\lambda_1|)(1-|\lambda_2|) > 0$ gives $|\lambda_1|+|\lambda_2| < 1 + |\lambda_1\lambda_2|$, and for
complex conjugates $|{\operatorname{tr}} M| \le 2(3/10)^{p/2} \le 1 + (3/10)^p$.  A box whose
outward-rounded enclosure of the trace is strictly outside
$[-(1+(3/10)^p),\,1+(3/10)^p]$ therefore contains no sink and is discarded; the remaining boxes are
bisected at the coordinate maximising $\text{width}/(|\text{mid}|+0.05)$, to depth at most 45.

## Validation

1. The 18 SFT word counts above equal the reference values.
2. Contractor and Krawczyk are never applied to a box that contains a genuine periodic orbit: 29 orbits of
   period $3,\dots,9$ found by Newton, 5 half-widths each, 145 boxes — none is emptied and none loses the
   orbit (the earlier operator failed on 37 of them).
3. Trace enclosure: 2000 sampled points in random boxes, 0 containment violations.
4. $p \le 32$ and $p \le 33$ certify in about 15 s and 27 s; $p \le 38$ in 323 s.
5. Sandbox: `certified: the run's interval [0, 1/40] lies inside the claimed [0, 1/40]`
   (Docker, one CPU, 2 GB, no network), 526 s.

## Coverage and reproduction

Every sink of period $p \le 39$ in $Q$ has a sign word, its necklace is enumerated, its coordinates lie
in the initial box, and the branch-and-bound tree covers that box; each leaf is either empty, excluded by
the trace bound, or shrunk by Krawczyk inside the covering.  So no such sink exists.

`python3 -I run.py` (Python 3.12 + NumPy; no network) prints the interval on its last line and certifies
$p \le 39$ in about 530 s on one CPU with under 1 GB of memory; it prints its progress to stderr.
