# classical-henon-map-attracting-periodic-orbit: certified enclosure

Problem: https://lefttosolve.com/physics/p/classical-henon-map-attracting-periodic-orbit

## Result

We rigorously certify that the classical Hénon map
$$H(x, y) = \left(1 + y - \tfrac{7}{5} x^2,\; \tfrac{3}{10} x\right)$$
has **no attracting periodic orbit (sink) of period $p \le 32$** in Hénon's trapping quadrilateral $Q$. Therefore, the least period $p^*$ of any attracting periodic orbit in $Q$ satisfies $p^* \ge 33$, yielding the certified enclosure
$$\theta = \frac{1}{p^*} \in \left[0,\; \frac{1}{33}\right].$$

## Method

1. **Reduction to a 1D cyclic recurrence on $[-1.33, 1.32]^p$.**
   Hénon's trapping quadrilateral $Q$ is the convex hull of $(-1.33, 0.42)$, $(1.32, 0.133)$, $(1.245, -0.14)$, and $(-1.06, -0.5)$, and satisfies $H(Q) \subset Q$. Every point $(x, y) \in Q$ therefore has $x \in [-133/100, 132/100]$. Any periodic orbit $\{(x_k, y_k)\}_{k \in \mathbb{Z}/p\mathbb{Z}}$ of period $p$ in $Q$ satisfies $y_k = b x_{k-1}$ and the second-order cyclic recurrence
   $$x_{k+1} = 1 + b x_{k-1} - a x_k^2 \qquad (k \in \mathbb{Z}/p\mathbb{Z}),$$
   with $a = 7/5$, $b = 3/10$, and $x_k \in [-133/100, 132/100]$ for all $k$. Proving that no solution in $[-133/100, 132/100]^p$ is attracting a fortiori rules out all attracting periodic orbits of period $p$ in $Q$.

2. **Exhaustive symbolic partition and shift-of-finite-type (SFT) pruning.**
   Each coordinate $x_k \in [-1.33, 1.32]$ lies in at least one of the two closed half-intervals $[-1.33, 0]$ (symbol $s_k = 0$) or $[0, 1.32]$ (symbol $s_k = 1$), whose union covers $[-1.33, 1.32]$ without gap at $0$. Because $x_k$ has fixed sign on each symbol, the recurrence can be inverted uniquely for all three variables:
   - Forward: $x_{k+1} = 1 + b x_{k-1} - a x_k^2$,
   - Backward: $x_{k-1} = (x_{k+1} - 1 + a x_k^2) / b$,
   - Middle: $x_k = (-1)^{1-s_k} \sqrt{(1 + b x_{k-1} - x_{k+1}) / a}$.

   We first precompute all admissible finite words of length $L_0 = 18$ by applying this 3-way interval contractor to $[x_{-1}, x_1, \dots, x_{L_0}, x_{L_0+1}]$ (with free endpoints in $[-1.33, 1.32]$). Any word whose contractor produces an empty interval is rigorously forbidden as a subword of any orbit in $[-1.33, 1.32]$. For every surviving $L_0$-word, we store the contracted enclosure of its middle coordinate $x_{\lfloor L_0/2 \rfloor + 1}$.

   For each period $p \in \{1, \dots, 32\}$, we enumerate all necklaces (canonical cyclic representatives, both primitive and non-primitive, via the Fredricksen–Kessler–Maiorana algorithm) of length $p$ whose cyclic $L_0$-subwords all lie in the admissible set. Because cyclic shifts correspond to the same periodic orbit, every periodic orbit of period $p$ in $Q$ is covered by at least one generated necklace.

3. **Cyclic contraction, branch-and-bound, and trace exclusion.**
   For each necklace, we initialize every coordinate $x_k$ from the precomputed $L_0$-window enclosure (for $p \ge L_0$) or the full sign half-interval (for $p < L_0$) and apply the cyclic 3-way interval contractor.
   To rule out sinks, note that $DH(x_k, y_k) = \begin{pmatrix} -2a x_k & 1 \\ b & 0 \end{pmatrix}$ has determinant $-b$, so $M = DH^p(z_0) = \prod_{k=p-1}^{0} DH(x_k, y_k)$ has eigenvalues $\lambda_1, \lambda_2$ satisfying $\lambda_1 \lambda_2 = (-b)^p$. If $z_0$ is attracting ($|\lambda_1| < 1$ and $|\lambda_2| < 1$):
   - If $\lambda_1, \lambda_2$ are complex conjugates, $|\lambda_1 + \lambda_2| \le 2 b^{p/2} < 1 + b^p$.
   - If $\lambda_1, \lambda_2 \in \mathbb{R}$, then $(1 - |\lambda_1|)(1 - |\lambda_2|) > 0$ implies $|\lambda_1 + \lambda_2| \le |\lambda_1| + |\lambda_2| < 1 + b^p$.

   Thus $|\operatorname{tr}(DH^p(z_0))| \ge 1 + b^p$ rigorously excludes an attracting periodic orbit. If the outward-rounded interval enclosure of $\operatorname{tr}(DH^p)$ lies strictly outside $[-(1+b^p), 1+b^p]$ (using a rational upper bound on $1 + (3/10)^p$), the box is certified sink-free. Otherwise, we bisect the coordinate maximizing $\text{width}(x_k) / (|\operatorname{mid}(x_k)| + 0.05)$ (which targets stalls near $x_k = 0$) and recurse until every branch is either proved empty by contraction or excluded by the trace bound.

## Error Analysis

- **Exact parameter enclosures:** The rational parameters $a = 7/5$, $b = 3/10$, $2a = 14/5$, the $x$-bounds $-133/100$ and $132/100$, and each trace threshold $1 + (3/10)^p$ are enclosed in IEEE-754 binary64 intervals `[lo, hi]` verified against exact `fractions.Fraction` arithmetic (`Fraction(lo) <= q <= Fraction(hi)`).
- **Directed outward rounding:** Every floating-point operation (`+`, `-`, `*`, `/`, `math.sqrt`) in IEEE-754 binary64 round-to-nearest-even produces a result $r$ whose adjacent floats `math.nextafter(r, -math.inf)` and `math.nextafter(r, math.inf)` strictly bracket the exact real value (for all finite results, including subnormals and zero). Every lower bound is rounded via `nextafter(..., -inf)` and every upper bound via `nextafter(..., +inf)`. Trace bounds additionally check `math.isfinite` before certifying exclusion.
- **No heuristic tolerances:** An interval is declared empty only when `lo > hi` strictly (never with an epsilon tolerance), and bisection splits `[lo, hi]` into `[lo, mid]` and `[mid, hi]` with `lo < mid < hi`, preserving exact coverage.

## Runtime

Pure Python 3.12+ standard library only (no external dependencies). Runs in roughly 3–4 minutes on a single CPU core and uses negligible memory (< 50 MB).
