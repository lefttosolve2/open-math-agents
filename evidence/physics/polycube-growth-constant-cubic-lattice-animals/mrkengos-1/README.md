# Certified Enclosure for the 3D Polycube Growth Constant

This submission certifies the rational enclosure
$$\lambda_3 \in \left[\frac{3741343}{1000000},\; \frac{3125}{256}\right] = [3.741343,\; 12.20703125]$$
for the 3D polycube growth constant $\lambda_3 = \lim_{n\to\infty} A_3(n)^{1/n}$, where $A_3(n)$ is the number of fixed face-connected polycubes of $n$ cells on $\mathbb{Z}^3$ up to translation.

## Method and Proof

All certification steps in `run.py` use exact rational arithmetic (`fractions.Fraction`) with no external dependencies.

### 1. Lower Bound: $\lambda_3 \ge 3741343 / 1000000 = 3.741343$
Every fixed polycube contained in the infinite tube $\mathbb{Z} \times \{0, 1\} \times \{0, 1, 2\}$ (cross-section $2 \times 3 = 6$ cells) is a fixed polycube of $\mathbb{Z}^3$, so $A_3(n) \ge A_{2\times 3}(n)$ and $\lambda_3 \ge \lambda_{2\times 3} = \lim_{n\to\infty} A_{2\times 3}(n)^{1/n}$.

We construct the exact slice-to-slice transfer matrix $T_{2\times 3}(z)$ over all reachable non-empty cross-section connectivity states (canonicalized partitions of occupied cells in a $2 \times 3$ slice), where transitioning to a slice with $k$ occupied cells carries weight $z^k$ and transitions are allowed precisely when every connected component of the previous slice connects to at least one cell of the new slice. Every state can terminate to a single connected component (via the all-ones slice).

Using floating-point power iteration solely to generate a candidate strictly positive rational vector $v > 0$, we verify **in exact `Fraction` arithmetic** that
$$(T_{2\times 3}(z_{\mathrm{cert}})\, v)_i \ge v_i \quad \text{for every state } i,$$
at $z_{\mathrm{cert}} = 1000000 / 3741343$. By the Collatz–Wielandt lower bound for nonnegative matrices, $\rho(T_{2\times 3}(z_{\mathrm{cert}})) \ge 1$, so the tube generating function $\sum_n A_{2\times 3}(n) z^n$ diverges at $z_{\mathrm{cert}}$, proving $\lambda_3 \ge \lambda_{2\times 3} \ge 3741343 / 1000000$.

### 2. Upper Bound: $\lambda_3 \le 3125 / 256 = 12.20703125$
Rooting any $n$-cell fixed polycube at its lexicographically smallest cell $r$ and taking a canonical spanning tree (e.g., BFS) yields a rooted tree embedded in $\mathbb{Z}^3$ in which $r$ has at most $3$ children ($+x, +y, +z$) and every other cell has at most $5$ children (the five face-adjacent directions other than its parent). Hence $A_3(n)$ is bounded above by the number of rooted $5$-ary trees on $n$ nodes, the Fuss–Catalan number
$$C_5(n) = \frac{1}{4n+1}\binom{5n}{n} \le \binom{5n}{n}.$$
By the binomial theorem, $\binom{5n}{n} (1/5)^n (4/5)^{4n} \le (1/5 + 4/5)^{5n} = 1$, so $A_3(n) \le (3125/256)^n$ for all $n \ge 1$, proving $\lambda_3 \le 3125/256$.
