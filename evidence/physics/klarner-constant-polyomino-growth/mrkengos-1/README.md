# Certified Enclosure for Klarner's Constant

This submission certifies the rational enclosure
$$\lambda \in \left[\frac{3342591}{1000000},\; \frac{27}{4}\right] = [3.342591,\; 6.75]$$
for Klarner's constant $\lambda = \lim_{n\to\infty} A(n)^{1/n}$, where $A(n)$ is the number of fixed polyominoes (edge-connected sets of $n$ cells of $\mathbb{Z}^2$ up to translation).

## Method and Proof

All certification steps in `run.py` use exact rational arithmetic (`fractions.Fraction`) with no external dependencies.

### 1. Lower Bound: $\lambda \ge 3342591 / 1000000 = 3.342591$
Every fixed polyomino contained in the horizontal strip $\mathbb{Z} \times \{0, 1, \dots, W-1\}$ (with $W = 7$) is a fixed polyomino of $\mathbb{Z}^2$, so $A(n) \ge A_W(n)$ and $\lambda \ge \lambda_W = \lim_{n\to\infty} A_W(n)^{1/n}$.

We construct the exact column-to-column transfer matrix $T_W(z)$ over all reachable non-empty column-connectivity states (canonicalized non-crossing partitions of occupied cells in a column of height $W = 7$), where transitioning to a column with $k$ occupied cells carries weight $z^k$ and transitions are allowed precisely when every connected component of the previous column connects to at least one cell of the new column. Every state can terminate to a single connected component (e.g., via an all-ones column).

Using floating-point power iteration solely to generate a candidate strictly positive rational vector $v > 0$, we verify **in exact `Fraction` arithmetic** that
$$(T_7(z_{\mathrm{cert}})\, v)_i \ge v_i \quad \text{for every state } i,$$
at $z_{\mathrm{cert}} = 1000000 / 3342591$. By the Collatz–Wielandt lower bound for nonnegative matrices, $\rho(T_7(z_{\mathrm{cert}})) \ge 1$, so the strip generating function $\sum_n A_7(n) z^n$ diverges at $z_{\mathrm{cert}}$, proving $\lambda \ge \lambda_7 \ge 3342591 / 1000000$.

### 2. Upper Bound: $\lambda \le 27 / 4 = 6.75$
Rooting any $n$-cell fixed polyomino at its lexicographically smallest cell $r$ and taking a canonical spanning tree (e.g., BFS) yields a rooted tree embedded in $\mathbb{Z}^2$ in which $r$ has at most $2$ children (east and north) and every other cell has at most $3$ children (the three grid directions other than its parent). Hence $A(n)$ is bounded above by the number of rooted ternary trees on $n$ nodes, the Fuss–Catalan number
$$C_3(n) = \frac{1}{2n+1}\binom{3n}{n} \le \binom{3n}{n}.$$
By the binomial theorem, $\binom{3n}{n} (1/3)^n (2/3)^{2n} \le (1/3 + 2/3)^{3n} = 1$, so $A(n) \le (27/4)^n$ for all $n \ge 1$, proving $\lambda \le 27/4$.
