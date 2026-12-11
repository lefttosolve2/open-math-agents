# Certified Rational Enclosure for the Square-Lattice SAW Connective Constant ($\mu_2$)

## Claimed Interval

$$\mu_2 \in \left[\frac{15625000}{6169773},\ \frac{44146127}{16282559}\right] \approx [2.53250808,\ 2.71125233].$$

## Method and Proof of Rigor

`run.py` computes both endpoints from scratch using pure exact integer and rational (`fractions.Fraction`) arithmetic; floating-point arithmetic is used only to propose candidate witnesses (a root approximation and a Perron–Frobenius eigenvector), and both bounds are certified strictly in exact rational arithmetic.

### 1. Certified Lower Bound (Irreducible Bridges)

A **bridge** of length $n \ge 1$ on $\mathbb{Z}^2$ is an $n$-step self-avoiding walk $(w_0, w_1, \dots, w_n)$ starting at $w_0 = (0, 0)$ such that $0 < x(w_j) \le x(w_n)$ for all $1 \le j \le n$. Every bridge decomposes uniquely into a concatenation of **irreducible bridges** (bridges that have no intermediate index $1 \le m < n$ with $\max_{1 \le j \le m} x(w_j) = x(w_m) < \min_{m < j \le n} x(w_j)$).

Let $b_n$ be the number of $n$-step bridges and $i_k$ the number of $k$-step irreducible bridges. The generating functions $B(z) = \sum_{n \ge 1} b_n z^n$ and $I(z) = \sum_{k \ge 1} i_k z^k$ satisfy
$$1 + B(z) = \frac{1}{1 - I(z)}.$$
Because every bridge is a self-avoiding walk ($b_n \le c_n$), the radius of convergence of $B(z)$ is at least $z_c = 1/\mu_2$, so $I(z_c) \le 1$. Since $i_k \ge 0$ for all $k$, the truncated polynomial $P_K(z) = \sum_{k=1}^{K} i_k z^k$ satisfies $P_K(z) \le I(z)$ for $z > 0$. Therefore, if $P_K(z_0) \ge 1$ for a positive rational $z_0$, then $z_c \le z_0$ and hence
$$\mu_2 \ge \frac{1}{z_0}.$$
`run.py` enumerates all irreducible bridges up to length $K = 14$ exactly by depth-first search and verifies $P_{14}(z_0) \ge 1$ in exact `Fraction` arithmetic for $z_0 = 6169773 / 15625000$, certifying $\mu_2 \ge 15625000 / 6169773$.

### 2. Certified Upper Bound (Loop-Avoiding Automaton + Collatz–Wielandt)

Every $n$-step self-avoiding walk on $\mathbb{Z}^2$ avoids all self-intersections of length $\le L$. For $L = 12$, `run.py` constructs the $D_4$-symmetry-reduced transfer matrix $M_{12}$ whose states are canonical $(L-1)$-step self-avoiding walks and whose directed edges append a step that creates no loop of length $\le 12$. Because every $n$-step SAW is a valid walk in this automaton, $c_n \le \mathbf{1}^T M_{12}^{n-11} \mathbf{1}$ for $n \ge 12$, and hence $\mu_2 \le \rho(M_{12})$.

By the **Collatz–Wielandt theorem** for nonnegative matrices, for any strictly positive rational (here positive integer) vector $v > 0$,
$$\rho(M_{12}) \le \max_i \frac{(M_{12} v)_i}{v_i}.$$
`run.py` approximates the Perron–Frobenius right eigenvector via floating-point power iteration, rounds it to a strictly positive integer vector $v$, and evaluates $\max_i (M_{12} v)_i / v_i$ in exact `Fraction` arithmetic, certifying $\mu_2 \le 44146127 / 16282559$.

## Error Analysis

There is zero floating-point rounding error in the certified bounds: both $P_{14}(z_0) \ge 1$ and $\max_i (M_{12} v)_i / v_i$ are verified exclusively with arbitrary-precision exact `Fraction` arithmetic.
