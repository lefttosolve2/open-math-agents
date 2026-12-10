# Certified Rational Enclosure for the Simple Cubic Lattice SAW Connective Constant ($\mu_3$)

## Claimed Interval

$$\mu_3 \in \left[\frac{1000000000}{242333889},\ \frac{1709876842}{357866809}\right] \approx [4.12653782,\ 4.77796998].$$

## Method and Proof of Rigor

`run.py` computes both endpoints from scratch using pure exact integer and rational (`fractions.Fraction`) arithmetic; floating-point arithmetic is used only to propose candidate witnesses, and both bounds are certified strictly in exact rational arithmetic.

### 1. Certified Lower Bound (Irreducible Bridges on $\mathbb{Z}^3$)

A **bridge** of length $n \ge 1$ on $\mathbb{Z}^3$ is an $n$-step self-avoiding walk $(w_0, \dots, w_n)$ starting at $w_0 = (0, 0, 0)$ such that $0 < x(w_j) \le x(w_n)$ for all $1 \le j \le n$. Every bridge decomposes uniquely into a concatenation of **irreducible bridges** (bridges with no intermediate $1 \le m < n$ satisfying $\max_{1 \le j \le m} x(w_j) = x(w_m) < \min_{m < j \le n} x(w_j)$).

Let $b_n$ be the number of $n$-step bridges and $i_k$ the number of $k$-step irreducible bridges. The generating functions $B(z) = \sum_{n \ge 1} b_n z^n$ and $I(z) = \sum_{k \ge 1} i_k z^k$ satisfy
$$1 + B(z) = \frac{1}{1 - I(z)}.$$
Because every bridge is a SAW ($b_n \le c_n$), the radius of convergence of $B(z)$ is at least $z_c = 1/\mu_3$, so $I(z_c) \le 1$. Since $i_k \ge 0$, the truncated polynomial $P_K(z) = \sum_{k=1}^K i_k z^k$ satisfies $P_K(z) \le I(z)$ for $z > 0$. Therefore any positive rational $z_0$ with $P_K(z_0) \ge 1$ certifies $z_c \le z_0$ and $\mu_3 \ge 1/z_0$. `run.py` enumerates all irreducible bridges up to length $K = 8$ exactly by DFS and verifies $P_8(z_0) \ge 1$ in exact `Fraction` arithmetic for $z_0 = 242333889 / 1000000000$.

### 2. Certified Upper Bound ($O_h$-Reduced Loop-Avoiding Automaton + Collatz–Wielandt)

Every $n$-step SAW on $\mathbb{Z}^3$ avoids all self-intersections of length $\le L$. For $L = 8$, `run.py` constructs the 48-fold $O_h$-symmetry-reduced transfer matrix $M_8$ whose states are canonical 7-step SAWs (mapping the first encountered axis to $+x$, the second to $+y$, and the third to $+z$) and whose directed edges append a step creating no loop of length $\le 8$. Since every $n$-step SAW is a valid walk in this automaton, $\mu_3 \le \rho(M_8)$.

By the **Collatz–Wielandt theorem** for nonnegative matrices, for any strictly positive integer vector $v > 0$,
$$\rho(M_8) \le \max_i \frac{(M_8 v)_i}{v_i}.$$
`run.py` approximates the Perron–Frobenius right eigenvector via power iteration, rounds it to a strictly positive integer vector $v$, and evaluates $\max_i (M_8 v)_i / v_i$ in exact `Fraction` arithmetic, certifying $\mu_3 \le 1709876842 / 357866809$.

## Error Analysis

There is zero floating-point rounding error in the certified bounds: both $P_8(z_0) \ge 1$ and $\max_i (M_8 v)_i / v_i$ are verified strictly in arbitrary-precision exact `Fraction` arithmetic.
