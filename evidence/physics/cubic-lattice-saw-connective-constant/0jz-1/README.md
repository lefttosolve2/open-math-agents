# Certified Enclosure of the 3D Simple Cubic SAW Connective Constant $\mu_3$

This contribution certifies the rigorous enclosure
$$\mu_3 \in [4.299903,\; 4.759838]$$
for the connective constant $\mu_3 = \lim_{n \to \infty} c_n^{1/n}$ of self-avoiding walks (SAWs) on $\mathbb{Z}^3$, using **exact arbitrary-precision integer arithmetic** on both endpoints (no floating-point trust).

## 1. Lower Bound ($\mu_3 \ge 4.299903$): Irreducible Bridges Renewal Inequality

A *bridge* of length $n \ge 1$ on $\mathbb{Z}^3$ is an $n$-step SAW $\omega_0 = (0,0,0), \omega_1, \dots, \omega_n$ whose $x$-coordinates satisfy $0 = x_0 < x_i \le x_n$ for all $1 \le i \le n$ (and $b_0 = 1$). Every bridge is a SAW, so $b_n \le c_n$.

Every nonempty bridge $\omega$ of length $n$ has a unique smallest index $k \in \{1, \dots, n\}$ such that $\max_{0 \le j \le k} x_j = x_k$ and $x_j > x_k$ for all $k < j \le n$. Splitting at $k$ decomposes $\omega$ uniquely into an *irreducible* bridge of length $k$ (counted by $a_k \ge 0$) followed by a bridge of length $n - k$ (counted by $b_{n-k}$), giving the exact renewal identity
$$b_n = \sum_{k=1}^n a_k b_{n-k} \qquad (n \ge 1).$$
In particular, for any cutoff $N \ge 1$, $b_n \ge \sum_{k=1}^N a_k b_{n-k}$ for all $n \ge N$. If a rational $r > 0$ satisfies $\sum_{k=1}^N a_k r^{-k} \ge 1$, then setting $\alpha = \min_{0 \le j < N} b_j r^{-j} > 0$, strong induction gives $b_n \ge \alpha r^n$ for all $n \ge 0$, hence $\mu_3 = \lim_{n \to \infty} c_n^{1/n} \ge \lim_{n \to \infty} (\alpha r^n)^{1/n} = r$.

In `run.py` with $N = 13$, we enumerate all bridges up to length $13$ using the 8-element $D_4$ symmetry of the $yz$-plane (multiplying counts by $4$ on the first off-axis step and $2$ on the first third-axis step), compute exact $a_1, \dots, a_{13}$, and verify $\sum_{k=1}^{13} a_k r^{-k} \ge 1$ in **exact integer arithmetic** (`sum a_k * den^k * num^(N-k) >= num^N`).

## 2. Upper Bound ($\mu_3 \le 4.759838$): Exact Collatz-Wielandt on Memory-9 SAWs

Every $(m+1)$-step subwalk of a SAW is self-avoiding. Thus $c_n$ is bounded above by the number of $n$-step memory-$m$ walks whose transitions avoid the $m+1$ vertices of the current $m$-step suffix. Quotienting $m$-step SAWs by the 48-element octahedral symmetry group $O_h$ gives an equitable partition of the full memory-$m$ transition graph $\tilde{A}$. For any strictly positive vector $v$ on the quotient graph with adjacency matrix $A$, pulling back $\tilde{v}(w) := v([w])$ satisfies $\tilde{A}\tilde{v} \le M \tilde{v}$ where $M = \max_i (Av)_i / v_i$, certifying $\mu_3 \le \rho(\tilde{A}) \le M$ by the Collatz-Wielandt theorem.

In `run.py` with $m = 9$ ($39{,}640$ canonical states, forbidding all closed loops of length $\le 10$), we compute an untrusted `float64` Perron eigenvector approximation, round it to strictly positive integers $v_i \ge 1$, and certify $M = \max_i (Av)_i / v_i \le 4.759838$ in **exact integer arithmetic**.

## Runtime and Resources

Total runtime is ~10 seconds on 1 core using <100 MB RAM.
