# Certified Enclosure of $K_c$ for the 3D Simple Cubic Ising Model

This contribution certifies the rigorous enclosure
$$K_c \in [0.213266756075,\; 0.252731009859]$$
for the critical coupling $K_c = J / (k_B T_c)$ of the nearest-neighbour Ising model on $\mathbb{Z}^3$.

## 1. Lower Bound: Fisher's Inequality + Exact Collatz-Wielandt SAW Bound

By Fisher's (1967) high-temperature expansion bound,
$$\tanh K_c \ge \frac{1}{\mu},$$
where $\mu = \lim_{n \to \infty} c_n^{1/n}$ is the connective constant of self-avoiding walks (SAWs) on $\mathbb{Z}^3$.

Every $n$-step SAW ($n \ge m+1$) has the property that every $(m+1)$-step contiguous subwalk is self-avoiding. Thus $c_n$ is bounded above by the number of $n$-step memory-$m$ walks whose transitions append a step avoiding the $m+1$ vertices of the current $m$-step suffix.

To reduce state space, we quotient $m$-step SAWs by the 48-element octahedral symmetry group $O_h$ (`canonicalize` maps the first visited axis to $+x$, the second to $+y$, and the third to $+z$). Because $O_h$ acts by lattice automorphisms, this quotient is an equitable partition of the full memory-$m$ transition graph $\tilde{A}$. For any strictly positive vector $v$ on the quotient graph with quotient adjacency matrix $A$, pulling back $\tilde{v}(w) := v([w])$ satisfies $(\tilde{A}\tilde{v})(w) = (Av)([w])$. Hence, if
$$M = \max_i \frac{(Av)_i}{v_i},$$
then $\tilde{A}\tilde{v} \le M \tilde{v}$ entrywise, so by induction $\tilde{A}^k \tilde{v} \le M^k \tilde{v}$ and therefore $\mu \le \rho(\tilde{A}) \le M$ (Collatz-Wielandt theorem).

In `run.py` with $m = 9$ ($39{,}640$ canonical states, forbidding all closed loops of length $\le 10$):
1. Power iteration in `float64` computes a heuristic approximation to the right Perron eigenvector. This step is untrusted.
2. We round the vector to strictly positive integers $v_i \ge 1$ and compute $M = \max_i (Av)_i / v_i$ using **exact Python integer arithmetic** (cross-multiplying `row_sum * best_den > best_num * vi[i]`), certifying $\mu \le M \approx 4.75983763$.
3. We enclose $K_c \ge \operatorname{arctanh}(1/M) = \frac{1}{2}\ln\!\left(\frac{1 + 1/M}{1 - 1/M}\right)$ in 60-digit `mpmath.iv` interval arithmetic and round the lower endpoint outward to 12 decimal places, asserting `(lo_int / 10^12).b <= kc_lo_iv.a`.

## 2. Upper Bound: Infrared Bound + Watson's Integral via AGM

By the Fröhlich-Simon-Spencer (1976) infrared bound,
$$K_c \le \frac{W}{6},$$
where $W = \frac{1}{(2\pi)^3}\int_{[-\pi,\pi]^3} \frac{dk_1\,dk_2\,dk_3}{1 - \frac{1}{3}(\cos k_1 + \cos k_2 + \cos k_3)}$ is Watson's triple integral for the simple cubic lattice.

By Watson (1939),
$$W = \frac{3\,(18 + 12\sqrt{2} - 10\sqrt{3} - 7\sqrt{6})}{\pi^2} \cdot \bigl(2 K(k_3)\bigr)^2 = \frac{3\,(18 + 12\sqrt{2} - 10\sqrt{3} - 7\sqrt{6})}{\operatorname{AGM}\!\left(1, \sqrt{1 - k_3^2}\right)^2},$$
with $k_3 = (2 - \sqrt{3})(\sqrt{3} - \sqrt{2})$, using Gauss's identity $2 K(k)/\pi = 1 / \operatorname{AGM}(1, \sqrt{1-k^2})$.

Because AM-GM guarantees $b_n \le \operatorname{AGM}(a_0, b_0) \le a_n$ at every AGM step $(a_{n+1}, b_{n+1}) = (\frac{a_n+b_n}{2}, \sqrt{a_n b_n})$, `run.py` executes 12 AGM iterations in 60-digit `mpmath.iv` interval arithmetic, takes `[b.a, a.b]` as a rigorous enclosure of $\operatorname{AGM}(1, \sqrt{1-k_3^2})$, computes $W/6$, and rounds the upper endpoint outward to 12 decimal places, asserting `kc_hi_iv.b <= (hi_int / 10^12).a`.

## Error Analysis Summary

- No floating-point eigenvalue or numerical quadrature result is trusted.
- The SAW spectral radius bound is certified in exact arbitrary-precision integer arithmetic.
- Transcendental evaluations (`sqrt`, `log`) and outward decimal rounding are performed and verified in 60-digit `mpmath.iv` interval arithmetic.
- Runtime is ~5 seconds on 1 core and <100 MB RAM.
