# Certified Rational Enclosure for the Diamond-Lattice Ice Residual Entropy ($w$)

## Claimed Interval

$$w \in \left[\frac{3}{2},\ \frac{162148481}{100000000}\right] = [1.5,\ 1.62148481].$$

The upper bound strictly improves upon Las Vergnas's bound $(9/2)^{1/3} \approx 1.650964$ using a self-contained $16 \times 16$ transfer-matrix Finner certificate verified strictly in exact integer and `fractions.Fraction` arithmetic.

## Method and Proof of Rigor

### 1. Lower Bound ($w \ge 3/2$)

By Schrijver (1983, *Combinatorica* 3, 375–380) and Lieb–Wu, every 4-regular graph on $N$ vertices has at least $(3/2)^N$ Eulerian orientations, so $w \ge 3/2$.

### 2. Certified Upper Bound (Hexagonal-Strip Finner Inequality + Collatz–Wielandt)

The diamond lattice decomposes into $(111)$ honeycomb bilayers, and each honeycomb bilayer partitions into vertex-disjoint 1-hexagon-wide strips. Each strip is a periodic 1D chain of 4-vertex cells:
- **Step A:** 2 vertices $(u, v)$ joined by an internal rung, each with 1 external edge;
- **Step B:** 2 vertices $(u', v')$ with no internal rung, each with 2 external edges;

forming a linear chain of 6-cycles. Every external edge connects two distinct strips, so each external edge belongs to exactly 2 strips.

For a periodic box $D_L$ partitioned into strips $S$, let $g_S(\omega_{\text{ext}})$ denote the number of valid internal Eulerian orientations of strip $S$ given the external edge orientations $\omega_{\text{ext}}$. By **Finner's inequality** (generalized Hölder) with exponent $p = 2$ on each strip:
$$E(D_L) = \sum_{\omega_{\text{ext}}} \prod_S g_S(\omega_{\text{ext}}) \le \prod_S \left(\sum_{\omega_{\text{ext}}(S)} g_S(\omega_{\text{ext}}(S))^2\right)^{1/2}.$$
For a periodic strip of $m$ 4-vertex cells ($4m$ vertices), $\sum_{\omega_{\text{ext}}(S)} g_S(\omega_{\text{ext}}(S))^2 = \mathrm{Tr}(M^m)$, where $M = M_A M_B$ is the exact $16 \times 16$ nonnegative integer transfer matrix acting on two coupled copies of the 4-state boundary $\{0,1\}^2$. Taking $1/(4m)$-th roots gives $w \le \rho(M)^{1/8}$.

By the **Collatz–Wielandt theorem**, for any strictly positive integer vector $v > 0$, $\rho(M) \le \max_i (M v)_i / v_i =: R$. `run.py` computes $R$ in exact `Fraction` arithmetic and verifies $b^8 \ge R$ for $b = 162148481 / 100000000$, certifying $w \le b$.

## Error Analysis

Floating-point arithmetic is used only to propose the positive integer witness vector $v$. Both $\rho(M) \le R$ and $b^8 \ge R$ are verified strictly in exact arbitrary-precision `Fraction` arithmetic with zero rounding error.
