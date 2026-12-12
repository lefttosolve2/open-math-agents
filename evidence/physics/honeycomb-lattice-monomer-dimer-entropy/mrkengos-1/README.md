# Certified Rational Enclosure for the Honeycomb-Lattice Monomer-Dimer Entropy ($h_{\text{hc}}$)

## Claimed Interval

$$h_{\text{hc}} \in \left[\frac{69158387}{125000000},\ \frac{116342729}{200000000}\right] = [0.553267096,\ 0.581713645].$$

The upper bound is within $1.4 \times 10^{-5}$ of the numerical value $h_{\text{hc}} \approx 0.581700366$, and both endpoints are certified strictly in pure exact `fractions.Fraction` arithmetic with zero external dependencies.

## Method and Proof of Rigor

### 1. Certified Lower Bound (Supermultiplicativity of $M(m, n)$)

For any $m, n \ge 1$, partitioning $H(k m, \ell n)$ into $k \ell$ vertex-disjoint copies of $H(m, n)$ by deleting inter-block edges shows $M(k m, \ell n) \ge M(m, n)^{k \ell}$, so
$$h_{\text{hc}} \ge \frac{\ln M(m, n)}{m n}.$$
`run.py` computes $M(8, 16)$ exactly in arbitrary-precision integer arithmetic via column-by-column dynamic programming (after asserting the exact problem-statement values $M(1,2)=2$, $M(2,3)=18$, $M(2,5)=148$, $M(4,4)=2679$) and bounds $\ln M(8, 16) / 128$ from below in exact `Fraction` arithmetic.

### 2. Certified Upper Bound (2-Row Honeycomb Strip Finner Inequality + Collatz–Wielandt)

Partition the periodic brick-wall torus $H_{\text{per}}(2m, 2n)$ ($4mn$ vertices) into $m$ vertex-disjoint 2-row periodic horizontal strips (chains of hexagons). Each 2-column cell of a strip has 4 vertices $(u_0, u_1, v_0, v_1)$ with one internal vertical rung $(u_0, v_0)$ and two external vertical rungs (one upward from $u_1$, one downward from $v_1$). Every external rung connects two distinct strips, so each external rung appears in exactly 2 strips.

Let $g_S(\omega_{\text{ext}})$ be the number of matchings of strip $S$ avoiding vertices covered by occupied external rungs in $\omega_{\text{ext}}$. By **Finner's inequality** ($p = 2$):
$$M_{\text{per}}(2m, 2n) = \sum_{\omega_{\text{ext}}} \prod_{r=1}^{m} g_{S_r}(\omega_{\text{ext}}) \le \prod_{r=1}^{m} \left(\sum_{\omega_{\text{ext}}(S)} g_S(\omega_{\text{ext}}(S))^2\right)^{1/2} = \left(\mathrm{Tr}(Q^n)\right)^{m/2},$$
where $Q$ is the exact $16 \times 16$ nonnegative integer transfer matrix on two coupled copies of the 4-state horizontal boundary $\{0,1\}^2$. Taking $\ln / (4mn)$ as $m, n \to \infty$ gives $h_{\text{hc}} \le \frac{1}{8} \ln \rho(Q)$.

By the **Collatz–Wielandt theorem**, for any strictly positive integer vector $v > 0$, $\rho(Q) \le \max_i (Q v)_i / v_i =: R$. `run.py` certifies $R$ in exact `Fraction` arithmetic and bounds $\frac{1}{8} \ln R$ from above in exact `Fraction` arithmetic.

## Error Analysis

Both $\ln M(8,16)$ and $\ln R$ are bracketed in exact `Fraction` arithmetic by reducing $x = (3/2)^k y$ with $y \in [4/5, 5/4]$ and evaluating $\ln\left(\frac{1+t}{1-t}\right) = 2 \sum_{j=0}^{19} \frac{t^{2j+1}}{2j+1}$ ($|t| \le 1/5$) with the exact geometric-series remainder bound $\frac{2 |t|^{41}}{41 (1 - t^2)}$. Floating-point arithmetic is used only to propose the positive integer witness $v$; all certified bounds have zero rounding error.
