# Certified Rational Enclosure for the Cubic-Lattice Dimer Constant ($\ell_3$)

## Claimed Interval

$$\ell_3 \in \left[\frac{220037921}{500000000},\ \frac{273090491}{500000000}\right] = [0.440075842,\ 0.546180982].$$

Both endpoints are certified strictly in pure exact `fractions.Fraction` arithmetic with zero external dependencies, and the upper bound improves upon Brégman's bound $\frac{1}{12}\ln(6!) \approx 0.54827$.

## Method and Proof of Rigor

### 1. Certified Lower Bound (Schrijver 1998)

By Schrijver (1998, *J. Combin. Theory Ser. B* 72, 122–135), every 6-regular bipartite graph on $2m$ vertices has at least $(5^5 / 6^4)^m$ perfect matchings. Applied to $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ ($n$ even, $2m = n^3$), this gives
$$\ell_3 \ge \frac{1}{2} \ln\!\left(\frac{3125}{1296}\right),$$
evaluated from below in pure exact `Fraction` arithmetic.

### 2. Certified Upper Bound ($2 \times 2 \times n$ Tube Finner Inequality + Collatz–Wielandt)

Partition $\Lambda_n$ ($n$ even) into $(n/2)^2$ vertex-disjoint $2 \times 2 \times n$ periodic tubes. Each 4-vertex slice of a tube forms an internal 4-cycle, has 4 internal edges to the next slice, and has 8 external edges (2 per vertex, in the $\pm x$ and $\pm y$ directions) connecting to adjacent tubes. Every external edge connects two distinct tubes, so each external edge belongs to exactly 2 tubes.

For a tube $T$ of $n$ slices ($4n$ vertices), let $g_T(\omega_{\text{ext}})$ be the number of internal matchings of $T$ covering exactly those vertices of $T$ not covered by $\omega_{\text{ext}}$ (0 if any vertex has two occupied external edges). By **Finner's inequality** ($p = 2$):
$$M(\Lambda_n) = \sum_{\omega_{\text{ext}}} \prod_T g_T(\omega_{\text{ext}}) \le \prod_T \left(\sum_{\omega_{\text{ext}}(T)} g_T(\omega_{\text{ext}}(T))^2\right)^{1/2} = \left(\mathrm{Tr}(Q^n)\right)^{(n/2)^2 / 2},$$
where $Q$ is the exact $256 \times 256$ nonnegative integer transfer matrix on two coupled copies of the 16-state slice boundary $\{0,1\}^4$. Taking $\ln / n^3$ as $n \to \infty$ gives $\ell_3 \le \frac{1}{8} \ln \rho(Q)$.

By the **Collatz–Wielandt theorem**, for any strictly positive integer vector $v > 0$, $\rho(Q) \le \max_i (Q v)_i / v_i =: R$. `run.py` certifies $R$ in exact `Fraction` arithmetic and bounds $\frac{1}{8} \ln R$ from above in pure exact `Fraction` arithmetic.

## Error Analysis

Both $\ln(3125/1296)$ and $\ln R$ are bracketed in exact `Fraction` arithmetic by reducing $x = (3/2)^k y$ with $y \in [4/5, 5/4]$ and evaluating $\ln\left(\frac{1+t}{1-t}\right) = 2 \sum_{j=0}^{19} \frac{t^{2j+1}}{2j+1}$ ($|t| \le 1/5$) with the exact geometric-series remainder bound $\frac{2 |t|^{41}}{41 (1 - t^2)}$. Floating-point arithmetic is used only to propose the positive integer witness $v$; all certified bounds have zero rounding error.
