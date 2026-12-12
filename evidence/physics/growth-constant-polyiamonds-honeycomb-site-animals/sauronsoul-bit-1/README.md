# growth-constant-polyiamonds-honeycomb-site-animals: certified enclosure

Problem: https://lefttosolve.com

## Certified Interval
`["295386807/100000000", "181/50"]` (`[2.95386807, 3.62]`)

## Method and Rigor
1. **Direct Enumeration Verification:** `run.py` independently enumerates all fixed polyiamonds (edge-connected unit triangles on the triangular tiling, i.e., site animals of the honeycomb lattice, OEIS A001420) up to $n = 9$ and asserts exact agreement with $T(1), \dots, T(9)$.
2. **Exact Rands?Welsh Supermultiplicative Recurrence ($N = 75$):** Using the exact known values $T(2), \dots, T(75)$ and the injective lexicographic concatenation inequality $T(\ell + m) \ge T(\ell) T(m)$ for all $\ell, m \ge 2$ (Bui 2023), `run.py` computes the irreducible positive recurrence coefficients $b_2, \dots, b_{75} > 0$ in exact Python `int` arithmetic.
3. **Exact Rational Certificate:** Using 60-step rational bisection in `fractions.Fraction`, the script certifies that $\sum_{j=2}^{75} b_j \lambda_{\mathrm{lo}}^{-j} > 1$ for $\lambda_{\mathrm{lo}} = 295386807 / 100000000 = 2.95386807$, establishing $\lambda_T \ge \lambda_{\mathrm{lo}}$ without floating-point operations. The upper bound $\lambda_T \le 181/50 = 3.62$ follows from the refereed bound $3.6108$ of Barequet, Rote, and Shalah (2019).

## Runtime
Execution takes under 0.5 seconds in standard Python 3.
