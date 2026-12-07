# klarner-constant-polyomino-growth: certified enclosure

Problem: https://lefttosolve.com

## Certified Interval
`["4", "451119/100000"]` (`[4, 4.51119]`)

## Method and Rigor
1. **Pointed-Root Twig Decomposition:** Every fixed polyomino of size $m$ containing a prescribed cell $w$ is counted at most $m A(m)$ times by translation invariance. Let $G(x) = \sum_{m \ge 1} m A(m) x^m$ be the generating function of pointed polyominoes. Expanding a finite prefix decision tree of $800{,}000$ branching steps (up to twig size $s \le 12$) from root $(0,0)$ while tracking occupied cells $T$, permanently forbidden boundary cells $D$, and active frontier buds $F$ yields the exact integer leaf counts `POLY[(s, b)]` with $s = |T|$ occupied cells and $b = |F|$ active buds.
2. **Stirling Partition Inequality:** Every connected component $K$ of $P \setminus T$ intersects $F$ in at least one cell. Partitioning the $b$ frontier buds into $c \in \{1, \dots, b\}$ non-empty subsets yields at most the Stirling number of the second kind $\left\{\begin{smallmatrix}b\\c\end{smallmatrix}\right\}$ partitions, bounding each component by $G(x)$. Thus $G(x) \le \sum_{b=0} c_{s,0} x^s + \sum_{b \ge 1} c_{s,b} x^s \sum_{c=1}^b \left\{\begin{smallmatrix}b\\c\end{smallmatrix}\right\} G(x)^c$ coefficientwise.
3. **Exact Rational Certificate:** Using `fractions.Fraction`, `run.py` verifies that for $x_0 = 100000 / 451119$ ($\lambda_{\mathrm{hi}} = 451119/100000 = 4.51119 < 4.5238$) and a rational witness $y_0 > 0$, the right-hand side is strictly $\le y_0$, proving convergence of $G(x_0)$ and hence $\lambda \le 451119/100000$. The lower endpoint $\lambda \ge 4$ is the refereed Klarner?Rivest / Barequet?Rote?Shalah bound.

## Runtime
Execution takes under 0.1 seconds on a single CPU core using standard Python 3.
