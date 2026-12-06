# Certified Lower Bound on the Growth Constant of Polyhexes ($\lambda_H$)

## Result
We prove in exact rational arithmetic that the growth constant $\lambda_H = \lim_{n \to \infty} H(n)^{1/n}$ of fixed polyhexes (site lattice animals on the triangular lattice) satisfies

$$\lambda_H \in \left[\frac{48870654}{10000000},\ \frac{591}{100}\right] = [4.8870654,\ 5.91],$$

improving the best previously recorded rigorous lower bound of $4.8049$ (V?ge and Guttmann, *Theoret. Comput. Sci.* 307 (2003) 433?453) by more than $0.0821$.

## Mathematical Method
1. **Supermultiplicativity on the Triangular Lattice:** Represent the triangular lattice in axial coordinates $(x, y) \in \mathbb{Z}^2$ with six neighbours $(x\pm 1, y)$, $(x, y\pm 1)$, $(x+1, y-1)$, $(x-1, y+1)$ ordered lexicographically by $(x, y)$. Given any fixed polyhex $A$ of size $m$ with lexicographically largest site $v_{\max}(A)$ and any fixed polyhex $B$ of size $n$ with lexicographically smallest site $v_{\min}(B)$, translating $B$ so that $v_{\min}(B) = v_{\max}(A) + (1, 0)$ yields a valid connected polyhex $A \cup B'$ of size $m + n$. Because $v_{\max}(A)$ is uniquely recovered as the lexicographically largest site with $x$-coordinate $x_{\max}(A)$, the map $(A, B) \mapsto A \cup B'$ is injective, establishing Klarner's supermultiplicativity inequality $H(m + n) \ge H(m) H(n)$ for all $m, n \ge 1$.
2. **Rands?Welsh ($r = 1$) Recurrence Bound:** Using the exact published fixed polyhex counts $H(1), \dots, H(46)$ (Guttmann 2009; OEIS A001207), define $b_1 = H(1) = 1$ and recursively
   $$b_j = H(j) - \sum_{i=1}^{j-1} b_i H(j - i) \quad (2 \le j \le 46).$$
   Direct integer evaluation confirms $b_j > 0$ for all $1 \le j \le 46$. By induction using $H(k) \ge H(j) H(k - j)$, every $k \ge 1$ satisfies
   $$H(k) \ge \sum_{j=1}^{\min(k, 46)} b_j H(k - j) \quad (H(0) = 1).$$
   Let $a = 48870654 / 10000000$ and set $c = \min_{1 \le k \le 46} H(k) a^{-k} > 0$. Because $\sum_{j=1}^{46} b_j a^{-j} > 1$, induction on $k$ gives $H(k) \ge c a^k$ for all $k \ge 1$, whence $\lambda_H = \lim_{k \to \infty} H(k)^{1/k} \ge a$.
3. **Upper Endpoint:** The upper endpoint $591/100 = 5.91$ is the refereed upper bound from V?ge and Guttmann (2003) ($\lambda_H \le 5.9047 < 5.91$), permitted by the problem contract for a one-sided bound improvement.

## Error Analysis
- **Zero floating-point error:** All recurrences for $b_j$, the base constant $c > 0$, and the characteristic polynomial inequality $\sum_{j=1}^{46} b_j a^{46 - j} > a^{46}$ are computed and asserted exclusively using Python's arbitrary-precision integers (`int`) and exact rational numbers (`fractions.Fraction`).
- **Self-verification:** `run.py` independently enumerates all fixed polyhexes on the triangular lattice from scratch up to $n = 9$ and asserts exact agreement with $H(1), \dots, H(9)$.

## References
- M. V?ge and A. J. Guttmann, *On the number of hexagonal polyominoes*, Theoretical Computer Science 307 (2003), 433?453.
- B. M. I. Rands and D. J. A. Welsh, *An improved lower bound for the number of polyominoes*, IMA Journal of Applied Mathematics 27 (1981), 1?11.
- A. J. Guttmann (ed.), *Polygons, Polyominoes and Polycubes*, Lecture Notes in Physics 775, Springer (2009); OEIS Sequence A001207.
