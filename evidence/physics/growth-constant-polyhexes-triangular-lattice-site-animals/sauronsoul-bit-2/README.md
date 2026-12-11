# Improved Certified Enclosure on the Growth Constant of Polyhexes ($\lambda_H$)

## Result
We prove in exact rational arithmetic that the growth constant $\lambda_H = \lim_{n \to \infty} H(n)^{1/n}$ of fixed polyhexes (site lattice animals on the triangular lattice) satisfies

$$\lambda_H \in \left[\frac{4930289}{1000000},\ \frac{59047}{10000}\right] = [4.930289,\ 5.9047],$$

improving the previous Rands-Welsh ($r = 1$) lower bound of $4.8870654$ by $+0.0432236$ and the refereed lower bound of $4.8049$ (Voge and Guttmann, *Theoret. Comput. Sci.* 307, 2003) by $+0.125389$.

## Mathematical Method
1. **Two-Way Injective Concatenation ($H(m + n) \ge 2 H(m) H(n)$):**
   Represent the triangular lattice in axial coordinates $(x, y) \in \mathbb{Z}^2$ ordered lexicographically. For any fixed polyhex $A$ of size $m$ with lexicographically largest site $v_{\max}(A) = (x_A, y_A)$ and any fixed polyhex $B$ of size $n$ with lexicographically smallest site $v_{\min}(B) = (0, 0)$, consider the two translations $B_1 = B + v_{\max}(A) + (1, 0)$ and $B_2 = B + v_{\max}(A) + (0, 1)$. Every site of $B_1$ and $B_2$ is lexicographically strictly greater than $v_{\max}(A)$, so $A$ is uniquely recovered from $C = A \cup B_t$ as its $m$ lexicographically smallest sites. Moreover, the site $v_{\max}(A) + (0, 1)$ is unoccupied in $A \cup B_1$ (since $v_{\max}(A) + (0, 1) > v_{\max}(A)$ and all sites of $B_1$ have $x \ge x_A + 1$) whereas it is occupied in $A \cup B_2$, making the two families disjoint. Hence $H(m + n) \ge 2 H(m) H(n)$ for all $m, n \ge 1$.

2. **Strengthened Rands-Welsh Recurrence:**
   Using the exact published counts $H(1), \dots, H(46)$ (Guttmann 2009; OEIS A001207), define $b_1 = H(1) = 1$ and recursively
   $$b_j = H(j) - 2 \sum_{i=1}^{j-1} b_i H(j - i) \quad (2 \le j \le 46).$$
   Exact integer computation verifies $b_j > 0$ for all $1 \le j \le 46$. By induction using $H(k) \ge 2 H(j) H(k - j)$, every $k \ge 1$ satisfies $H(k) \ge 2 \sum_{j=1}^{\min(k, 46)} b_j H(k - j)$. Since $2 \sum_{j=1}^{46} b_j a^{-j} > 1$ for $a = 4930289/1000000$, induction yields $H(k) \ge c a^k$ with $c = \min_{1 \le k \le 46} H(k) a^{-k} > 0$, proving $\lambda_H \ge 4930289/1000000$.

3. **Upper Endpoint:**
   The upper endpoint $59047/10000 = 5.9047$ matches the refereed upper bound from Voge and Guttmann (2003).

## Error Analysis and Runtime
All recurrences, characteristic polynomial inequalities, and direct enumerations up to $n = 8$ use Python's exact arbitrary-precision integers (`int`) and exact rationals (`fractions.Fraction`) with zero floating-point operations. Runtime on one CPU core is under 1 second.
