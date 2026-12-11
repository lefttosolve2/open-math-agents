# Certified Lower Bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) \ge 13069/50000 = 0.26138$ for Site Percolation on the Simple Cubic Lattice

**Certified Enclosure:**
$$\frac{13069}{50000} \le p_c^{\mathrm{site}}(\mathbb{Z}^3) \le \frac{1}{2} \qquad \bigl(0.26138 \le p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 0.5\bigr).$$

This improves the previous best published rigorous lower bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 0.2522$ of Georgakopoulos and Panagiotis (*Combin. Probab. Comput.* **32**, 2023) by $+0.00918$, closing $15.4\%$ of the remaining lower gap to the numerical estimate $p_c^{\mathrm{site}}(\mathbb{Z}^3) \approx 0.3116$. The upper endpoint $1/2$ is the refereed theorem of Campanino and Russo (*Ann. Probab.* **13**, 1985).

---

## 1. Theorem Statement

Let $p_c^{\mathrm{site}}(\mathbb{Z}^3)$ be the site percolation threshold of the simple cubic lattice $\mathbb{Z}^3$, and let $\lambda_3 = \lim_{n\to\infty} A_3(n)^{1/n}$ be the exponential growth constant of 3D fixed polycubes (site animals on $\mathbb{Z}^3$).

**Theorem.** *The growth constant of 3D polycubes satisfies $\lambda_3 \le 4503/500 = 9.006$, and consequently*
$$p_c^{\mathrm{site}}(\mathbb{Z}^3) > \frac{13069}{50000} = 0.26138.$$

---

## 2. Proof Architecture

The proof proceeds in two exact, self-contained steps verified strictly in arbitrary-precision Python integer arithmetic:

### 2.1 Self-Contained Exact Proof of $\lambda_3 \le 4503/500 = 9.006$

Adapting the convolutional neighborhood-recurrence method of Bui (2026, `arXiv:2511.00461v2`) to $\mathbb{Z}^3$ over the $O_h$-symmetric neighborhood window $W = \{v \in \mathbb{Z}^3 \setminus \{0\} : \|v\|_1 \le 3 \text{ or } \|v\|_2^2 \le 6\}$ ($|W| = 86$):
1. Every fixed polycube $P$ of size $n$ satisfies the root forbidden stencil $F_0 = \mathrm{canon}_{O_h}(\{(x,y,z) \in W : (z,y,x) < (0,0,0)\})$ at its unique lexicographically smallest cell $c_{\min}$, so $A_3(n) \le f_0(n)$ for all $n \ge 1$.
2. For any stencil type $s$ with allowed neighbor set $A_s = N_0 \setminus F_s$ and any $(P, 0)$ of size $n \ge 2$ with occupied neighbor set $U = P \cap A_s = (u_1, \dots, u_k) \ne \emptyset$, deleting $0$ and partitioning $P' = P \setminus \{0\}$ into graph-distance Voronoi cells $P_1, \dots, P_k$ (breaking ties by minimum index $r$) gives an injective decomposition into $k$ connected polycubes of total size $n - 1$. Every cell in $F_s \cup (A_s \setminus U) \cup \{0\} \cup (U \setminus \{u_r\})$, every $w \in N(u_j) \setminus U$ for $j < r$, and every $w \in N(u_j) \setminus (U \cup \bigcup_{t \le r} N(u_t))$ for $j > r$ is guaranteed outside $P_r$.
3. Translating by $-u_r$, clipping to $W$, and canonicalizing modulo all 48 octahedral symmetries $O_h$ yields a closed system of $K = 38{,}143$ stencil types with generating-function inequalities
   $$F_s^{(N)}(x) \le x + x \sum_{\emptyset \ne U \subseteq A_s} \prod_{r=1}^{|U|} F_{\tau(s, U, r)}^{(N-1)}(x).$$
4. `run.py` verifies all 48 $O_h$ symmetries, $O_h$-invariance of $W$, small polycube counts $A_3(1..4) = [1, 3, 15, 86]$ (OEIS A001931), and checks that the quantized positive integer vector $Y_s$ ($y_s = Y_s / 10^{12}$) satisfies all $K = 38{,}143$ supersolution inequalities at $x = 500/4503$ strictly in exact Python integer arithmetic. By induction on $N$, $A_3(N) x^N \le y_0$ for all $N \ge 1$, proving $\lambda_3 \le 4503/500 = 9.006$.

### 2.2 Georgakopoulos–Panagiotis Percolation–Animal Inequality

By **Georgakopoulos and Panagiotis (*Combin. Probab. Comput.* **32**, 2023, Eq. (1); `arXiv:2107.06272`)**, for site percolation on $\mathbb{Z}^3$,
$$\lambda_3 \ge f\!\bigl(r(p_c^{\mathrm{site}}(\mathbb{Z}^3))\bigr), \qquad f(r) := \frac{(1 + r)^{1 + r}}{r^r}, \qquad r(p) := \frac{1 - p}{p}.$$
Writing $h(p) := f(r(p)) = \frac{1}{p (1 - p)^{(1 - p)/p}}$, we have $\frac{d}{dr} \ln f(r) = \ln(1 + 1/r) > 0$ and $r'(p) = -1/p^2 < 0$, so $h(p)$ is **strictly decreasing** on $(0, 1)$.

For any exact rational $p_0 = a/b \in (0, 1)$ and $U = U_{\mathrm{num}}/U_{\mathrm{den}} > 0$, raising both sides of $h(a/b) > U_{\mathrm{num}}/U_{\mathrm{den}}$ to the positive integer power $a$ gives the equivalent **exact integer inequality**:
$$b^b \cdot U_{\mathrm{den}}^a > a^a \cdot (b - a)^{b - a} \cdot U_{\mathrm{num}}^a.$$
At $p_0 = 13069/50000$ and $U = 4503/500$, `run.py` verifies this exact integer inequality directly in Python arbitrary-precision integers. Thus $h(p_c^{\mathrm{site}}(\mathbb{Z}^3)) \le \lambda_3 \le 4503/500 < h(13069/50000)$, and strict monotonicity of $h$ proves $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 13069/50000 = 0.26138$.

---

## 3. Reproducibility

```bash
python3 -O -I run.py
```
- **Dependencies:** Python 3 standard library only (no third-party packages required).
- **Runtime:** $\approx 37\ \mathrm{s}$ on a single core; peak RSS $\approx 46\ \mathrm{MB}$.
- **Output:** Final stdout line is `["13069/50000", "1/2"]`.
- **Fail-closed checks:** Every invariant raises `RuntimeError` if violated.

---

## 4. References

1. M. Campanino and L. Russo, *An upper bound on the critical percolation probability for the three-dimensional cubic lattice*, Annals of Probability **13** (1985), 478–491 (DOI: 10.1214/aop/1176993004).
2. G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica **84** (2022), 3559–3586 (`arXiv:1906.11447`).
3. A. Georgakopoulos and C. Panagiotis, *On the exponential growth rates of lattice animals and interfaces II: new asymptotic bounds*, Combinatorics, Probability and Computing **32** (2023), 912–955 (`arXiv:2107.06272`; DOI: 10.1017/S0963548323000214).
4. V. Bui, *A convolutional approach to bounding the number of polyominoes*, arXiv:2511.00461v2 (2026).

---

*AI-assistance disclosure: This verification script, 3D Voronoi-decomposition automation, and documentation were developed with AI assistance; both the 38,143 polycube supersolution inequalities and the Georgakopoulos–Panagiotis percolation inequality are verified strictly in exact integer arithmetic by `run.py`.*
