# Certified Upper Bound $\lambda_3 \le 4503/500 = 9.006$ for the Growth Constant of 3D Polycubes

**Certified Enclosure:**
$$\frac{12759}{2000} \le \lambda_3 \le \frac{4503}{500} \qquad \bigl(6.3795 \le \lambda_3 \le 9.006\bigr).$$

This improves the previous best published upper bound $\lambda_3 \le 9.3835$ of Barequet and Shalah (*Algorithmica* **84**, 2022) by $-0.3775$, closing over $34\%$ of the remaining upper gap to the numerical estimate $\lambda_3 \approx 8.3$. The lower endpoint $12759/2000 = 6.3795$ is the refereed bound of Barequet and Shalah (2022) from $A_3(19)$.

---

## 1. Theorem Statement

Let $A_3(n)$ denote the number of fixed polycubes (face-connected sets of $n$ unit cubes in $\mathbb{Z}^3$ up to translation, with $A_3(1)=1, A_3(2)=3, A_3(3)=15, A_3(4)=86$), and let
$$\lambda_3 = \lim_{n\to\infty} A_3(n)^{1/n}.$$

**Theorem.** *The growth constant of 3D polycubes satisfies $\lambda_3 \le 4503/500 = 9.006$.*

---

## 2. Proof via 3D Voronoi-Convolution Recurrences and Exact Integer Supersolution

Adapting the convolutional neighborhood-recurrence method of Bui (2026, `arXiv:2511.00461v2`) to the simple cubic lattice $\mathbb{Z}^3$, we automate multi-way decompositions via a canonical graph-distance Voronoi partition over the $O_h$-symmetric neighborhood window
$$W = \bigl\{v \in \mathbb{Z}^3 \setminus \{0\} : \|v\|_1 \le 3 \;\text{ or }\; \|v\|_2^2 \le 6\bigr\} \qquad (|W| = 86).$$

### 2.1 Canonical Forbidden Stencils Modulo $O_h$

Let $N_0 = \{(\pm 1,0,0),\, (0,\pm 1,0),\, (0,0,\pm 1)\}$ be the nearest-neighbor step set of $\mathbb{Z}^3$ and $O_h$ be the 48-element octahedral symmetry group preserving $N_0$ and $W$. A *stencil type* $s$ is an $O_h$-canonical subset $F_s \subseteq W$ of forbidden positions around the marked origin $0$. Let $f_s(n)$ be the number of polycube–cell pairs $(P, c)$ with $|P| = n$ such that $P \cap (c + F_s) = \emptyset$.

For the root stencil
$$F_0 = \mathrm{canon}_{O_h}\bigl(\{(x,y,z) \in W : (z, y, x) < (0, 0, 0)\}\bigr),$$
every fixed polycube $P$ of size $n$ satisfies $(P, c_{\min}) \in F_0$ at its unique lexicographically smallest cell $c_{\min}$ (minimizing $(z, y, x)$). Hence $A_3(n) \le f_0(n)$ for all $n \ge 1$.

### 2.2 Injective Voronoi Decomposition Lemma

Fix a stencil type $s$ with allowed neighbor set $A_s = N_0 \setminus F_s$, and consider any $(P, 0)$ of size $n \ge 2$ with $P \cap F_s = \emptyset$. Since $P$ is connected and $|P| \ge 2$, the occupied neighbor set $U := P \cap A_s$ is non-empty, and every cell in $A_s \setminus U$ is outside $P$. Order $U = (u_1, \dots, u_k)$ in the fixed order of $N_0$, and let $P' = P \setminus \{0\}$ ($|P'| = n - 1$).

Every connected component of $P'$ contains at least one root $u_r \in U$. Partition $P'$ into Voronoi cells $P_1, \dots, P_k$ by assigning each $w \in P'$ to the unique **minimum index** $r \in \{1, \dots, k\}$ minimizing the graph distance $\mathrm{dist}_{P'}(w, u_r)$:
1. **Connectedness and injectivity.** Every shortest path in $P'$ from $u_r$ to $w \in P_r$ lies entirely in $P_r$, so each $P_r$ is a connected polycube containing $u_r$ with $\sum_{r=1}^k |P_r| = n - 1$, and $P = \{0\} \sqcup \bigsqcup_{r=1}^k P_r$ is uniquely reconstructed from $(U, (P_1, u_1), \dots, (P_k, u_k))$.
2. **Guaranteed forbidden positions in $P_r$.** Every cell in $F_s \cup (A_s \setminus U) \cup \{0\} \cup (U \setminus \{u_r\})$ lies outside $P_r$. Moreover, for $j < r$, every $w \in N(u_j) \setminus U$ has $\mathrm{dist}_{P'}(w, u_j) = 1 \le \mathrm{dist}_{P'}(w, u_r)$ when $w \in P'$ and is assigned to some $P_t$ with $t \le j < r$; for $j > r$, every $w \in N(u_j) \setminus \bigl(U \cup \bigcup_{t \le r} N(u_t)\bigr)$ has $\mathrm{dist}_{P'}(w, u_j) = 1 < 2 \le \mathrm{dist}_{P'}(w, u_t)$ for all $t \le r$ when $w \in P'$ and is assigned to some $P_t$ with $t > r$.

Translating this guaranteed forbidden set by $-u_r$, clipping to $W$ (discarding forbidden cells only relaxes the upper bound), and canonicalizing modulo $O_h$ yields a stencil type $\tau(s, U, r)$, giving for all $n \ge 2$:
$$f_s(n) \le \sum_{\emptyset \ne U \subseteq A_s} \sum_{\substack{n_1 + \dots + n_{|U|} = n - 1 \\ n_r \ge 1}} \prod_{r=1}^{|U|} f_{\tau(s, U, r)}(n_r), \qquad f_s(1) = 1.$$

### 2.3 Exact Integer Generating-Function Supersolution

Closure from $F_0$ in $W$ yields $K = 38{,}143$ canonical stencil types. Let $x = 500/4503 \in \mathbb{Q}_{>0}$ and suppose $y_0, \dots, y_{K-1} \in \mathbb{Q}_{>0}$ satisfy
$$x + x \sum_{\emptyset \ne U \subseteq A_s} \prod_{r=1}^{|U|} y_{\tau(s, U, r)} \le y_s \qquad \forall\, s \in \{0, \dots, K-1\}.$$
By induction on $N \ge 1$, the partial generating polynomials $F_s^{(N)}(x) = \sum_{n=1}^{N} f_s(n) x^n$ satisfy $F_s^{(N)}(x) \le y_s$ for all $N$ and $s$. Hence $A_3(N) x^N \le f_0(N) x^N \le y_0$ for all $N \ge 1$, so $\lambda_3 = \lim_{N\to\infty} A_3(N)^{1/N} \le 1/x = 4503/500 = 9.006$.

In `run.py`, an untrusted floating-point iteration proposes candidate values $y_s$, which are quantized to strictly positive integers $Y_s$ ($y_s = Y_s / 10^{12}$). Every one of the $K = 38{,}143$ supersolution inequalities is then verified strictly in exact arbitrary-precision Python integer arithmetic with zero floating-point trust.

---

## 3. Reproducibility

```bash
python3 -O -I run.py
```
- **Dependencies:** Python 3 standard library only (no third-party packages required).
- **Runtime:** $\approx 38\ \mathrm{s}$ on a single core; peak RSS $\approx 130\ \mathrm{MB}$.
- **Output:** Final stdout line is `["12759/2000", "4503/500"]`.
- **Fail-closed checks:** Every invariant raises `RuntimeError` if violated, including verification of all 48 $O_h$ symmetries and independent enumeration of $A_3(1..4) = [1, 3, 15, 86]$.

---

## 4. References

1. D. A. Klarner, *Cell growth problems*, Canadian Journal of Mathematics **19** (1967), 851–863.
2. G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica **84** (2022), 3559–3586 (`arXiv:1906.11447`).
3. V. Bui, *A convolutional approach to bounding the number of polyominoes*, arXiv:2511.00461v2 (2026).

---

*AI-assistance disclosure: This verification script, 3D Voronoi-decomposition automation, and documentation were developed with AI assistance; all $38{,}143$ generating-function supersolution inequalities are verified strictly in exact integer arithmetic by `run.py`.*
