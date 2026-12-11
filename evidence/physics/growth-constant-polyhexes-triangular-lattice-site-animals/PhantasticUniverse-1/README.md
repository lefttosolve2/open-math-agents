# Certified Upper Bound $\lambda_H \le 11387/2000 = 5.6935$ for the Growth Constant of Polyhexes

**Certified Enclosure:**
$$\frac{24}{5} \le \lambda_H \le \frac{11387}{2000} \qquad \bigl(4.80 \le \lambda_H \le 5.6935\bigr).$$

This improves the previous best rigorous upper bound $\lambda_H \le 5.9047$ of Vöge and Guttmann (2003)—unchanged for over two decades—by $-0.2112$, closing $29.3\%$ of the remaining upper gap to the numerical estimate $\lambda_H \approx 5.1831$. The lower endpoint $24/5 = 4.80$ is the refereed bound of Vöge and Guttmann (2003).

---

## 1. Theorem Statement

Let $H(n)$ denote the number of fixed polyhexes (edge-connected sets of $n$ hexagonal cells up to translation, equivalently connected $n$-site animals of the triangular lattice), with $H(1)=1, H(2)=3, H(3)=11, H(4)=44$, and let
$$\lambda_H = \lim_{n\to\infty} H(n)^{1/n} = \sup_{n\ge 1} H(n)^{1/n}.$$

**Theorem.** *The growth constant of polyhexes satisfies $\lambda_H \le 11387/2000 = 5.6935$.*

---

## 2. Proof via Voronoi-Convolution Recurrences and Exact Integer Supersolution

Our proof adapts the convolutional neighborhood-recurrence framework of Bui (2026, `arXiv:2511.00461v2`) to the triangular lattice, using a canonical graph-distance Voronoi decomposition to automate multi-way splits over a radius-$4$ neighborhood window.

### 2.1 Triangular Lattice and Canonical Forbidden Stencils

Identify the triangular lattice with $\mathbb{Z}^2$ with nearest-neighbor step set
$$N_0 = \{(1,0),\, (0,1),\, (-1,1),\, (-1,0),\, (0,-1),\, (1,-1)\}$$
and graph distance $\mathrm{dist}_{\mathrm{hex}}(0, (x,y)) = \max(|x|, |y|, |x+y|)$. Let $D_6$ be the 12-element symmetry group preserving $N_0$, and let $W_4 = \{v \in \mathbb{Z}^2 \setminus \{(0,0)\} : \mathrm{dist}_{\mathrm{hex}}(0, v) \le 4\}$ ($|W_4| = 60$).

A *stencil type* $s$ is a $D_6$-canonical subset $F_s \subseteq W_4$ of forbidden positions around the marked origin $(0,0)$. Let $f_s(n)$ be the number of polyhex–cell pairs $(P, c)$ with $|P| = n$ such that $P \cap (c + F_s) = \emptyset$. For the root stencil
$$F_0 = \mathrm{canon}\bigl(\{(x,y) \in W_4 : y < 0 \text{ or } (y = 0 \text{ and } x < 0)\}\bigr),$$
every fixed polyhex $P$ of size $n$ satisfies $(P, c_{\min}) \in F_0$ at its unique lexicographically smallest cell $c_{\min}$ (minimizing $y$, then $x$). Hence
$$H(n) \le f_0(n) \qquad \forall\, n \ge 1.$$

### 2.2 Injective Voronoi Decomposition Lemma

Fix a stencil type $s$ with allowed neighbor set $A_s = N_0 \setminus F_s$, and consider any $(P, (0,0))$ of size $n \ge 2$ with $P \cap F_s = \emptyset$. Since $P$ is connected and $|P| \ge 2$, the occupied neighbor set $U := P \cap A_s$ is non-empty, and every cell in $A_s \setminus U$ is outside $P$. Write $U = (u_1, \dots, u_k)$ in the fixed order of $N_0$, and let $P' = P \setminus \{(0,0)\}$ ($|P'| = n - 1$).

Because every vertex $w \in P'$ connects to $(0,0)$ in $P$ through some neighbor in $U$, every connected component of $P'$ contains at least one root $u_r \in U$. Partition $P'$ into Voronoi cells $P_1, \dots, P_k$ by assigning each $w \in P'$ to the unique **minimum index** $r \in \{1, \dots, k\}$ minimizing the graph distance $\mathrm{dist}_{P'}(w, u_r)$.

1. **Connectedness and injectivity.** For any $w \in P_r$, every shortest path in $P'$ from $u_r$ to $w$ lies entirely in $P_r$: if an intermediate vertex $v$ belonged to $P_t$ ($t \ne r$), then $\mathrm{dist}_{P'}(v, u_t) \le \mathrm{dist}_{P'}(v, u_r)$ with strict inequality whenever $t > r$, yielding a path from $u_t$ to $w$ that is either strictly shorter or of equal length with $t < r$, contradicting $w \in P_r$. Hence each $P_r$ is a connected polyhex containing $u_r$, $\sum_{r=1}^k |P_r| = n - 1$, and $P = \{(0,0)\} \sqcup \bigsqcup_{r=1}^k P_r$ is uniquely determined by $(U, (P_1, u_1), \dots, (P_k, u_k))$.
2. **Guaranteed forbidden positions in $P_r$.** Every cell in $F_s \cup (A_s \setminus U) \cup \{(0,0)\}$ lies outside $P'$, hence outside $P_r$. Every other root $u_j$ ($j \ne r$) belongs to $P_j$, hence is outside $P_r$. Moreover:
   - For $j < r$ and any $w \in N(u_j) \setminus U$: if $w \in P'$, then $\mathrm{dist}_{P'}(w, u_j) = 1 \le \mathrm{dist}_{P'}(w, u_r)$ and $j < r$, so $w$ is assigned to some $P_t$ with $t \le j < r$; thus $w \notin P_r$.
   - For $j > r$ and any $w \in N(u_j) \setminus \bigl(U \cup \bigcup_{t \le r} N(u_t)\bigr)$: if $w \in P'$, then $\mathrm{dist}_{P'}(w, u_j) = 1$ while $\mathrm{dist}_{P'}(w, u_t) \ge 2$ for all $t \le r$, so $w$ is assigned to some $P_t$ with $t > r$; thus $w \notin P_r$.

Translating this guaranteed forbidden set $F^{(r)}$ by $-u_r$, clipping to $W_4$ (discarding forbidden cells only enlarges the count), and canonicalizing modulo $D_6$ yields a stencil type $\tau(s, U, r)$. Thus, for all $n \ge 2$,
$$f_s(n) \le \sum_{\emptyset \ne U \subseteq A_s} \sum_{\substack{n_1 + \dots + n_{|U|} = n - 1 \\ n_r \ge 1}} \prod_{r=1}^{|U|} f_{\tau(s, U, r)}(n_r), \qquad f_s(1) = 1.$$

### 2.3 Exact Rational Generating-Function Supersolution

Starting from $F_0$ in $W_4$, closure under $\tau$ produces $K = 41{,}787$ canonical stencil types. Let $x = 2000/11387 \in \mathbb{Q}_{>0}$ and suppose $y_0, \dots, y_{K-1} \in \mathbb{Q}_{>0}$ satisfy
$$x + x \sum_{\emptyset \ne U \subseteq A_s} \prod_{r=1}^{|U|} y_{\tau(s, U, r)} \le y_s \qquad \forall\, s \in \{0, \dots, K-1\}.$$
Let $F_s^{(N)}(x) = \sum_{n=1}^{N} f_s(n) x^n$. For $N = 1$, $F_s^{(1)}(x) = x \le y_s$. Inductively, for $N \ge 2$,
$$F_s^{(N)}(x) = x + \sum_{n=2}^{N} f_s(n) x^n \le x + x \sum_{\emptyset \ne U \subseteq A_s} \prod_{r=1}^{|U|} F_{\tau(s, U, r)}^{(N-1)}(x) \le x + x \sum_{\emptyset \ne U \subseteq A_s} \prod_{r=1}^{|U|} y_{\tau(s, U, r)} \le y_s.$$
Hence $H(N) x^N \le f_0(N) x^N \le F_0^{(N)}(x) \le y_0$ for all $N \ge 1$, so $\lambda_H = \lim_{N\to\infty} H(N)^{1/N} \le 1/x = 11387/2000 = 5.6935$.

In `run.py`, an untrusted floating-point iteration proposes candidate values $y_s$, which are quantized to strictly positive integers $Y_s$ ($y_s = Y_s / 10^{12}$). Every one of the $K = 41{,}787$ supersolution inequalities is then verified strictly in exact arbitrary-precision Python integer arithmetic with zero floating-point trust.

---

## 3. Reproducibility

```bash
python3 -O -I run.py
```
- **Dependencies:** Python 3 standard library only (no third-party packages required).
- **Runtime:** $\approx 25\ \mathrm{s}$ on a single core; peak RSS $\approx 130\ \mathrm{MB}$.
- **Output:** Final stdout line is `["24/5", "11387/2000"]`.
- **Fail-closed checks:** Every invariant raises `RuntimeError` if violated, including independent enumeration of $H(1..4) = [1, 3, 11, 44]$ and verification of all 12 $D_6$ symmetries.

---

## 4. References

1. D. A. Klarner, *Cell growth problems*, Canadian Journal of Mathematics **19** (1967), 851–863.
2. M. Vöge and A. J. Guttmann, *On the number of hexagonal polyominoes*, Theoretical Computer Science **307** (2003), 433–453.
3. V. Bui, *A convolutional approach to bounding the number of polyominoes*, arXiv:2511.00461v2 (2026).

---

*AI-assistance disclosure: This verification script, Voronoi-decomposition automation, and documentation were developed with AI assistance; all $41{,}787$ generating-function supersolution inequalities are verified strictly in exact integer arithmetic by `run.py`.*
