# Certified Lower Bound for Site Percolation on the Simple Cubic Lattice ($p_c^{\mathrm{site}}(\mathbb{Z}^3) \ge 2591/10000 = 0.2591$)

**Claim:** $2591/10000 \le p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 1/2$.

This improves on the best published rigorous lower bound listed in the brief (`0.2522`, Georgakopoulos–Panagiotis, *Combin. Probab. Comput.* 32, 2023) as well as the existing open PR `#218699` (`129/500 = 0.258`). The upper endpoint `1/2` is the Campanino–Russo theorem (*Ann. Probab.* 13, 1985, 478–491), explicitly permitted by the brief for a one-sided bound.

---

## Proof Overview (100% Self-Contained, Exact Integer Verification)

Fix $p = 2591/10000$ and let each site of $\mathbb{Z}^3$ be open independently with probability $p$.
For any pair of disjoint finite subsets $(R, F)$ of $\mathbb{Z}^3$ with $R \ne \emptyset$ ($R$: open roots; $F$: forbidden/closed sites), let $C(R; F)$ denote the set of vertices reachable from $R$ by nearest-neighbour paths whose vertices outside $R$ are open and disjoint from $F$. For any integer $n \ge 1$, define
$$\chi_n(R; F) = \mathbb{E}_p\bigl[\min(|C(R; F)|,\, n)\bigr] \le n.$$
Conditionally on the origin being open, $C(0) = C(\{0\}; \emptyset)$, so $\mathbb{E}_p[|C(0)| \mid 0 \text{ open}] = \lim_{n \to \infty} \chi_n(\{0\}; \emptyset)$ by the Monotone Convergence Theorem.

### Four Elementary Lemmas
1. **L1 (Symmetry and Monotonicity):** $\chi_n(R; F)$ is invariant under lattice translations and the 48-element cubic symmetry group $O_h$. Moreover, if $F' \subseteq F$, then $C(R; F) \subseteq C(R; F')$, hence $\chi_n(R; F) \le \chi_n(R; F')$ (forgetting forbidden sites only increases $\chi_n$).
2. **L2 (Exact Root Reveal):** Choose any $r \in R$ and let $c_1, \dots, c_k$ be its fresh neighbours outside $R \cup F$. Revealing the open subset $S \subseteq \{c_1, \dots, c_k\}$ (independent of all sites outside $R \cup F \cup \{c_1, \dots, c_k\}$) separates $r$ (contributing $+1$ to $|C(R; F)|$) and yields
   $$\chi_n(R; F) \le 1 + \sum_{S \subseteq \{c_1, \dots, c_k\}} p^{|S|}(1 - p)^{k - |S|}\, \chi_n\bigl((R \setminus \{r\}) \cup S;\; F \cup \{r\} \cup (\{c_1, \dots, c_k\} \setminus S)\bigr).$$
3. **L3 (Exact Sequential Split):** For any disjoint partition $R = R_1 \cup R_2$, every open path from $R_1 \cup R_2$ avoiding $F$ has a last vertex in $R_1 \cup R_2$: if it lies in $R_2$, the suffix lies in $C(R_2; F)$; if it lies in $R_1$, the suffix avoids both $F$ and $R_2$, so it lies in $C(R_1; F \cup R_2)$. Hence
   $$C(R_1 \cup R_2; F) \subseteq C(R_1; F \cup R_2) \cup C(R_2; F),$$
   and therefore $\chi_n(R_1 \cup R_2; F) \le \chi_n(R_1; F \cup R_2) + \chi_n(R_2; F)$.
4. **L4 (Finite Linear Supersolution):** Applying L2, L3, and L1 (keeping $|R| \le 3$ with pairwise $L_1$-diameter $\le 2$, and trimming $F$ to sites $f$ within $L_1$-distance $\le 2$ or $L_\infty$-distance $\le 1$ of at least one root $r \in R$, canonicalized modulo translations and $O_h$) produces a closed finite family $\mathcal{S}$ of $47{,}811$ canonical states containing $s_0 = (\{0\}; \emptyset)$ and a nonnegative transition matrix $M(p)$ such that for every $n \ge 1$ and every $s \in \mathcal{S}$,
   $$\chi_n(s) \le 1 + \sum_{t \in \mathcal{S}} M_{s, t}(p)\, \chi_n(t).$$
   If a vector $u \in \mathbb{Q}_{>0}^{\mathcal{S}}$ satisfies $1 + M(p)\, u \le u$ componentwise, then by induction on $m \ge 1$,
   $$\chi_n \le \sum_{j=0}^{m-1} M(p)^j \mathbf{1} + M(p)^m \chi_n \le u + \bigl(\max_{s \in \mathcal{S}} \tfrac{n}{u_s}\bigr) M(p)^m u.$$
   Since $u - M(p) u \ge \mathbf{1} > 0$, we have $\max_s (M(p) u)_s / u_s < 1$, so $M(p)^m u \to 0$ as $m \to \infty$, yielding $\chi_n(s) \le u_s$ for all $n \ge 1$. Taking $n \to \infty$ gives $\mathbb{E}_p[|C(0)| \mid 0 \text{ open}] \le u_{s_0} < \infty$, so $\theta(p) = 0$ and $p_c^{\mathrm{site}}(\mathbb{Z}^3) \ge p$.

---

## Exact Integer Error Analysis

Floating-point power iteration (`w = M v`) is used *only* to propose a strictly positive candidate vector `v_flt`. The final proof in `run.py` uses **zero floating-point arithmetic**:
- `v_flt` is quantized to strictly positive Python integers `u_int` (`u_int[s] >= 1` for every $s \in \mathcal{S}$).
- Setting $p_{\mathrm{num}} = 2591$, $p_{\mathrm{den}} = 10000$, $q_{\mathrm{num}} = 7409$, for every state $s \in \mathcal{S}$ (with $k \le 6$ fresh neighbours), `run.py` verifies in **exact arbitrary-precision Python integer arithmetic** that
  $$\sum_{(t, a, b, c)} c \cdot p_{\mathrm{num}}^a \cdot q_{\mathrm{num}}^b \cdot u_{\mathrm{int}}[t] \;<\; u_{\mathrm{int}}[s] \cdot p_{\mathrm{den}}^k.$$
Dividing by $p_{\mathrm{den}}^k$ yields $(M(p)\, u_{\mathrm{int}})_s < u_{\mathrm{int}}[s]$ for every $s \in \mathcal{S}$ with zero rounding error. Letting $\varepsilon = \min_{s \in \mathcal{S}} \bigl(u_{\mathrm{int}}[s] - (M(p)\, u_{\mathrm{int}})_s\bigr) > 0$, the scaled rational vector $U = \varepsilon^{-1} u_{\mathrm{int}} \in \mathbb{Q}_{>0}^{\mathcal{S}}$ satisfies $1 + M(p)\, U \le U$ componentwise.
