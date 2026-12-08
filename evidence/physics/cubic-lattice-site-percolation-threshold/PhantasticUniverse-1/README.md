# Certified Explicit Upper Bound Below $1/2$ for $p_c^{\mathrm{site}}(\mathbb{Z}^3)$

## Certified Enclosure

$$
\frac{1}{5} \;\le\; p_c^{\mathrm{site}}(\mathbb{Z}^3) \;\le\; 0.49999999999999999999999999999999999999999993 \;=\; \frac{1}{2} - 7 \times 10^{-44} \;<\; \frac{1}{2}.
$$

Campanino and Russo (1985) proved the strict inequality $p_c^{\mathrm{site}}(\mathbb{Z}^3) < 1/2$ without an explicit rational constant below $1/2$. Note that a stronger computer-assisted enclosure ($0.275908 \le p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 0.4427$) has been claimed in a recent submitted (un-refereed) preprint by Ashton (October 2026, Zenodo `10.5281/zenodo.23489793`), and Georgakopoulos and Panagiotis (2023) established the published lower bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 0.2522$. Here we present a self-contained, lightweight quantitative covering-map theorem and exact rational certificate proving $p_c^{\mathrm{site}}(\mathbb{Z}^3) \le \frac{1}{2} - 7 \times 10^{-44} < \frac{1}{2}$ by making the covering-map enhancement method of Martineau and Severo (2019) completely quantitative for site percolation on the linear covering map $\pi : \mathbb{Z}^3 \to \mathbf{T}$ onto the planar triangular lattice $\mathbf{T}$, verifying every geometric, combinatorial, exploration-semantics, and rational inequality in pure exact `fractions.Fraction` arithmetic (zero floating-point operations, `< 0.1 s`).

---

## 1. Lower Bound ($1/5$)

The simple cubic lattice $\mathbb{Z}^3$ is $6$-regular (`verify_geometry()` verifies all $6$ distinct nearest-neighbor steps). Every self-avoiding path of length $n \ge 1$ starting at the origin has at most $6 \cdot 5^{n-1}$ choices and requires $n + 1$ distinct vertices to be open. Hence
$$
\mathbb{P}_p(0 \text{ reaches graph distance } n) \le 6 \cdot 5^{n-1} p^{n+1},
$$
which tends to $0$ as $n \to \infty$ for all $p < 1/5$. Therefore $p_c^{\mathrm{site}}(\mathbb{Z}^3) \ge 1/5$.

---

## 2. Explicit Upper Bound Below $1/2$

### 2.1 Covering Map and Lift Pattern

Define the linear covering map $\pi : \mathbb{Z}^3 \to \mathbf{T}$ onto the triangular lattice $\mathbf{T} = (\mathbb{Z}^2, E_{\mathbf{T}})$ (with nearest-neighbor steps $\pm(1,0), \pm(0,1), \pm(1,1)$) by
$$
\pi(x_1, x_2, x_3) = (x_1 + x_3,\; x_2 + x_3).
$$
Its kernel is $\ker(\pi) = \mathbb{Z} \cdot y$ where $y = (1, 1, -1)$, and $\pi$ maps the $6$ nearest neighbors of any $x \in \mathbb{Z}^3$ bijectively onto the $6$ nearest neighbors of $\pi(x)$ in $\mathbf{T}$. By Kesten's theorem (Kesten 1982), $p_c^{\mathrm{site}}(\mathbf{T}) = 1/2$.

For any $u \in \mathbf{T}$ and $r \ge 0$, write $B_r(u)$ for the closed graph-distance ball of radius $r$ in $\mathbf{T}$ and $S_r(u) = B_r(u) \setminus B_{r-1}(u)$. Exhaustive verification in `run.py` confirms:
$$
|B_1(u)| = 7, \qquad |S_2(u)| = 12, \qquad |B_2(u)| = 19, \qquad |B_4(u)| = 61, \qquad |B_6(u)| = 127.
$$
For any $x \in \mathbb{Z}^3$ with $\pi(x) = u$, define the $14$-vertex lift pattern
$$
Z'(x) = \{x,\, x + y\} \cup N_{\mathbb{Z}^3}(x) \cup N_{\mathbb{Z}^3}(x + y).
$$
`run.py` verifies by breadth-first search and exhaustive enumeration that:
1. $Z'(x)$ is connected in $\mathbb{Z}^3$, has $|Z'(x)| = 14$ ($|Z'(x) \setminus \{x\}| = 13$), and satisfies $\pi(Z'(x)) = B_1(u)$.
2. For every $w \in S_2(u)$ (all $12$ vertices), the fiber $\pi^{-1}(w)$ contains at least $2$ distinct vertices adjacent to $Z'(x)$ and disjoint from $Z'(x)$.

### 2.2 Enhanced Site Percolation on $\mathbf{T}$ and Lifting Coupling (Proposition 1)

Fix parameters $p, s \in (0, 1)$, and let $(\omega, \alpha) \sim \mathrm{Ber}(p)^{\otimes V(\mathbf{T})} \otimes \mathrm{Ber}(s)^{\otimes V(\mathbf{T})}$ be independent Bernoulli site configurations on $\mathbf{T}$. For any vertex set $A \subseteq V(\mathbf{T})$, define the extensive $\omega$-reachability closure $R_\omega(A) = \bigcup_{n \ge 0} R_n$ by $R_0 = A$ and $R_{n+1} = R_n \cup (N_{\mathbf{T}}(R_n) \cap \omega)$ (so ordinary exploration may step from any previously reached vertex—even one reached via an enhancement with $\omega_w = 0$—to any adjacent $\omega$-open vertex). Define the enhanced cluster $\mathcal{C}_o(\omega, \alpha) = \bigcup_{K \ge 0} C_K$ as the least fixed point:
- $C_0 = \{o\}$ if $\omega_o = 1$, and $C_0 = \emptyset$ otherwise.
- **Step $2K+1$:** $C_{2K+1} = R_\omega(C_{2K})$.
- **Step $2K+2$:** $C_{2K+2} = C_{2K+1} \cup \bigcup \{ S_2(u) : u \in C_{2K+1},\; B_1(u) \subseteq \omega,\; \alpha_u = 1 \}$.

Let $M = |B_2(0)| = 19$ and choose an exact rational $\hat{p} \in (0, 1)$; set $\varepsilon = 1 - (1 - \hat{p})^{19}$ and $s_0 = \hat{p}^{25}$. Following Martineau and Severo (2019, Section 3 and Remark at end of Section 3), split every vertex $v$ of $\mathbb{Z}^3$ (and of $\mathbf{T}$) into $M = 19$ independent copies $(v, 1), \dots, (v, 19)$, each open with probability $\hat{p}(p) = 1 - (1 - p)^{1/19}$, so that $v$ is open iff at least one of its $19$ copies is open (exact marginal probability $p$).

We couple $(\omega, \alpha)$ on $\mathbf{T}$ with site percolation $\eta$ on $\mathbb{Z}^3$ at parameter $p \ge \varepsilon$ by alternating $p$-exploration (Step $2K+1$) and $s$-exploration (Step $2K+2$), maintaining the five invariants:
- **(A)** Every $p$-explored vertex $v \in \mathbf{T}$ has a unique $p$-explored lift $v' \in \pi^{-1}(v)$ (with all $19$ copies $p$-explored).
- **(B)** Every $p$-unexplored vertex $v \in \mathbf{T}$ has all lifts completely unexplored.
- **(C)** Every vertex in $C'_{\ell, n} \subset \mathbb{Z}^3$ is connected to $o' = (0, 0, 0)$ by an $\eta$-open path.
- **(D)** For each lift $v' \in \mathbb{Z}^3$ of $w = \pi(v')$, the number of $s$-explored copies of $v'$ is at most the number of $s$-explored vertices $u \in B_2(w)$. Crucially, immediately before an enhancement is tested at an $s$-unexplored center $u_0 \in B_2(w)$, at most $|B_2(w) \setminus \{u_0\}| = 18$ other centers can have consumed a copy of $v'$; hence at least $19 - 18 = 1$ completely unused copy of $v'$ strictly remains available.
- **(E)** $\pi(C'_{\ell, n}) = C_{\ell, n}$.

At Step $2K+1$, each $p$-unexplored neighbor $v \in \mathbf{T}$ of $C_{2K+1, n}$ is lifted to the unique neighbor $v'$ of some $u' \in C'_{2K+1, n} \cap \pi^{-1}(u)$ and coupled identically via $\eta_{(v', k)} = \omega_{(v, k)}$ for $k = 1, \dots, 19$. When Step $2K+1$ finishes, every vertex of $B_1(u)$ and every neighbor of $B_1(u)$—that is, every vertex of $B_2(u)$—is already $p$-explored for any $u \in C_{2K+1}$ with $B_1(u) \subseteq \omega$.

At Step $2K+2$, for each $s$-unexplored $u \in C_{2K+1}$ with $B_1(u) \subseteq \omega$, pick $x \in C'_{2K+1} \cap \pi^{-1}(u)$. Every $p$-explored vertex in $Z'(x)$ projects into $B_1(u)$ and is therefore already $\eta$-open. For each $p$-unexplored vertex in $Z'(x) \setminus \{x\}$ (at most $13$ vertices), invariant (D) with $M = 19$ guarantees an unexplored copy, which we $s$-explore independently with probability $\hat{p}(p) \ge \hat{p}$. If all are open, then for each of the $12$ vertices $w \in S_2(u)$, at least $2$ distinct lifts of $w$ are adjacent to $Z'(x)$, and by invariant (A) at most $1$ lift of $w$ is $p$-explored; hence at least $1$ lift $w' \in \pi^{-1}(w)$ is $p$-unexplored and has an unexplored copy by (D). Because the $12$ fibers $\pi^{-1}(w)$ ($w \in S_2(u)$) are pairwise disjoint and disjoint from $\pi^{-1}(B_1(u))$, at most $13 + 12 = 25$ fresh independent copies are $s$-explored. Thus the conditional success probability satisfies $q \ge \hat{p}(p)^{25} \ge \hat{p}^{25} = s_0$. Thinning by an independent coin of probability $s_0 / q \le 1$ defines $\alpha_u \sim \mathrm{Ber}(s_0)$ independent of $(\omega, \text{history})$, proving
$$
\theta_{\mathbb{Z}^3}^{\mathrm{site}}(p) \;\ge\; \theta_{\mathbf{T}}^{p, s_0} \qquad \text{for all } p \in [\varepsilon, 1].
$$

### 2.3 Explicit Differential Inequality (Proposition 2)

For $L \ge 6$, let $\mathcal{E}_L = \{ \mathcal{C}_o(\omega, \alpha) \cap S_L(o) \neq \emptyset \}$ and $\theta_L(p, s) = \mathbb{P}_{p, s}(\mathcal{E}_L)$. Since $\mathcal{E}_L$ is increasing and depends only on $\omega|_{B_L(o)}$ and $\alpha|_{B_{L-1}(o)}$, the Margulis–Russo formula gives
$$
\frac{\partial \theta_L}{\partial p} = \sum_{v \in B_L(o)} \mathbb{P}_{p, s}(\mathrm{Piv}_p(v)), \qquad
\frac{\partial \theta_L}{\partial s} = \sum_{z \in B_{L-1}(o)} \mathbb{P}_{p, s}(\mathrm{Piv}_s(z)).
$$

Fix $v \in B_L(o)$ and $(\omega, \alpha) \in \mathrm{Piv}_p(v)$. Starting from $(\omega \cup \{v\}, \alpha) \in \mathcal{E}_L$, remove vertices of $\alpha \cap B_6(v)$ one by one in a fixed deterministic order:
- **Case 0:** Removing some $z \in B_6(v)$ causes $\mathcal{E}_L$ to fail for the first time. Then $z$ is $s$-pivotal in $(\omega', \alpha')$ where $\omega' = \omega \cup \{v\}$ and $\alpha'$ agrees with $\alpha$ outside a deterministic prefix $P(v, z) \subseteq B_6(v)$ on which $\alpha' \equiv 0$. Since $|P(v, z)| \le |B_6(v)| = 127$ and $\omega'_v = 1$,
  $$
  \mathbb{P}_{p, s}(A_0(v, z)) \;\le\; \frac{1}{p (1 - s)^{127}}\, \mathbb{P}_{p, s}(\mathrm{Piv}_s(z)).
  $$
- **Case 1:** All of $\alpha \cap B_6(v)$ is cleared to $\alpha' = \alpha \setminus B_6(v)$ while keeping $(\omega \cup \{v\}, \alpha') \in \mathcal{E}_L$, so $v$ remains $p$-pivotal in $(\omega, \alpha')$. Choose $z_0 \in B_2(v) \cap B_{L-2}(o)$ as follows:
  - If $d_{\mathbf{T}}(o, v) \le L - 2$, set $z_0 = v$.
  - If $d_{\mathbf{T}}(o, v) = L - 1$, let $z_0 \in S_{L-2}(o)$ be a fixed neighbor of $v$.
  - If $d_{\mathbf{T}}(o, v) = L$, since $\alpha' \cap B_6(v) = \emptyset$, no $\alpha'$-enhancement can touch $B_2(v)$; hence $v$ has a neighbor $x \in S_{L-1}(o) \cap \mathcal{C}_o(\omega \setminus \{v\}, \alpha')$. Take the first such $x$ and a fixed neighbor $z_0 \in S_{L-2}(o)$ of $x$ (so $x \in B_1(z_0) \subset B_{L-1}(o)$ and $v \in S_2(z_0)$).

  In all cases, `run.py` verifies that $B_4(z_0) \subseteq B_6(v)$, so no $\alpha'$-enhancement can read a modified site in $D := B_2(z_0)$ or deposit a reached vertex inside $D$. Set $\tilde{\omega} = \omega \setminus D$; since $v \in D$, $(\tilde{\omega}, \alpha') \notin \mathcal{E}_L$.
  - If $o \in B_1(z_0)$, set $\omega' = \tilde{\omega} \cup B_1(z_0)$ ($7$ open, $12$ closed in $D$).
  - If $o \in S_2(z_0)$ (note $v \neq o$, as $v = o$ falls in the previous case), set $\omega' = \tilde{\omega} \cup B_1(z_0) \cup \{o\}$ ($8$ open, $11$ closed in $D$).
  - If $o \notin D$, consider a minimal finite exploration derivation reaching $S_L(o)$ in $(\omega \cup \{v\}, \alpha')$ (or reaching the predecessor $x \in S_{L-1}(o)$ in $(\omega \setminus \{v\}, \alpha')$ when $v \in S_L(o)$). Because all enhancements intersecting $D$ are disabled in $\alpha'$, the first entry of this derivation into $D$ must occur by ordinary exploration onto a shell vertex $w_2 \in S_2(z_0)$ that is $\omega$-open, distinct from $v$, not in $S_L(o)$, and reachable in $(\tilde{\omega} \cup \{w_2\}, \alpha')$ without previously entering $D$. Set $\omega' = \tilde{\omega} \cup B_1(z_0) \cup \{w_2\}$ ($8$ open, $11$ closed in $D$).

  In all three subcases, under the extensive reachability semantics $C_{2K+1} = R_\omega(C_{2K})$:
  1. **Negative configuration $(\omega', \alpha') \notin \mathcal{E}_L$:** With $\alpha'_{z_0} = 0$, every vertex of $S_2(z_0)$ except possibly $w_2$ (or $o$) is closed in $\omega'$, $B_1(z_0) \subset B_{L-1}(o)$, and no surviving $\alpha'$-enhancement touches $D$. Thus the newly opened $B_1(z_0)$ cannot create any new reachability outside $D$, so $(\omega', \alpha')$ cannot reach $S_L(o)$.
  2. **Positive configuration $(\omega', \alpha' \cup \{z_0\}) \in \mathcal{E}_L$:** Flipping $\alpha'_{z_0}$ to $1$ activates the enhancement at $z_0$ (since $z_0 \in B_1(z_0)$ is reached from $o$ or $w_2$ and $B_1(z_0) \subseteq \omega'$), depositing all of $S_2(z_0)$—hence all of $D$—into the reached set. Replaying the original derivation of $(\omega \cup \{v\}, \alpha')$ then succeeds step-by-step: every arrival inside $D$ is already satisfied, ordinary $\omega$-open arrivals outside $D$ are unchanged (via $R_{\omega'}$ stepping directly from enhancement-reached vertices of $S_2(z_0)$ to adjacent $\omega'$-open exterior vertices), and every surviving $\alpha'$-enhancement has support disjoint from $D$. Thus $z_0$ is $s$-pivotal in $(\omega', \alpha')$.

  Conditioning on all variables outside $D$ (for $\omega$) and $B_6(v)$ (for $\alpha$), every exterior configuration admitting a witness to $A_1(v, z_0)$ admits at least one replacement pattern in $D \times B_6(v)$ of probability $\ge m(p)(1-s)^{127}$ producing $\mathrm{Piv}_s(z_0)$, where $m(p) = \min\big(p^7 (1 - p)^{12},\; p^8 (1 - p)^{11}\big)$. Hence
  $$
  \mathbb{P}_{p, s}(A_1(v, z_0)) \;\le\; \frac{1}{m(p) (1 - s)^{127}}\, \mathbb{P}_{p, s}(\mathrm{Piv}_s(z_0)).
  $$

Summing over all $v \in B_L(o)$ (each $z_0$ has $|B_2(z_0)| = 19$ vertices $v \in B_2(z_0)$, and each $z$ has $|B_6(z)| = 127$ vertices $v \in B_6(z)$) yields, for all $L \ge 6$,
$$
\frac{\partial \theta_L}{\partial s} \;\ge\; c(p, s)\, \frac{\partial \theta_L}{\partial p}, \qquad
c(p, s) = \frac{(1 - s)^{127}}{\dfrac{19}{m(p)} + \dfrac{127}{p}}.
$$

### 2.4 Exact Rational Integration

Take $\hat{p} = 358239 / 10^7$, $\varepsilon = 1 - (1 - \hat{p})^{19} \approx 0.4999989944$, $\delta = 10^{-55}$, and $p_{\max} = 1/2 + \delta > p_c^{\mathrm{site}}(\mathbf{T})$. On $[\varepsilon, p_{\max}]$, since $8/19 < \varepsilon < 1/2 < p_{\max} < 1$, both $p^7(1-p)^{12}$ and $p^8(1-p)^{11}$ are strictly decreasing, so $m(p) \ge m(p_{\max}) = p_{\max}^7 (1 - p_{\max})^{12}$. Hence $c(p, s) \ge c_{\min}$ uniformly on $[\varepsilon, p_{\max}] \times [0, s_0]$, where
$$
c_{\min} = \frac{(1 - s_0)^{127}}{\dfrac{19}{p_{\max}^7 (1 - p_{\max})^{12}} + \dfrac{127}{\varepsilon}}.
$$
Along the line segment $(p(t), s(t)) = (p_{\max} - c_{\min} t,\; t)$ for $t \in [0, s_0]$, we have $\frac{d}{dt}\theta_L(p(t), s(t)) \ge 0$ for every $L \ge 6$. Letting $L \to \infty$ gives
$$
\theta_{\mathbf{T}}^{b_{\mathrm{exact}},\, s_0} \;\ge\; \theta_{\mathbf{T}}^{\mathrm{site}}(p_{\max}) \;>\; 0, \qquad b_{\mathrm{exact}} = p_{\max} - c_{\min} s_0.
$$
`run.py` verifies in exact `fractions.Fraction` arithmetic that $\varepsilon \le b_{\mathrm{exact}} \le 0.49999999999999999999999999999999999999999993 < 1/2$, whence Proposition 1 yields $\theta_{\mathbb{Z}^3}^{\mathrm{site}}(b_{\mathrm{exact}}) \ge \theta_{\mathbf{T}}^{b_{\mathrm{exact}}, s_0} > 0$, certifying $p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 0.49999999999999999999999999999999999999999993$.

---

## 3. Verification and Error Analysis

- **Exactness:** Every arithmetic operation in `run.py` uses Python's arbitrary-precision `int` and `fractions.Fraction` types (zero `float` or `mpmath` rounding).
- **Fail-closed guards:** All geometric, combinatorial, monotonicity, and enclosure invariants are checked with explicit `require(...)` checks raising `RuntimeError` (zero `assert` statements, safe under `python3 -O`).
- **Runtime:** `< 0.1 s` on 1 core, `< 20 MB` peak RSS, Python standard library only, no network access.

---

## References

1. M. Campanino and L. Russo (1985), *An upper bound on the critical percolation probability for the three-dimensional cubic lattice*, Ann. Probab. **13**(2), 478–491. DOI: `10.1214/aop/1176993004`.
2. H. Kesten (1982), *Percolation Theory for Mathematicians*, Birkhäuser, Boston.
3. M. Aizenman and G. Grimmett (1991), *Strict monotonicity for critical points in percolation and ferromagnetic models*, J. Stat. Phys. **63**(5–6), 817–835. DOI: `10.1007/BF01029985`.
4. S. Martineau and F. Severo (2019), *Strict monotonicity of percolation thresholds under covering maps*, Ann. Probab. **47**(6), 4116–4136. DOI: `10.1214/19-AOP1355` (arXiv:1803.09686).
5. A. Georgakopoulos and C. Panagiotis (2023), *On the exponential growth rates of lattice animals and interfaces*, Combin. Probab. Comput. **32**, 912–955. DOI: `10.1017/S0963548323000214` (arXiv:2107.06272).
6. P. A. Gomes, A. Pereira, and R. Sanchis (2026), *Upper bounds for critical probabilities in Bernoulli percolation models*, J. Appl. Probab. DOI: `10.1017/jpr.2025.10041` (arXiv:2106.10388).
7. C. Ashton (2026), *Explicit rigorous bounds for the site percolation threshold of the simple cubic lattice*, submitted preprint and certificate archive, Zenodo `10.5281/zenodo.23489793` (claiming $0.275908 \le p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 0.4427$).

*AI-assistance disclosure: The quantitative specialization, exact rational certification script, and documentation were developed with AI assistance (Antigravity/Gemini) and audited with AI review (ChatGPT/OpenAI, which identified and verified the extensive site-reachability closure repair and deterministic 7-site pivotal-site regression check).*
