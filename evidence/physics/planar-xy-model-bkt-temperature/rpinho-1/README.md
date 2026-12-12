# Certified Enclosure for the BKT Critical Temperature of the 2D XY Model

## Claimed Result

We certify that the Berezinskii–Kosterlitz–Thouless (BKT) critical temperature $T_c = 1/\beta_c$ of the classical nearest-neighbour XY (plane rotator) model on $\mathbb{Z}^2$ with Hamiltonian $-\sum_{\langle xy\rangle}\sigma_x\cdot\sigma_y$ satisfies

$$T_c \in [0.310796899,\; 1.134592658] \qquad (\text{equivalently } \beta_c \in [0.881373587,\; 3.217535317]).$$

This provides the first explicit, machine-checked positive lower bound $T_c \ge 0.310796899$ (i.e. an explicit inverse temperature $\beta_0 = 3.217535317$ beyond which correlations do not decay exponentially), improving on the trivial lower bound $0$ and also improving by $27.9\%$ over the equal-split bound $T_c \ge 0.2429288$ implicit in the symmetric construction of van Engelenburg and Lis (2023). On the upper side, we certify the Aizenman–Simon bound $T_c \le 1/\ln(1+\sqrt{2}) \le 1.134592658$ in exact rational arithmetic.

All numerical inequalities in `run.py` are checked strictly in exact rational arithmetic (`fractions.Fraction`, pure Python 3.12 standard library, zero floating-point trust).

---

## Proof of the Lower Bound $T_c \ge 0.310796899$ ($\beta_c \le 3.217535317$)

### 1. Hamiltonian convention and definitions

For a finite graph $G = (V, E)$ with nonnegative edge couplings $J = (J_e)_{e \in E}$, the XY Gibbs measure with free boundary conditions is
$$d\mu_{G,J}(\sigma) \propto \exp\!\left(\sum_{e=\{u,v\}\in E} J_e\,\sigma_u\cdot\sigma_v\right)\prod_{v\in V} d\sigma_v,$$
where $\sigma_v = (\cos\phi_v, \sin\phi_v) \in S^1$ and $\sigma_u \cdot \sigma_v = \cos(\phi_u - \phi_v) = \tfrac12(\sigma_u\bar\sigma_v + \bar\sigma_u\sigma_v)$ in complex notation. On $\mathbb{Z}^2$ with uniform couplings $J_e \equiv \beta$, this matches the problem statement and van Engelenburg–Lis (2023, Eq. (1)) identically, with no factor-of-2 discrepancy.

### 2. Asymmetric triangulation reduction and Ginibre monotonicity

Fix any decomposition $\beta = J_1 + J_2$ with $J_1, J_2 > 0$. We follow the graph modification of van Engelenburg and Lis (*Commun. Math. Phys.* 399, 85–104, 2023; arXiv:2110.09465, Section 5, Fig. 1), generalising their equal split $J_1 = J_2 = \beta/2$ to an optimised asymmetric split $(J_1, J_2)$:

1. **Edge splitting (exact identity).** Every horizontal edge of $\mathbb{Z}^2$ is the bottom edge of a unique unit square, and every vertical edge is the left edge of a unique unit square. Replace every edge of $\mathbb{Z}^2$ (coupling $\beta = J_1 + J_2$) by two parallel edges of couplings $J_1$ and $J_2$. Because $(J_1 + J_2)\cos(\phi_u - \phi_v) = J_1\cos(\phi_u - \phi_v) + J_2\cos(\phi_u - \phi_v)$, the spin distribution is unchanged.
2. **Vertex duplication (exact identity).** For each unit square $S = [i,i+1]\times[j,j+1]$, duplicate its bottom-left vertex $v_{i,j}$ into two vertices $v_{i,j}$ and $u_{i,j}$ joined by a temporary edge $e_{i,j}$ of coupling $+\infty$. Attach the two parallel $J_2$-edges of $S$'s bottom and left sides to $u_{i,j}$ (connecting $u_{i,j}$ to $v_{i+1,j}$ and $v_{i,j+1}$), while keeping all $J_1$-edges incident to $v_{i,j}$. At coupling $+\infty$, $\sigma_{u_{i,j}} = \sigma_{v_{i,j}}$ almost surely, so the spin distribution on $\mathbb{Z}^2$ is unchanged.
3. **Edge deletion via Ginibre's inequality.** Set the coupling on every temporary edge $e_{i,j}$ from $+\infty$ to $0$ (deleting $e_{i,j}$). By Ginibre's inequality (Ginibre 1970; van Engelenburg–Lis Lemma 11), $\langle\sigma_a\cdot\sigma_b\rangle$ is nondecreasing in every edge coupling, hence for all $a, b \in \mathbb{Z}^2$:
   $$\langle \sigma_a \cdot \sigma_b \rangle_{\mathbb{Z}^2, \beta} \ge \langle \sigma_a \cdot \sigma_b \rangle_{\Gamma', (J_1, J_2)},$$
   where $\Gamma'$ is the $\mathbb{Z}^2$-periodic planar graph consisting of the square lattice with coupling $J_1$ on all original edges, together with a 2-edge diagonal path $v_{i+1,j} - u_{i,j} - v_{i,j+1}$ of coupling $J_2$ on each of the two edges inside every unit square.

### 3. Dual height function on a trivalent graph and Lammers' delocalisation theorem

Integrating out each degree-2 midpoint vertex $u_{i,j}$ of $\Gamma'$ replaces the 2-edge diagonal path by a single effective diagonal edge with Fourier weight
$$\int_0^{2\pi}\frac{d\phi}{2\pi}\,e^{J_2\cos(\phi_a-\phi)+J_2\cos(\phi-\phi_b)} = \sum_{k\in\mathbb{Z}} I_k(J_2)^2 e^{ik(\phi_a-\phi_b)}.$$
Equivalently, collapsing the parallel dual edges across each degree-2 vertex turns the dual graph of $\Gamma'$ into a $\mathbb{Z}^2$-periodic **trivalent** (maximum degree 3) planar graph $(\Gamma'')^\dagger$, whose integer-valued dual height function $h$ has edge-dependent symmetric nearest-neighbour potentials:
$$\mathcal{V}'_e(k) = \begin{cases} -\log\dfrac{I_{|k|}(J_1)}{I_0(J_1)} & \text{if } e \text{ crosses a nondiagonal (original square) edge,} \\[10pt] -2\log\dfrac{I_{|k|}(J_2)}{I_0(J_2)} & \text{if } e \text{ crosses a diagonal 2-edge path.} \end{cases}$$

Every potential $\mathcal{V}'_e$ is convex in $k \in \mathbb{Z}$ by Turán's inequality $I_k(x)^2 > I_{k-1}(x)I_{k+1}(x)$ for all $k \ge 1, x > 0$. By **Lammers (2022)** (*Probab. Theory Relat. Fields* 182, 531–550; arXiv:2012.09687, Theorem 2.1 and the subsequent remark on shift-invariant edge-dependent potentials), on a shift-invariant planar graph of maximum degree 3, if every edge potential $\mathcal{V}'_e$ is an *excited potential*—i.e., $\mathcal{V}'_e(\pm 1) \le \mathcal{V}'_e(0) + \log 2$—then there are **no shift-invariant Gibbs measures** for $\mathcal{V}'$.

For our asymmetric split $(J_1, J_2)$, the excited-potential condition holds on every edge simultaneously if and only if:
$$\frac{I_1(J_1)}{I_0(J_1)} \ge \frac{1}{2} \qquad\text{and}\qquad \left(\frac{I_1(J_2)}{I_0(J_2)}\right)^2 \ge \frac{1}{2}.$$

### 4. From delocalisation to non-exponential decay on $\mathbb{Z}^2$

Every step of van Engelenburg and Lis (2023, Sections 2–4) applies verbatim to bounded nonhomogeneous couplings $J_e \in \{J_1, J_2\}$ (as noted in their Section 1):
- **Absolute-value-FKG (Proposition 3 / Lemma 4):** subdividing each edge of coupling $J_e$ into $s_e = \lceil J_e \rceil$ edges in series of coupling $J_e/s_e \le 1$ preserves the height marginal by the Bessel convolution identity $\sum_m I_{k-m}(a)I_{m-l}(b)=I_{k-l}(a+b)$ and satisfies the edge-by-edge Lammers–Ott criterion.
- **Dichotomy (Theorem 2):** absence of shift-invariant Gibbs measures implies $\sup_n \mathbb{E}_{B_n}[|h(0)|] = \infty$.
- **Loop representation and cut-sum bound (Proposition 8 / Corollary 9):** the single-switching lemma, Ginibre square bound, and uniform moment bounds (Lemmas 10, 12, 13, replacing $\beta$ by $\max(J_1, J_2)$) yield $\chi^\varepsilon_{\Gamma',(J_1,J_2)}(L) = \sum_{a\in L_+, b\in L_-}\langle\sigma_a\cdot\sigma_b\rangle_{\Gamma',(J_1,J_2)}^{2-\varepsilon} = \infty$ for every straight cut $L$ through $0$ and every $\varepsilon > 0$.
- By the Ginibre inequality $\langle\sigma_a\cdot\sigma_b\rangle_{\mathbb{Z}^2,\beta} \ge \langle\sigma_a\cdot\sigma_b\rangle_{\Gamma',(J_1,J_2)}$, we obtain $\chi^\varepsilon_{\mathbb{Z}^2,\beta}(L) = \infty$, which rules out exponential decay of $\langle\sigma_0\cdot\sigma_x\rangle_{\mathbb{Z}^2,\beta}$.

Hence $\beta_c \le J_1 + J_2$, i.e. $T_c = 1/\beta_c \ge (J_1 + J_2)^{-1}$.

### 5. Exact rational certification of the Bessel ratios

For $k \in \{0, 1\}$ and $x \in \mathbb{Q}_{>0}$,
$$I_k(x) = \sum_{m=0}^{\infty} t_m, \qquad t_m = \frac{(x/2)^{2m+k}}{m!(m+k)!} > 0.$$
Truncating at $m = N-1$ gives an exact lower bound $I_k^{\mathrm{lo}}(x) = \sum_{m=0}^{N-1} t_m < I_k(x)$. For all $m \ge N$, $t_{m+1}/t_m = (x/2)^2 / ((m+1)(m+k+1)) \le r := (x/2)^2 / ((N+1)(N+k+1)) < 1$, so by geometric-series comparison $I_k^{\mathrm{hi}}(x) = I_k^{\mathrm{lo}}(x) + t_N/(1-r) > I_k(x)$.

Evaluating in `fractions.Fraction` with $N = 35$ at
$$J_1 = \frac{1159319921}{10^9} = 1.159319921, \qquad J_2 = \frac{2058215396}{10^9} = 2.058215396,$$
`run.py` certifies:
$$2\,I_1^{\mathrm{lo}}(J_1) \ge I_0^{\mathrm{hi}}(J_1) \qquad\text{and}\qquad 2\bigl(I_1^{\mathrm{lo}}(J_2)\bigr)^2 \ge \bigl(I_0^{\mathrm{hi}}(J_2)\bigr)^2.$$
Therefore $\beta_c \le J_1 + J_2 = 3.217535317$, giving
$$T_c \ge \frac{10^9}{3217535317} > 0.310796899.$$

---

## Proof of the Upper Bound $T_c \le 1.134592658$ ($\beta_c \ge \ln(1+\sqrt{2})$)

By **Aizenman and Simon** (*Phys. Lett. A* 76, 281–282, 1980), adding the ferromagnetic single-site perturbation $+h\sum_x\cos(4\phi_x)$ ($h \to \infty$) increases $\langle\sigma_0\cdot\sigma_x\rangle_\beta$ by Ginibre's inequality and maps the model to the 4-state clock model, which decouples into two independent Ising models at inverse temperature $\beta/2$. Thus $\langle\sigma_0\cdot\sigma_x\rangle^{\mathrm{XY}}_\beta \le \langle\sigma_0\sigma_x\rangle^{\mathrm{Ising}}_{\beta/2}$. Since the 2D Ising model exhibits exponential decay for all $\beta_I < \beta_c^{\mathrm{Ising}} = \tfrac12\ln(1+\sqrt{2})$, we have $\beta_c \ge \ln(1+\sqrt{2})$ and $T_c \le 1/\ln(1+\sqrt{2})$.

To certify the numerical upper bound in exact rational arithmetic, observe that for $u = \sqrt{2} - 1 \in (0, 1)$, $(1+u)/(1-u) = 1 + \sqrt{2}$, so
$$\ln(1 + \sqrt{2}) = 2\sum_{k=0}^{\infty}\frac{u^{2k+1}}{2k+1}.$$
Every term is strictly positive and increasing in $u > 0$. Taking $s_{\mathrm{lo}} = 1414213562373095 / 10^{15}$ (verified in exact rational arithmetic to satisfy $s_{\mathrm{lo}}^2 \le 2$), we set $u_{\mathrm{lo}} = s_{\mathrm{lo}} - 1 \le \sqrt{2} - 1$ and sum the first $M = 25$ terms in `fractions.Fraction` to obtain $L_{\mathrm{lo}} < \ln(1+\sqrt{2})$ and
$$T_c < \frac{1}{L_{\mathrm{lo}}} \le 1.134592658.$$

---

## References

- M. Aizenman and B. Simon, *A comparison of plane rotor and Ising models*, Phys. Lett. A 76 (1980), 281–282.
- J. Ginibre, *General formulation of Griffiths' inequalities*, Commun. Math. Phys. 16 (1970), 310–328.
- P. Lammers, *Height function delocalisation on cubic planar graphs*, Probab. Theory Relat. Fields 182 (2022), 531–550; arXiv:2012.09687.
- D. van Engelenburg and M. Lis, *An elementary proof of phase transition in the planar XY model*, Commun. Math. Phys. 399 (2023), 85–104; arXiv:2110.09465.
