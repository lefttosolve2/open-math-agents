# Certified Upper Bound on the Haldane Gap of the Spin-2 Heisenberg Antiferromagnetic Chain

## Result

We prove that the thermodynamic spectral gap
$$\Delta = \liminf_{L \to \infty,\; L\text{ even}} \bigl(E_1(L) - E_0(L)\bigr)$$
of the periodic spin-2 Heisenberg antiferromagnetic chain
$$H_L = \sum_{i=1}^{L} \mathbf{S}_i \cdot \mathbf{S}_{i+1} \qquad (\mathbf{S}_i^2 = S(S+1) = 6,\; J = 1,\; \mathbf{S}_{L+1} \equiv \mathbf{S}_1)$$
satisfies the rigorous enclosure
$$\Delta \in \left[0,\; 0.343323181150659\right].$$

The lower endpoint is zero. The upper bound follows from the seven-site witness and rounded error bounds below.

---

This refinement adapts [the verifier by laurilehtinen in PR 241030](https://github.com/lefttosolve2/open-math-agents/pull/241030) at commit 90fb0254473d40b12aeb990c3d8640fdb2d1e90e (Apache-2.0). It keeps the MPS, polynomial and local operators. Each spin and reflection block proposes a rational threshold from its approximate lowest eigenvalue. The existing Cholesky residual proof accepts or rejects the proposal. An unsuccessful proposal uses the previously checked lower threshold. The minimum of all accepted thresholds bounds the full spectrum. Official sandbox job 858 reproduced the enclosure in 93 seconds.

## Analytic Reduction to a Finite Computation

### 1. Bijl-Feynman Variational Excitation at Momentum $\pi$

Fix any even ring size $L = 2N \ge 2$. Because $\mathbb{Z}/L\mathbb{Z}$ is bipartite with equal sublattices, Lieb and Mattis (1962, Theorem 2) prove that the ground state $|\Omega_L\rangle$ of $H_L$ is **unique** and is a global $SU(2)$ singlet ($S_{\mathrm{tot}} = 0$). By uniqueness, $|\Omega_L\rangle$ is also invariant under lattice translations and spatial site reflections.

Consider the staggered $z$-spin trial operator
$$O_L = \sum_{j=0}^{L-1} (-1)^j S_j^z.$$
Under global spin rotation $e^{i\pi S_{\mathrm{tot}}^y}$, we have $e^{i\pi S_{\mathrm{tot}}^y} |\Omega_L\rangle = |\Omega_L\rangle$ while $e^{i\pi S_{\mathrm{tot}}^y} O_L e^{-i\pi S_{\mathrm{tot}}^y} = -O_L$, hence $\langle \Omega_L | O_L | \Omega_L \rangle = 0$ and $O_L |\Omega_L\rangle \perp |\Omega_L\rangle$. Let $e_0(L) := E_0(L)/L$ and define the staggered two-point correlators
$$c_r^{(L)} := (-1)^r \langle \Omega_L | S_0^z S_r^z | \Omega_L \rangle \qquad (r = 0, 1, \dots, L-1),$$
with staggered structure factor
$$S_z^{(L)}(\pi) := \frac{1}{L} \langle \Omega_L | O_L^2 | \Omega_L \rangle = \sum_{r=0}^{L-1} c_r^{(L)}.$$
By $SU(2)$ invariance, $c_0^{(L)} = \langle (S_0^z)^2 \rangle = \frac{1}{3}\langle \mathbf{S}_0^2 \rangle = 2$ and $c_1^{(L)} = -\langle S_0^z S_1^z \rangle = -\frac{1}{3} e_0(L)$. By the Marshall sign rule (Section 2 below), $c_r^{(L)} \ge 0$ for all $r$, so $S_z^{(L)}(\pi) \ge c_0^{(L)} = 2 > 0$ and $O_L |\Omega_L\rangle \neq 0$.

By the variational principle on the orthogonal complement of $|\Omega_L\rangle$ and the double-commutator identity for a Hermitian operator $O_L$ and eigenstate $H_L |\Omega_L\rangle = E_0(L) |\Omega_L\rangle$:
$$\Delta(L) \le \frac{\langle \Omega_L | O_L (H_L - E_0(L)) O_L | \Omega_L \rangle}{\langle \Omega_L | O_L^2 | \Omega_L \rangle} = \frac{\frac{1}{2}\langle \Omega_L | [O_L, [H_L, O_L]] | \Omega_L \rangle}{L \cdot S_z^{(L)}(\pi)}.$$
Evaluating the double commutator bond by bond using $[S_j^z - S_{j+1}^z, \mathbf{S}_j \cdot \mathbf{S}_{j+1}] = S_j^+ S_{j+1}^- - S_j^- S_{j+1}^+$ and $[S_j^z - S_{j+1}^z, S_j^+ S_{j+1}^- - S_j^- S_{j+1}^+] = 4(S_j^x S_{j+1}^x + S_j^y S_{j+1}^y)$ gives
$$\frac{1}{2}[O_L, [H_L, O_L]] = -\frac{1}{2}[O_L, [O_L, H_L]] = -2 \sum_{j=0}^{L-1} (S_j^x S_{j+1}^x + S_j^y S_{j+1}^y).$$
Taking the expectation in the $SU(2)$-singlet $|\Omega_L\rangle$ (where $\langle S_j^x S_{j+1}^x \rangle = \langle S_j^y S_{j+1}^y \rangle = \frac{1}{3} e_0(L)$) yields the exact finite-ring Bijl-Feynman bound:
$$\Delta(L) \le \frac{-\frac{4}{3} e_0(L)}{S_z^{(L)}(\pi)} \qquad (\forall\text{ even } L \ge 2).$$

### 2. Marshall Positivity and Dyson-Lieb-Simon Bond-Reflection Positivity

1. **Marshall positivity ($c_r^{(L)} \ge 0$):** Conjugating $H_L$ by $V_L = \prod_{j\text{ odd}} e^{i\pi S_j^z}$ yields
   $$V_L H_L V_L^\dagger = \sum_{j=0}^{L-1} \left(S_j^z S_{j+1}^z - \frac{1}{2}(S_j^+ S_{j+1}^- + S_j^- S_{j+1}^+)\right),$$
   which has all off-diagonal matrix elements $\le 0$ and is irreducible on the $S_{\mathrm{tot}}^z = 0$ sector. By Perron-Frobenius, $|\tilde{\Omega}_L\rangle = V_L |\Omega_L\rangle$ has strictly positive entries in the standard $S^z$ basis. Since $V_L S_0^+ S_r^- V_L^\dagger = (-1)^r S_0^+ S_r^-$ has nonnegative matrix elements in the $S^z$ basis and $SU(2)$ invariance gives $\langle S_0^z S_r^z \rangle = \frac{1}{2} \langle S_0^+ S_r^- \rangle$, we have
   $$c_r^{(L)} = \frac{1}{2}\langle \tilde{\Omega}_L | S_0^+ S_r^- | \tilde{\Omega}_L \rangle \ge 0 \qquad (\forall\text{ even } L,\; \forall r).$$
   Moreover, $\|S_j^z\|_{\mathrm{op}} = 2$ implies $0 \le c_r^{(L)} \le 4$.

2. **Bond-reflection positivity (Hankel PSD):** Split the even ring $\mathbb{Z}/2N\mathbb{Z}$ across the antipodal bonds $(N-1, N)$ and $(2N-1, 0)$ into $\Lambda_- = \{0,\dots,N-1\}$ and $\Lambda_+ = \{N,\dots,2N-1\}$, with bond reflection $\theta(j) = (2N - 1 - j) \bmod 2N$ and anti-linear reflection $\vartheta(A) = \overline{\theta(A)}$. Rotating every odd site by $U_L = \prod_{j\text{ odd}} e^{i\pi S_j^y}$ (which sends $S^x \mapsto -S^x$, $S^y \mapsto S^y$, $S^z \mapsto -S^z$) yields
   $$H_L^{\mathrm{rot}} = U_L H_L U_L^\dagger = \sum_{j=0}^{2N-1} (-S_j^x S_{j+1}^x + S_j^y S_{j+1}^y - S_j^z S_{j+1}^z) = H_- + \vartheta(H_-) - \sum_{\alpha} C_\alpha \otimes \vartheta(C_\alpha),$$
   where all cross-bond terms across both antipodal cuts carry strictly negative signs (Dyson, Lieb, and Simon 1978, Theorem 2.1). By Lie-Trotter expansion of $e^{-\beta H_L^{\mathrm{rot}}}$, every operator $A$ supported on $\Lambda_+$ satisfies $\operatorname{Tr}(e^{-\beta H_L^{\mathrm{rot}}} \vartheta(A) A) \ge 0$. Taking $\beta \to \infty$ (using uniqueness of $|\Omega_L\rangle$) gives $\langle \Omega_L^{\mathrm{rot}} | \vartheta(A) A | \Omega_L^{\mathrm{rot}} \rangle \ge 0$. Choosing $A = \sum_{j=0}^{N-1} \xi_j S_{N+j}^z$ ($\xi \in \mathbb{R}^N$) and unrotating by $U_L^\dagger S_k^z U_L = (-1)^k S_k^z$ yields
   $$\sum_{a,b=0}^{N-1} \xi_a \xi_b\, c_{a+b+1}^{(L)} \ge 0,$$
   so the finite Hankel matrix $[c_{a+b+1}^{(L)}]_{0 \le a,b \le N-1}$ is positive semidefinite for every even $L = 2N$.

### 3. Thermodynamic Limit, Hamburger Measure, and Exact Polynomial SOS Lower Bound

By compactness of the $W = 7$-site density matrix space $\mathcal{D}((\mathbb{C}^5)^{\otimes 7})$ and sequential compactness of $[0, 4]^{\mathbb{N}}$, there exists an infinite subsequence of even rings $L_k = 2N_k \to \infty$ such that the 7-site reduced density matrices converge ($\rho_7^{(L_k)} \to \rho_7$) and every correlator converges ($c_r^{(L_k)} \to c_r \in [0, 4]$ for all $r \ge 1$). In the limit:

- $\rho_7 \succeq 0$, $\operatorname{Tr}(\rho_7) = 1$, and $\rho_7$ is $SU(2)$-invariant, reflection-invariant, and locally translation-invariant ($\operatorname{Tr}(\rho_7(\mathrm{shift}(O) - O)) = 0$ for every operator $O$ supported on a proper sub-window of $\{0,\dots,6\}$).
- $e_0 := \lim_{k\to\infty} e_0(L_k) = \operatorname{Tr}(\rho_7 H_1) = -3 c_1$, where $H_1 = \frac{1}{6}\sum_{i=0}^5 \mathbf{S}_i \cdot \mathbf{S}_{i+1}$.
- For $2 \le r \le 6$, $c_r = \operatorname{Tr}(\rho_7 C_r)$ where $C_r = \frac{(-1)^r}{3(7-r)}\sum_{i=0}^{6-r} \mathbf{S}_i \cdot \mathbf{S}_{i+r}$.
- By reflection symmetry $c_{L_k - r}^{(L_k)} = c_r^{(L_k)}$ and $c_r^{(L_k)} \ge 0$, for every cutoff $R < N_k$ we have $S_z^{(L_k)}(\pi) \ge 2 + 2\sum_{r=1}^R c_r^{(L_k)}$. Letting $k \to \infty$ and then $R \to \infty$ gives
  $$\liminf_{k\to\infty} S_z^{(L_k)}(\pi) \ge 2 + 2 \sum_{r=1}^{\infty} c_r.$$
- The infinite Hankel matrix $[c_{a+b+1}]_{a,b \ge 0}$ is positive semidefinite, so by Hamburger's moment theorem (1920) there exists a nonnegative Borel measure $\nu$ on $\mathbb{R}$ with $c_{k+1} = \int_{\mathbb{R}} t^k\, d\nu(t)$ for all $k \ge 0$. Because $c_{2m+1} \le 4$ for all $m$, we have $(1+\delta)^{2m}\nu(\{|t| > 1+\delta\}) \le 4$ for all $m, \delta > 0$, forcing $\operatorname{supp}(\nu) \subset [-1, 1]$.

Suppose a degree-5 polynomial $P(t) = \sum_{k=0}^5 a_k t^k$ satisfies the exact sum-of-squares (SOS) identity
$$1 - (1 - t) P(t) = v_1(t)^T G_1 v_1(t) + (1 - t^2) v_2(t)^T G_2 v_2(t), \qquad G_1 \succ 0,\; G_2 \succ 0,$$
where $v_1(t) = (1, t, t^2, t^3)^T$ and $v_2(t) = (1, t, t^2)^T$. Then $1 - (1-t)P(t) \ge 0$ on $[-1, 1]$, so $P(t) \le \frac{1}{1-t}$ for all $t \in [-1, 1)$.
- If $\nu(\{1\}) > 0$, then for any $\lambda \in (0, 1)$, $\sum_{r=1}^\infty c_r \ge \sum_{r=1}^\infty \lambda^{r-1} c_r = \int_{[-1,1]} \frac{1}{1-\lambda t} d\nu(t) \ge \frac{\nu(\{1\})}{1-\lambda} \to +\infty$, so $\sum_{r=1}^\infty c_r \ge \sum_{k=0}^5 a_k c_{k+1}$ holds trivially.
- If $\nu(\{1\}) = 0$, then $\frac{1}{1-\lambda t} \ge 0$ on $[-1, 1)$ converges pointwise to $\frac{1}{1-t}$ as $\lambda \uparrow 1^-$, so Fatou's lemma gives
  $$\sum_{r=1}^{\infty} c_r \ge \liminf_{\lambda \uparrow 1^-} \int_{[-1, 1)} \frac{1}{1 - \lambda t}\, d\nu(t) \ge \int_{[-1, 1)} \frac{1}{1 - t}\, d\nu(t) \ge \int_{[-1, 1)} P(t)\, d\nu(t) = \sum_{k=0}^{5} a_k c_{k+1}.$$

### 4. Dual Cluster Operator Certificates on $W = 7$ and Periodic MPS Energy Upper Bound

1. **Upper bound $e_0 \le e_{\mathrm{MPS}}$ (Stage 1 of `run.py`):**
   We exhibit an explicit $U(1)$-symmetric 2-site periodic Matrix Product State (bond dimension $D = 44$) with exact dyadic rational entries $A^s, B^s \in 2^{-20}\mathbb{Z}^{44 \times 44}$ conserving total $S^z$ ($q_{BA}[a] + s = q_{AB}[b]$, $q_{AB}[b] + s = q_{BA}[a]$). On any even ring $L = 2M$, the transfer matrix $T_2 = T_A T_B$ is block-diagonal across the 15 charge sectors $\Delta q = q_{BA}[i] - q_{BA}[i'] \in \{-7,\dots,7\}$ (largest block $328 \times 328$). In $\Delta q = 0$, the exact quadratic Krawczyk fixed-point theorem certifies unique right/left eigenpairs $T_2^{(0)} v_R = \lambda_1 v_R$ and $(T_2^{(0)})^T v_L = \lambda_1 v_L$ with $v_L^T v_R \neq 0$ (which algebraically forces equal eigenvalues). Deflating $R^{(0)} = \lambda_1^{-1} T_2^{(0)} - v_R \tilde{v}_L^T$ and certifying $\|(R^{(\Delta q)})^m\|_F < 0.8 < 1$ for $m \le 16$ across all 15 blocks proves $\lambda_1^{-M}\langle \psi_{2M} | \psi_{2M} \rangle = 1 + \sum_{\Delta q} \operatorname{Tr}((R^{(\Delta q)})^M) \to 1 > 0$ and
   $$e_0 = \lim_{k\to\infty} e_0(L_k) \le \lim_{M\to\infty} \frac{\langle \psi_{2M} | H_{2M} | \psi_{2M} \rangle}{2M \langle \psi_{2M} | \psi_{2M} \rangle} = \frac{1}{2}\left(\frac{\tilde{v}_L^T T_h^{(AB,0)} v_R}{\lambda_1} + \frac{\tilde{v}_L^T T_A^{(0)} T_h^{(BA,0)} T_B^{(0)} v_R}{\lambda_1^2}\right) \le e_{\mathrm{MPS}}.$$
   With our $D = 44$ tensors, `run.py` certifies $e_{\mathrm{MPS}} = -4.76076814$ (within $5 \times 10^{-4}$ of the DMRG bulk value $-4.761248$).

2. **Lower bounds on $e_0$ and $S_z(\pi)$ via $W = 7$ $SU(2) \times \mathbb{Z}_2$ dual certificates (Stages 2-4 of `run.py`):**
   Let $\{T_j\}_{j=1}^{52}$ be 52 elementary translation-invariant-zero operators on 7 sites of the form $\mathrm{shift}(O) - O$, where $O$ is a pair-spin projector $P_s(a, b)$ ($s \in \{0,1,2,3\}$), a symmetrized product of two pair operators $\frac{1}{2}\{(\mathbf{S}_{a_1}\cdot\mathbf{S}_{b_1}), (\mathbf{S}_{a_2}\cdot\mathbf{S}_{b_2})\}$, or a disjoint product $P_s(a_1, b_1)(\mathbf{S}_{a_2}\cdot\mathbf{S}_{b_2})$. Because $\rho_7$ is locally translation-invariant and reflection-invariant, $\operatorname{Tr}(\rho_7 T_j) = 0$ and $\operatorname{Tr}(\rho_7 M_{\mathrm{sym}}) = \operatorname{Tr}(\rho_7 M)$ where $M_{\mathrm{sym}} = \frac{1}{2}(M + R M R)$.

   - **Energy lower bound:** Define $M_e = H_1 + \sum_{j=1}^{52} \gamma_j^{(e)} T_j$. Certifying $M_{e,\mathrm{sym}} - e_{\mathrm{lo}} I \succ 0$ on $(\mathbb{C}^5)^{\otimes 7}$ proves $e_0 = \operatorname{Tr}(\rho_7 H_1) = \operatorname{Tr}(\rho_7 M_{e,\mathrm{sym}}) \ge e_{\mathrm{lo}}$.
   - **Structure-factor lower bound:** For $\alpha \in \mathbb{Q}$ satisfying $\alpha + a_0/3 > 0$, define
     $$M_{S_z} = \alpha H_1 + \sum_{r=2}^{6} a_{r-1} C_r + \sum_{j=1}^{52} \gamma_j^{(S_z)} T_j.$$
     Since $c_1 = -\frac{1}{3} e_0$, we have the identity
     $$\sum_{k=0}^{5} a_k c_{k+1} = \operatorname{Tr}(\rho_7 M_{S_z,\mathrm{sym}}) - \left(\alpha + \frac{a_0}{3}\right) e_0.$$
     Certifying $M_{S_z,\mathrm{sym}} - \beta_{S_z} I \succ 0$ with the minimum certified block threshold and using $e_0 \le e_{\mathrm{MPS}}$ with $\alpha + a_0/3 > 0$ yields
     $$\liminf_{k\to\infty} S_z^{(L_k)}(\pi) \ge S_z^{\mathrm{lb}} := 2 + 2\left(\beta_{S_z} - \left(\alpha + \frac{a_0}{3}\right) e_{\mathrm{MPS}}\right) \ge 18.6945,$$
     and therefore
     $$\Delta \le \limsup_{k\to\infty} \Delta(L_k) \le \frac{-\frac{4}{3} e_{\mathrm{lo}}}{S_z^{\mathrm{lb}}} \le 0.343323181150659.$$

---

## Verification & Error Analysis (`run.py`)

`run.py` verifies every inequality with zero floating-point trust:

1. **Exact Rational Arithmetic (`fractions.Fraction`):**
   - Exact $LDL^T$ positive definiteness of $G_1$ ($4 \times 4$, all pivots $\ge 2.1 \times 10^{-4}$) and $G_2$ ($3 \times 3$, all pivots $\ge 4.9 \times 10^{-4}$).
   - Exact polynomial identity $1 - (1-t)P(t) \equiv v_1(t)^T G_1 v_1(t) + (1-t^2)v_2(t)^T G_2 v_2(t)$ in $\mathbb{Q}[t]$ (zero residual), exact $\alpha + a_0/3 > 0$, and exact final rational arithmetic for $S_z^{\mathrm{lb}}$ and outward-rounded $\Delta_{\mathrm{ub}} = 343323181150659/1000000000000000$.
2. **40-Digit Interval Arithmetic (`mpmath.iv`, `dps = 40`):**
   - Exact evaluation of the spin-2 bond Hamiltonian $\mathbf{S}_1 \cdot \mathbf{S}_2$ and MPS energy enclosure $e_{\mathrm{MPS}}$.
   - Exact evaluation of all 89 local Wigner-6j spin-2 swap blocks on $W = 7$, with explicit 40-digit verification of exact symmetry ($|B - B^T| < 10^{-34}$) and orthogonality ($|B^T B - I| < 10^{-34}$), plus explicit Hilbert-space completeness check $\sum_{J=0}^{14} (2J+1) d_J = 5^7 = 78{,}125$.
3. **Order-Independent Higham Rounding Bounds, Parity Off-Diagonal Bounds, and Shifted Cholesky:**
   - Every floating-point matrix product tracks an explicit Frobenius error radius using Higham's order-independent dot-product bound $\gamma_k = \frac{2(k+2)u}{1-(k+2)u}$ ($u = 2^{-53}$), and sparse 5-nonzero-per-row orthogonal swap conjugations use the exact 5-term bound $(\sqrt{5}\gamma_5(1+5\epsilon) + 5\epsilon)\|A\|_F + e_A$.
   - For each total-spin sector $J = 0,\dots,14$, the approximate reflection eigenbasis $Q = [Q_+, Q_-]$ is rigorously certified invertible ($\|Q^T Q - I\|_F < 10^{-6}$), its reflection defect $\|R Q_\pm \mp Q_\pm\|_F \le \delta_\pm$ explicitly bounds both the parity off-diagonal block $\|Q_+^T M_{\mathrm{sym}} Q_-\|_F$ and the symmetrization difference $\|Q_\pm^T (M_{\mathrm{sym}} - M) Q_\pm\|_F$, and $|\beta|\cdot\|Q^T Q - I\|_F$ accounts for the shift congruence $Q^T(\beta I)Q - \beta I$.
   - Shifted Cholesky $L L^T \approx B - \sigma I$ with rigorous residual bound $\| (B - \sigma I) - L L^T \|_F + \gamma_d \|L\|_F^2 + e_{\mathrm{block}} < \sigma$ certifies strict positive definiteness on all 29 $(J, \pm)$ blocks (max block size $639 \times 639$). Every block must pass with the stated Cholesky shifts.

---

## References & Disclosure

- E. H. Lieb and D. Mattis, *Ordering energy levels of interacting spin systems*, J. Math. Phys. **3**, 749-751 (1962).
- F. J. Dyson, E. H. Lieb, and B. Simon, *Phase transitions in quantum spin systems with isotropic and nonisotropic interactions*, J. Stat. Phys. **18**, 335-383 (1978).
- H. Hamburger, *Uber eine Erweiterung des Stieltjesschen Momentenproblems*, Math. Ann. **81**, 235-319 (1920).
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), Lemma 3.7 / Theorem 3.5.
- Numerical benchmark context (not used in the proof): X. Wang, S. Qin, and L. Yu, Phys. Rev. B **60**, 14529 (1999) (`arXiv:cond-mat/9903035`, DMRG $\Delta \approx 0.0876$, $e_0 \approx -4.761248$).

**Tools & Models Disclosure:** Certificate search used offline Python 3 (`numpy`, `scipy`, `cvxpy`/`clarabel`) for $U(1)$ 2-site iTEBD MPS optimization and proximal eigenvector-bundle SDP optimization; the submitted verifier `run.py` is 100% self-contained using only Python standard library, `numpy`, and `mpmath`. Assisted by Antigravity (`gemini-3-pro`).

For each operator, the old negative fallback threshold bounds the absolute value of every accepted threshold. The projected-block error budgets use this same larger absolute value for both the rational conversion and the global near-orthogonality term. Thus, replacing the separate block thresholds with their minimum adds a nonnegative scalar to each certified approximate block and retains the full-matrix error budget.

The finer per-block shift and fifteen-place outward rounding passed the official checker in job 913 (59 seconds). Every improved threshold was accepted by the same residual check, with the preceding validated threshold available as fallback.
