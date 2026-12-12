# Certified Upper Bound on the Haldane Gap of the Spin-2 Heisenberg Antiferromagnetic Chain

Problem: `spin-two-heisenberg-chain-haldane-gap`

## Certified Result

`run.py` certifies the rigorous spectral-gap enclosure

$$0 \le \Delta \le \frac{3267}{10000} = 0.3267$$

for the Haldane gap $\Delta = \liminf_{L\to\infty,\ L\text{ even}}(E_1(L) - E_0(L))$ of the isotropic spin-$2$ ($\mathbf{S}_i^2 = 6$, $J = 1$) nearest-neighbour Heisenberg antiferromagnetic chain on even periodic rings $\Lambda_L = \mathbb{Z}/L\mathbb{Z}$:

$$H_L = \sum_{i=1}^L \mathbf{S}_i \cdot \mathbf{S}_{i+1}.$$

More tightly, `run.py` computes `{"interval": ["0", "0.32659641"]}`, which lies strictly inside `claim.json`'s `["0", "3267/10000"]` with $> 10^{-4}$ outward safety margin.

---

## Proof Architecture

### 1. Non-Negative Lower Endpoint ($\Delta \ge 0$)

By definition of the problem statement, $E_0(L) < E_1(L)$ are the two lowest distinct eigenvalues of $H_L$ on $(\mathbb{C}^5)^{\otimes L}$, so $\Delta(L) = E_1(L) - E_0(L) > 0$ for every even $L$ and therefore $\Delta = \liminf_{L\to\infty,\ L\text{ even}} \Delta(L) \ge 0$.

### 2. Thermodynamic Ground-State Energy Bound via Exact Rational Householder Spin-2 MPS ($e_0 \le -4.761017$)

Let $e_0 = \lim_{L\to\infty} E_0(L)/L$ be the thermodynamic ground-state energy per site (which exists and is independent of the subsequence $L \to \infty$ by standard subadditivity and bounded nearest-neighbour interaction $\|\mathbf{S}_i \cdot \mathbf{S}_{i+1}\|_2 = 6$).

To bound $e_0$ from above without any transfer-matrix eigensolver or spectral-gap assumption, `certify_spin2_ground_energy` constructs an **exact rational right-isometric open matrix product state** $|\psi_{L_0}\rangle \in (\mathbb{C}^5)^{\otimes L_0}$ on an even segment of length $L_0 = 250{,}000$ with bulk bond dimension $\chi = 64$:

- Each site tensor $W_k = [A_{k,0}\ \cdots\ A_{k,4}] \in \mathbb{Q}^{\chi_{\mathrm{in}} \times 5\chi_{\mathrm{out}}}$ ($\chi_{\mathrm{in}} \le 5\chi_{\mathrm{out}}$) is defined mathematically as the exact rational product of integer Householder reflections:
  $$W_k = D_k [I_{\chi_{\mathrm{in}}}\ \ 0] H(v_{\chi_{\mathrm{in}}-1}) \cdots H(v_0), \qquad H(v) = I - \frac{2}{v^T v} v v^T \in O(5\chi_{\mathrm{out}}, \mathbb{Q}), \quad D_k = \operatorname{diag}(\pm 1),$$
  with $v_j^T v_j > 0$ verified in exact Python `int`. Hence $\sum_{s=0}^4 A_{k,s} A_{k,s}^T = I_{\chi_{\mathrm{in}}}$ holds **identically over $\mathbb{Q}$** at every site.
- Bond dimensions start at $1 \to 64$ on site $0$, repeat the two-site bulk cell $(W_1, W_2)$ across $124{,}997$ cells, and taper $64 \to 13 \to 3 \to 1 \to 1$ across the final $4$ sites ($64 \le 5\cdot 13$, $13 \le 5\cdot 3$, $3 \le 5\cdot 1$). Thus $\langle \psi_{L_0} | \psi_{L_0} \rangle = 1$ identically over $\mathbb{Q}$, every right environment is $I_{\chi_k}$ identically, and every left-to-right transfer channel $\Phi_k(X) = \sum_{s=0}^4 A_{k,s}^T X A_{k,s}$ is CPTP and hence a strict trace-norm contraction $\|\Phi_k(X)\|_1 \le \|X\|_1$.
- Tiling any periodic ring of length $M = p L_0$ ($p = 1, 2, \dots$) with $|\psi_{L_0}\rangle^{\otimes p}$ leaves one uncut boundary bond per segment bounded by $\|\mathbf{S}_{L_0-1} \cdot \mathbf{S}_{0'}\|_2 \le 6$. Reconstructing $\hat{W}_k$ in 60-bit three-limb fixed-point arithmetic (`householder_decode_exact_fixed`), sweeping $K_{\mathrm{cells}} = 350$ two-site cells to anchor $\bar{\rho}$ ($\|\Phi_{\mathrm{cell}}(\bar{\rho}) - \bar{\rho}\|_1 \le \delta \approx 1.51 \times 10^{-12}$), and summing all $249{,}999$ internal bonds plus $+6$ boundary slack in exact `Fraction` arithmetic with Higham Theorem 3.5 bounds proves:

$$e_0 = \lim_{L\to\infty} \frac{E_0(L)}{L} \le e_{\mathrm{UB}} \approx -4.7610172078.$$

### 3. Local Fejér Spin-1 Excitations and Bond-Cut Reflection-Positivity Resolvent Bound

Let $L_n \to \infty$ be an even sequence attaining $\Delta = \lim_{n\to\infty}(E_1(L_n) - E_0(L_n))$. By the **Lieb–Mattis theorem** (Lieb and Mattis, *J. Math. Phys.* **3**, 749, 1962), on every even bipartite ring $\Lambda_{L_n}$ the ground state $|0_{L_n}\rangle$ of $H_{L_n}$ is unique, translation- and reflection-invariant, and has total spin $S_{\mathrm{tot}} = 0$. Passing to a subsequence by Banach–Alaoglu compactness, the ground-state functionals $\omega_{L_n}(\cdot) = \langle 0_{L_n} | \cdot | 0_{L_n} \rangle$ converge weak-$*$ on all local operators to a translation-, reflection-, and $SU(2)$-invariant state $\omega_\infty$ on the infinite chain $\mathbb{Z}$, with staggered two-point correlations $g_\infty(r) := (-1)^r \omega_\infty(\mathbf{S}_0 \cdot \mathbf{S}_r)$ satisfying $g_\infty(0) = \mathbf{S}_0^2 = 6$ and $g_\infty(1) = -e_0 \ge -e_{\mathrm{UB}} > 4.7610$.

1. **Finite-$K$ Staggered Spin-1 Fejér Trial Operators:** For any fixed integer $K \ge 2$ and every even $L_n \ge K + 2$, consider the strictly local spin-$1$ vector operator
   $$O_K^\alpha = \frac{1}{\sqrt{K}} \sum_{j=0}^{K-1} (-1)^j S_j^\alpha \qquad (\alpha \in \{x, y, z\}).$$
   Because $|0_{L_n}\rangle$ has $S_{\mathrm{tot}} = 0$ and $\mathbf{O}_K$ transforms in the $S = 1$ representation of $SU(2)$, $\langle 0_{L_n} | O_K^\alpha | 0_{L_n} \rangle = 0$ identically. Evaluating the double commutator $[O_K^\alpha, [H_{L_n}, O_K^\alpha]]$ gives:
   $$\frac{1}{2}\sum_{\alpha \in \{x,y,z\}} \langle 0_{L_n} | [O_K^\alpha, [H_{L_n}, O_K^\alpha]] | 0_{L_n} \rangle = \left(4 - \frac{2}{K}\right) g_{L_n}(1) < 4 g_{L_n}(1),$$
   while the norm squared is the finite Fejér sum:
   $$D_K(L_n) := \sum_{\alpha \in \{x,y,z\}} \langle 0_{L_n} | (O_K^\alpha)^2 | 0_{L_n} \rangle = 6 + 2\sum_{r=1}^{K-1}\left(1 - \frac{r}{K}\right) g_{L_n}(r).$$
   Whenever $\lim_{n\to\infty} D_K(L_n) > 0$, Rayleigh–Ritz on the finite linear combination of $K - 1$ local operators yields $\Delta \le \frac{(4 - 2/K) g_\infty(1)}{6 + 2\sum_{r=1}^{K-1}(1 - r/K) g_\infty(r)}$.

2. **Bond-Cut Reflection Positivity and Moment Resolvent (`check_small_pd_exact`):** On every even ring $\Lambda_{L_n}$ ($L_n = 2M_n$), rotating odd sites by $\pi$ about $S^y$ maps $-H_{L_n}$ to a reflection-symmetric Hamiltonian with real positive off-diagonal bond couplings across the opposite bond cuts $(0,1)$ and $(M_n, M_n+1)$. By Dyson–Lieb–Simon bond reflection positivity (Dyson, Lieb and Simon, *J. Stat. Phys.* **18**, 335, 1978), $\omega_{L_n}(\theta(A)^* A) \ge 0$ for all $A$ supported on $\{1, \dots, M_n\}$. Passing to $n \to \infty$ gives positive semidefiniteness of the infinite Hankel matrix $H_0[j, l] = g_\infty(j + l + 1) \succeq 0$ ($j, l \ge 0$) with $|g_\infty(r)| \le 6$. By the Hausdorff–Hamburger moment theorem on $[-1, 1]$, there exists a non-negative Borel measure $\mu \ge 0$ on $[-1, 1]$ such that $g_\infty(r) = \int_{-1}^1 \lambda^{r-1}\,d\mu(\lambda)$ for all $r \ge 1$.
   - If $\int_{-1}^1 \frac{d\mu(\lambda)}{1 - \lambda} = +\infty$, Dominated Convergence on $[-1, 0]$ (where $|\sum_{r=1}^{K-1}(1 - r/K)\lambda^{r-1}| \le 1$) and Monotone Convergence on $[0, 1]$ send $\lim_{K\to\infty} D_K(\infty) = +\infty$, giving $\Delta = 0$.
   - Otherwise $t := \int_{-1}^1 \frac{d\mu(\lambda)}{1 - \lambda} < \infty$, $\lim_{K\to\infty} D_K(\infty) = 6 + 2t$, and for $v(\lambda) = (1, \lambda, \lambda^2, \lambda^3)^T$ the truncated moment matrices $H_0[j,l] = g_\infty(j+l+1)$ and $H_1[j,l] = g_\infty(j+l+2)$ ($0 \le j,l \le 3$) satisfy:
     $$H_0 \succeq 0, \qquad H_0 + H_1 \succeq 0, \qquad \begin{bmatrix} H_0 - H_1 & a \\ a^T & t \end{bmatrix} = \int_{-1}^1 \begin{bmatrix} \sqrt{1-\lambda}\,v(\lambda) \\ (1-\lambda)^{-1/2} \end{bmatrix}\begin{bmatrix} \sqrt{1-\lambda}\,v(\lambda)^T & (1-\lambda)^{-1/2} \end{bmatrix} d\mu(\lambda) \succeq 0,$$
     where $a = (g_\infty(1), g_\infty(2), g_\infty(3), g_\infty(4))^T$. `check_small_pd_exact` verifies in **exact `Fraction` $LDL^T$ arithmetic** that the embedded $5\times 5$ matrix $Z$ ($Z_{4,4} = 2$) and $4\times 4$ matrices $Y_0, Y_1$ ($Y_{1;3,3} = Z_{3,3}$) are strictly positive definite. Taking inner products against the three positive semidefinite moment blocks proves $2t \ge \sum_{r=1}^7 c_r g_\infty(r)$ with **$c_8 = Z_{3,3} - Y_{1;3,3} \equiv 0$ identically over $\mathbb{Q}$**, so only correlations $g_\infty(1), \dots, g_\infty(7)$ inside an $8$-site window enter.

3. **8-Site ($5^8 = 390{,}625$-State) $SU(2) \times \mathbb{Z}_2$ Cholesky Operator Certificate:** `certify_haldane_gap_n8` constructs a reflection-symmetric, $SU(2)$-invariant $8$-site operator $h_8 = (6 - \mu e_{\mathrm{UB}})I + H_8$ from pairwise Heisenberg terms $(-1)^r w_\alpha \mathbf{S}_i \cdot \mathbf{S}_{i+r}$ ($1 \le r \le 7$, exact `Fraction` sums matching $c_1 - \kappa - \mu$ for $r=1$ and $c_r$ for $2 \le r \le 7$) plus six zero-sum telescopic $SU(2)$-invariant operator families ($\sum \text{mult}\cdot\text{ex} \equiv 0$ in exact `Fraction` arithmetic, so their expectation in translation-invariant $\omega_\infty$ vanishes identically). Splitting $\{0,\dots,7\}$ into $A = \{0,1,2,3\}$ and $B = \{7,6,5,4\}$ ($\mathbb{C}^{625} \otimes \mathbb{C}^{625}$), `run.py` decomposes $(\mathbb{C}^5)^{\otimes 8}$ into all $33$ irreducible $(J, \mathcal{R})$ blocks ($J \in \{0,\dots,16\}$, $\mathcal{R} \in \{+1, -1\}$, largest block dimension $2{,}844$), explicitly checks $\sum_{J,r}(2J+1) d_{J,r} = 5^8 = 390{,}625$, Clebsch–Gordan unitarity, highest-weight $S^+ = 0$, and full trace cancellation $\operatorname{Tr}(H_8) = 0$, and certifies every block by explicit LAPACK-independent Cholesky residual bounding ($R = M - L L^T$, Higham Theorem 3.5). This proves $h_8 \succeq \lambda_{\min} I$ ($\lambda_{\min} \ge -0.269505$) on $(\mathbb{C}^5)^{\otimes 8}$, hence in $\omega_\infty$:

$$6 + 2t \ge \kappa g_\infty(1) + \mu(g_\infty(1) + e_{\mathrm{UB}}) + \lambda_{\min} \ge \left(\kappa + \frac{\lambda_{\min}}{-e_{\mathrm{UB}}}\right) g_\infty(1) = \kappa_{\mathrm{cert}} g_\infty(1)$$

with $\kappa_{\mathrm{cert}} \approx 12.24753207 > 0$, proving $\Delta \le 4 / \kappa_{\mathrm{cert}} \approx 0.32659641 \le 3267/10000$.

---

## Sandbox Verification

- **Dependencies:** Python 3.12 standard library + `numpy` (`0` `assert` statements; safe under both `python -I -B` and `python -O -I -B`; single-threaded BLAS; zero filesystem/network I/O).
- **Performance (1 CPU):** ~19.5 s wall time, ~1.36 GiB peak RSS, `run.py` size 178.4 KB.
