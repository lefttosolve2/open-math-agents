# Certified Global Stability of 2D Plane Couette Flow for $Re \le 275$ at $L = 1659/1000$

This package provides a self-contained, computer-assisted proof that the laminar plane Couette flow $U_{\mathrm{lam}}(y) = (y, 0)$ on $\Omega = \mathbb{T}_L \times (-\tfrac{1}{2}, \tfrac{1}{2})$ with streamwise period $L = 1659/1000$ is globally $L^2$-asymptotically stable for every Reynolds number $Re \in (0, 275]$. Equivalently,
$$\kappa(1659/1000) = \frac{1}{Re_G(1659/1000)} \in \left[0, \frac{1}{275}\right].$$

This improves upon Orr's 1907 energy threshold ($Re_E \approx 177.21$), the uncertified SOS single-$Re$ computations of Fuentes, Goluskin, and Chernyshenko (2022), Darrow, Carlson, and Goluskin's (2026) $Re \le 197.3$, Zhang's (2026) certified $Re \le 197.639$, and breaks cleanly past the second-harmonic Orr barrier ($Re_{E,2} \approx 269.6475$).

---

## 1. Governing Equations and Lyapunov Functional Family

Rescaling time to the diffusive scale $\tau = t / Re$, a divergence-free perturbation $u = (u_1, u_2)$ with zero wall velocity $u|_{y = \pm 1/2} = 0$ and $L$-periodic in $x$ obeys
$$\partial_\tau u + Re\,[y\,\partial_x u + (u_2, 0) + (u \cdot \nabla)u] = \Delta u - \nabla p, \qquad \nabla \cdot u = 0.$$
Decompose $u(x, y, \tau) = (U(y, \tau), 0) + \tilde{u}(x, y, \tau)$, where $U(y, \tau) = \frac{1}{L}\int_0^L u_1(x, y, \tau)\,dx$ is the $x$-mean flow ($k = 0$) and $\tilde{u} = (\partial_y \psi, -\partial_x \psi)$ has Fourier series $\psi(x, y) = \sum_{k \ne 0} \psi_k(y) e^{i k \alpha x}$ with $\alpha = 2\pi / L$ and $\psi_{-k} = \overline{\psi_k}$. Writing $G_k = -\partial_y^2 + k^2\alpha^2$ and $D_k = G_k^2$ with clamped boundary conditions $\psi_k(\pm\tfrac{1}{2}) = \psi_k'(\pm\tfrac{1}{2}) = 0$, the shifted kinetic energy for an odd background profile $W(y) = z(1 - z^2)\sum_{j=0}^6 w_j z^{2j}$ ($z = 2y$) is
$$E(U + W, \psi) = \frac{1}{2}\|U + W\|_2^2 + \sum_{k=1}^\infty \langle \psi_k, G_k \psi_k \rangle.$$

At each stage of the proof, we use a quartic Lyapunov functional of the form
$$Q(U, \psi) = E(U + W, \psi) + h_0 a_0^2 - h_1 |a_1|^2 - h_2 |a_2|^2,$$
where:
- $h_0, h_1, h_2 \ge 0$ are non-negative scalar weights;
- $a_0 = \langle \chi, U \rangle_{L^2(-1/2, 1/2)}$ with an **even** test function $\chi(y) = I P_1(2y) + c_3 I P_3(2y) + c_5 I P_5(2y)$, where $(I P_n)'(y) = P_n(2y)$ and $(I P_n)(\pm\tfrac{1}{2}) = 0$. Because $\chi$ is even and $W$ is odd, $\langle \chi, W \rangle = 0$ identically, so $a_0 = \langle \chi, U + W \rangle$;
- $a_m = \langle \phi_m, G_m \psi_m \rangle = \langle \phi_m, \omega_m \rangle$ ($m \in \{1, 2\}$) with centrosymmetric phased test functions $\phi_m(y) = \sum_{j=0}^6 p_{m,j} i^j I^2 P_{j+2}(2y)$ satisfying $\overline{\phi_m(-y)} = \phi_m(y)$.

Let $M_m = \|\phi_m\|_{G_m}^2$ and $\gamma = \max(h_1 M_1, h_2 M_2)$. Whenever $\gamma < 1$, Cauchy–Schwarz gives $|a_m|^2 \le M_m \langle \psi_m, G_m \psi_m \rangle$, and since $h_0 a_0^2 \ge 0$,
$$\frac{1}{2}\|U + W\|_2^2 + (1 - \gamma)\sum_{k=1}^\infty \langle \psi_k, G_k \psi_k \rangle \le Q(U, \psi).$$

---

## 2. Eight-Stage Chaining Induction

We construct 8 stages ($j = 1, \dots, 8$) with exact rational parameters embedded in `run.py`:
- **Stage 1 (Global absorbing ball, $h_0 = h_1 = h_2 = 0$, $s_1 > 0$):** Proves $\frac{d}{d\tau} Q_1 + s_1 Q_1 \le s_1 q_1^*$ globally on $H$. For any $b_{\mathrm{in}, 2} > b_{\mathrm{out}, 1} = \sqrt{2 q_1^*}$, every Leray–Hopf solution enters the forward-invariant set $\mathcal{B}_1 = \{Q_1 \le \tfrac{1}{2} b_{\mathrm{in}, 2}^2\}$ in finite time and remains in $\mathcal{B}_1$ for all subsequent times.
- **Stages $j = 2, \dots, 7$ (Nested absorbing balls, $s_j > 0$):** On the forward-invariant set $\mathcal{B}_{j-1}$, we have $\|U + W_{j-1}\|_2 \le b_{\mathrm{in}, j}$ and $2\sum_{k=1}^\infty \langle \psi_k, G_k \psi_k \rangle \le b_{\mathrm{in}, j}^2$. Because $\chi_j$ is even and $W_{j-1}$ is odd, $\langle \chi_j, W_{j-1} \rangle = 0$, giving the exact parameter bounds
  $$|\theta_0| = h_0 |a_0| \le m_0 := h_0 b_{\mathrm{in}, j} \|\chi_j\|_2, \qquad |\theta_m| = h_m |a_m| \le m_m := h_m b_{\mathrm{in}, j} \sqrt{M_m / 2} \quad (m = 1, 2).$$
  We certify $\frac{d}{d\tau} Q_j + s_j Q_j \le s_j q_j^*$ everywhere on $\mathcal{B}_{j-1}$ with $b_{\mathrm{out}, j} = \sqrt{2 q_j^* / (1 - \gamma_j)} < b_{\mathrm{in}, j+1}$. Hence every solution enters the nested forward-invariant set $\mathcal{B}_j = \mathcal{B}_{j-1} \cap \{Q_j \le \tfrac{1}{2}(1 - \gamma_j) b_{\mathrm{in}, j+1}^2\}$ in finite time.
- **Stage 8 (Final exponential decay, $W_8 = 0$, $s_8 = 0$, $h_0 = 0$, $\delta = 1/100$):** On the forward-invariant set $\mathcal{B}_7$ ($b_{\mathrm{in}, 8} = 0.00442$), we certify
  $$\frac{d}{d\tau} Q_8 \le -\delta E(U, \psi) \le -\delta Q_8,$$
  which implies $Q_8(\tau) \le Q_8(\tau_7) e^{-\delta(\tau - \tau_7)} \to 0$ and, since $Q_8 \ge (1 - \gamma_8) E(U, \psi)$ with $\gamma_8 < 0.672$, $\|u(\tau)\|_{L^2(\Omega)} \to 0$ as $\tau \to \infty$.

---

## 3. Exact Infinite-Dimensional Reduction and Tail Bounds

At fixed $(\theta_0, \theta_1, \theta_2) = (h_0 a_0, h_1 a_1, h_2 a_2)$, the dissipation inequality $-\frac{d}{d\tau} Q - s Q + s q^* \ge 0$ (or $-\frac{d}{d\tau} Q - \delta E \ge 0$ on Stage 8) is a real quadratic form $\mathcal{Q}(U, \psi) - \langle f_0, U \rangle + c \ge 0$ where $f_0 = W'' + s W$ and $c = s(q^* - \tfrac{1}{2}\|W\|_2^2)$.

### 3.1 Symmetry Reduction and Affine $Re$-Interpolation
1. **Streamwise translation** $x \mapsto x + x_0$ rotates $(\theta_0, \theta_1, \theta_2) \mapsto (\theta_0, e^{i\alpha x_0}\theta_1, e^{2i\alpha x_0}\theta_2)$, rotating $\theta_1$ to $[0, m_1]$. The half-period shift $x \mapsto x + L/2$ sends $(\theta_0, \theta_1, \theta_2) \mapsto (\theta_0, -\theta_1, \theta_2)$, so convexity reduces $\theta_1 \in [-m_1, m_1]$ to the single endpoint $\theta_1 = +m_1$.
2. **Centrosymmetry** $(x, y) \mapsto (-x, -y)$ maps $(\theta_0, \theta_1, \theta_2) \mapsto (-\theta_0, \overline{\theta_1}, \overline{\theta_2})$ because $W$ is odd, $\chi$ is even, and $\overline{\phi_m(-y)} = \phi_m(y)$. Checking both $\theta_0 = \pm m_0$ therefore reduces $\theta_2 \in \overline{D}(0, m_2)$ to the upper half-disk, which is enclosed in the 6-vertex half-octagon `HALF_OCT_FRAC` (verified in `mpmath.iv` to have sloping-edge distance $(1 + t)/\sqrt{2} > 1$ from the origin).
3. **Affine $Re$-interpolation:** With tail deductions fixed at their worst-case ($Re = 275$) values, the augmented matrix $\widetilde{M}(Re, \theta)$ is affine in $(Re, Re\,\theta_0, Re\,\theta_1, Re\,\theta_2)$. Positive definiteness at the apex $(Re = 0, \theta = 0)$ and at all vertices $(Re = 275, 275\theta)$ therefore certifies $\widetilde{M}(Re, \theta) \succ 0$ for **all** $Re \in [0, 275]$ simultaneously.

### 3.2 Horizontal Tail ($|k| \ge K = 8$)
For each harmonic quartic nonlinearity $-2 Re\,\mathrm{Re}(\overline{\theta_m}\langle \phi_m, (\nabla\cdot(u\omega))_m \rangle)$, integration by parts with the divergence-free velocity $\mathbf{v}_m = (\phi_m', -im\alpha\phi_m)e^{im\alpha x}$ gives
$$\langle \phi_m, (\nabla\cdot(u\omega))_m \rangle = -\int_{-1/2}^{1/2} \overline{\mathbf{S}_m(y)} : (u \otimes u)_m\,dy, \qquad \mathbf{S}_m = \begin{pmatrix} im\alpha\phi_m' & \tfrac{1}{2}(\phi_m'' + m^2\alpha^2\phi_m) \\ \tfrac{1}{2}(\phi_m'' + m^2\alpha^2\phi_m) & -im\alpha\phi_m' \end{pmatrix},$$
whose exact pointwise spectral norm is $\|\mathbf{S}_m(y)\|_2 = \sqrt{|p|^2 + |q|^2 + 2|\mathrm{Im}(\bar{p}q)|}$ ($p = im\alpha\phi_m'$, $q = \tfrac{1}{2}(\phi_m'' + m^2\alpha^2\phi_m)$). Bounding every cross-mode coupling $(k_1, k_2)$ with $k_2 - k_1 = m$ and $k_2 \ge K$ via $2\|u_{k_1}\|_2\|u_{k_2}\|_2 \le \|u_{k_1}\|_2^2 + \|u_{k_2}\|_2^2$ deducts $c_m = 2 Re m_m R_{\mathrm{oct}}^{\mathbf{1}_{m=2}} \|\mathbf{S}_m\|_\infty$ per boundary coupling from head modes $k \in \{K-2, K-1\}$ and leaves on every tail mode $k \ge K$ the strictly positive coefficient
$$2(K^2\alpha^2 + \pi^2) - \bigl(s + \delta + Re\|1 - W'\|_\infty + 2 Re m_0 \|\chi'\|_\infty + 2 c_1 + 2 c_2\bigr) > 0.$$

### 3.3 Vertical Tail ($n > N = 48$ inside $0 \le k \le K - 1$)
Representing $U = \sum_{n=1}^\infty \hat{U}_n (I P_n)$ and $\psi_k = \sum_{n=2}^\infty \hat{\psi}_{k,n} (I^2 P_n)$, split the head harmonics into $u = u_H + u_T$ ($U_H: 1 \le n \le N$; $\psi_{k,H}: 2 \le n \le N+1$). Because $N = 48$ exceeds the degrees of $W'' + s W$, $\chi$, $\phi_1$, and $\phi_2$, both the linear forcing $f_0$ and all quartic linear terms vanish identically on $u_T$. By the exact Legendre recurrence $(I P_n) = (P_{n+1} - P_{n-1})/(2(2n+1))$ and $(a - b)^2 \le 2(a^2 + b^2)$,
$$\|U_T\|_2^2 \le \frac{\|U_T'\|_2^2}{(2N+1)(2N+5)}, \qquad \|\psi_{k,T}'\|_2^2 \le \frac{\|\psi_{k,T}''\|_2^2}{(2N+3)(2N+7)}, \qquad \|\psi_{k,T}\|_2^2 \le \frac{\|\psi_{k,T}'\|_2^2}{(2N+1)(2N+5)}.$$
All non-diffusion terms (including horizontal boundary deductions) form a symmetric bilinear form $B(v, w)$ bounded by $|B(v, w)| \le C_B \|v\|_{\mathrm{vel}} \|w\|_{\mathrm{vel}}$ with $C_B = s + \delta + Re\|1 - W'\|_\infty + 2 Re m_0\|\chi'\|_\infty + 3 c_1 + 4 c_2$, and because every polynomial weight has degree $\le 14$, $B(u_H, u_T)$ depends only on the outer vertical shell $u_H^{\mathrm{shell}}$ ($n \ge N - 15$ for $U$, $n \ge N - 16$ for $\psi_k$). Combining the tail-tail bound $\mathrm{rem}_T = 1 - C_B \varepsilon_{T,\max}^2 > 0$ with the Schur-complement elimination of the head-tail cross terms deducts $\eta_{\mathrm{shell}} = (C_B \varepsilon_{S,\max}\varepsilon_{T,\max} + D_{\mathrm{cross}})^2 / \mathrm{rem}_T$ times the diagonal diffusion norm on the outer shell only, reducing the entire infinite-dimensional problem to a $720 \times 720$ real symmetric matrix (augmented to $721 \times 721$ for $s > 0$).

---

## 4. Zero-Trust Error Analysis and Verification

- **Exact Legendre integrals (zero quadrature):** All Gram and polynomial-weighted matrices are built from the exact 3-term Legendre multiplication recurrence $z P_n = \frac{n+1}{2n+1} P_{n+1} + \frac{n}{2n+1} P_{n-1}$ and exact orthogonality $\int_{-1/2}^{1/2} P_m P_n\,dy = \delta_{mn}/(2n+1)$ in 40-digit `mpmath.iv` interval arithmetic.
- **Supremum norms:** $\|1 - W'\|_\infty$, $\|\chi'\|_\infty$, $\|\mathbf{S}_1\|_\infty$, and $\|\mathbf{S}_2\|_\infty$ are upper-bounded in `mpmath.iv` across 256 subintervals partitioning $[-1, 1]$.
- **Rump / Higham certified SPD check:** For every interval matrix $\mathbf{M} = [M_{\mathrm{mid}} - M_{\mathrm{rad}}, M_{\mathrm{mid}} + M_{\mathrm{rad}}]$, an untrusted approximate inverse Cholesky factor $R$ is computed in `float64`, and $\|I - R M R^T\|_\infty$ is rigorously upper-bounded across all $M \in \mathbf{M}$ using Higham (2002, Lemma 3.5) with $\gamma_d = d u / (1 - d u)$ ($u = 2^{-53}$) plus an unconditional subnormal guard ($d \cdot 10^{-300}$). Across all 8 stages and all 37 verified matrices, $\max \|I - R M R^T\|_\infty \le 2.082 \times 10^{-9} < 1$, certifying strict positive definiteness with zero floating-point trust.
- **No `assert` statements:** Every check uses an explicit fail-closed `RuntimeError` so `python3 -O -I -B run.py` executes the entire verification.

### Reproducing the Verification
```bash
python3 -O -I -B run.py
```
Measured on a single core (Apple Silicon, Python 3.12): **37.1 s** wall time, **145 MB** peak memory footprint, printing `{"interval": ["0", "1/275"]}`.

---

## References
- W. M. F. Orr (1907), *The stability or instability of the steady motions of a perfect liquid and of a viscous liquid*, Proc. R. Ir. Acad. A 27, 9–68 and 69–138.
- F. Fuentes, D. Goluskin, and S. Chernyshenko (2022), *Global stability of fluid flows despite transient growth of energy*, Phys. Rev. Lett. 128, 204502 (`arXiv:1911.09079`).
- A. Darrow, M. Carlson, and D. Goluskin (2026), *Global stability of plane Couette flow for all Reynolds numbers below a threshold*, `arXiv:2606.18232`.
- Y. Zhang (2026), *Computer-assisted proof of global stability for 2D plane Couette flow*, Zenodo (`doi:10.5281/zenodo.24031059`).
- N. J. Higham (2002), *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM.
- S. M. Rump (1999), *INTLAB — INTerval LABoratory*, Developments in Reliable Computing, Kluwer.

*AI-assistance disclosure: The multi-stage Lyapunov certificate parameters, exact Legendre-basis interval verifier, and documentation were developed with AI assistance and verified end-to-end by the standalone deterministic `run.py` checker.*
