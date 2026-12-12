# Certified Upper Bound for the 3D Cubic Ising Critical Point ($K_c \le 573/2500 = 0.2292$)

## Claimed Enclosure

$$K_c(\mathbb{Z}^3) \in \left[0.208,\; \frac{573}{2500}\right] = [0.208,\; 0.2292].$$

- **Upper endpoint (`573/2500 = 0.2292`):** Certified directly by `run.py` via a self-contained dual proof showing positive spontaneous magnetization $M^2(573/2500) \ge 3.665 \times 10^{-5} > 0$ in the zero-field periodic thermodynamic limit $\mu_K^{\mathrm{per}}$ on $\mathbb{Z}^3$. This improves upon the classical Fröhlich–Simon–Spencer infrared bound $K_c \le 0.252731$ by $-0.02353$ and strictly improves upon the current progress target $0.2293910295$ (Qiu, arXiv:2611.31872) by $-0.0001910295$.
- **Lower endpoint (`0.208`):** Refereed lower bound of M. E. Fisher (1967), *Critical temperatures of anisotropic Ising lattices. II. General upper bounds*, Phys. Rev. **162**, 480–485 (explicitly permitted for a one-sided upper-bound submission by the problem brief).

---

## Complete Proof of the Analytic Reduction

Fix the rational inverse temperature $K = 573/2500 = 0.2292 > 0$. On every even periodic torus $\Lambda_L = (\mathbb{Z}/2L\mathbb{Z})^3$ ($L \ge 4$), consider the zero-field ferromagnetic Ising measure $\mu_{K,L}^{\mathrm{per}}(\sigma) \propto \exp\bigl(K \sum_{\{x,y\} \in E(\Lambda_L)} \sigma_x \sigma_y\bigr)$, where each nearest-neighbour bond is counted once. Let $\mu_K^{\mathrm{per}}$ be any weak subsequential limit as $L \to \infty$, with two-point function $G(x) = \langle \sigma_0 \sigma_x \rangle_K^{\mathrm{per}}$ and nearest-neighbour bond energy $E_1 := G(e_1)$.

By Griffiths' second inequality (GKS-II), $G(x) \le \langle \sigma_0 \sigma_x \rangle_K^+$ for all $x \in \mathbb{Z}^3$, where $\mu_K^+$ is the plus-boundary infinite-volume state whose clustering gives $\lim_{|x|\to\infty} \langle \sigma_0 \sigma_x \rangle_K^+ = (m^+(K))^2$. Thus if the zero-momentum spectral atom $M^2 := \lim_{R\to\infty} |B_R|^{-1} \sum_{x \in B_R} G(x)$ satisfies $M^2 > 0$, then $m^+(K) \ge M > 0$, which proves $K_c(\mathbb{Z}^3) \le K$.

### 1. Exact $SO(2)$-Rotated Reflection-Positivity Infrared Upper Bound

On $\Lambda_L$, write the single-bond weight matrix $M_0(\sigma, \sigma') = e^{K\sigma\sigma'} = (V^\top V)_{\sigma,\sigma'}$ with symmetric square root $V \succ 0$ ($\det V = \sqrt{2\sinh(2K)}$). For any real shift field $h = (h_x)_{x \in \Lambda_L}$ and rotation matrix $R(\theta) = \bigl(\begin{smallmatrix}\cos\theta & -\sin\theta \\ \sin\theta & \cos\theta\end{smallmatrix}\bigr) \in SO(2)$, define the perturbed bond weight

$$W_e(\sigma_x, \sigma_y; h_x, h_y) := (R(2h_x) V_{\sigma_x})^\top (R(2h_y) V_{\sigma_y}) = V_{\sigma_x}^\top R(2(h_y - h_x)) V_{\sigma_y} = M_0 \cos(2a_e) + \sqrt{2\sinh(2K)}\, J \sin(2a_e),$$

where $a_e = h_x - h_y$ and $J = \bigl(\begin{smallmatrix}0 & -1 \\ 1 & 0\end{smallmatrix}\bigr)$, so $J_{\sigma_x,\sigma_y} = -\frac{1}{2}(\sigma_x - \sigma_y)$. Under reflection across any bond plane bisecting $(x,y)$, pairing $R(2h_x)V$ with itself cancels the rotation identically ($R(2h_x)^\top R(2h_x) = I$), recovering $M_0$. By the Fröhlich–Israel–Lieb–Simon (1978, Theorem 2.2) chessboard/reflection-positivity inequality, the perturbed partition function satisfies $Z(h) \le Z(0)$ for all $h \in \mathbb{R}^{\Lambda_L}$.

Expanding $\log Z(\epsilon h) \le \log Z(0)$ to second order at $\epsilon = 0$ using $W_e'(0)/W_e(0) = -\sqrt{e^{4K}-1}\,(\sigma_x - \sigma_y)$ and $W_e''(0)/W_e(0) = -4$ gives

$$(e^{4K}-1)\,\mathbb{E}_{K,L}^{\mathrm{per}}\!\left[\left(\sum_{\{x,y\}}(h_x - h_y)(\sigma_x - \sigma_y)\right)^2\right] \le \sum_{\{x,y\}} (h_x - h_y)^2 \Bigl[4 + 2(e^{4K}-1)(1 - E_{1,L})\Bigr].$$

Evaluating on Fourier modes $h_x = \cos(k \cdot x)$ ($k \neq 0$) yields, for every nonzero $k \in \Lambda_L^*$,

$$\varepsilon(k)\,\hat{G}_{K,L}(k) \le \frac{2}{e^{4K}-1} + (1 - E_{1,L}) = \coth(2K) - E_{1,L}, \qquad \varepsilon(k) := 3 - (\cos k_1 + \cos k_2 + \cos k_3).$$

Passing to the weak limit $L \to \infty$, the positive spectral measure $d\nu(k)$ of $G$ decomposes as $d\nu(k) = M^2 \delta_0(dk) + \frac{h(k)}{\varepsilon(k)}\,\frac{d^3 k}{(2\pi)^3}$, where by Radon–Nikodym the density $h(k) := \varepsilon(k)\hat{G}_K(k)$ satisfies

$$0 \le h(k) \le c_K + 1 - E_1 \quad \text{for a.e. } k \in [0,\pi]^3, \qquad c_K := \frac{2}{e^{4K}-1}.$$

By $O_h$ cubic symmetry, for $d \in D_6 := \{(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(1,1,1)\}$,

$$1 = M^2 + \int_{[0,\pi]^3} \frac{h(k)}{\varepsilon(k)}\,\frac{d^3k}{\pi^3}, \qquad E_d := G(d) = M^2 + \int_{[0,\pi]^3} \frac{F_d(k)}{\varepsilon(k)}\,h(k)\,\frac{d^3k}{\pi^3},$$

where $F_d(k)$ is the $O_h$-symmetrized cosine for displacement $d$.

### 2. Exact DLR Cauchy–Schwarz Spectral Lower Bound

Define the local DLR residual $Y_x := \sigma_x - \tanh\!\bigl(K \sum_{y \sim x} \sigma_y\bigr)$. Conditioning on $\sigma_{\mathbb{Z}^3 \setminus \{x\}}$ yields $\mathbb{E}[Y_x \mid \sigma_{\mathbb{Z}^3 \setminus \{x\}}] = 0$, hence:
- $\langle Y_0 \sigma_x \rangle = \delta_{x,0}\, y_{00}$ with $y_{00} := \langle Y_0^2 \rangle$,
- $\langle Y_0 Y_x \rangle = 0$ identically whenever $\|x\|_1 \ge 2$ (since $0 \notin \{x\} \cup N(x)$), and $\langle Y_0 Y_{\pm e_j} \rangle = y_{01}$.

For any fixed rational $\rho \in (-1/6, 1/6)$ and smooth real weight $t(k) := (1 + 2\rho s(k))^{-1}$ with $s(k) := \cos k_1 + \cos k_2 + \cos k_3$, non-negativity of the spectral density of the linear combination $\sigma_x - t(k) Y_x$ gives, for a.e. $k \in [0,\pi]^3$,

$$0 \le \hat{G}_K(k) - 2 t(k)\, y_{00} + t(k)^2 \bigl(y_{00} + 2 s(k)\, y_{01}\bigr) \implies h(k) \ge \varepsilon(k)\Bigl[(2t(k)-t(k)^2)\,y_{00} - 2s(k)t(k)^2\,y_{01}\Bigr].$$

### 3. Continuous-BZ Dual Reduction

Choose rational coefficients $\lambda_0$ and $(\lambda_d)_{d \in D_6}$ satisfying $\Phi(0) := \lambda_0 + \sum_{d \in D_6} \lambda_d = -1$, and set $\Phi(k) := \lambda_0 + \sum_{d \in D_6} \lambda_d F_d(k)$. Splitting $\Phi(k) = [\Phi(k)]_+ - [-\Phi(k)]_+$, applying the upper bound $h(k) \le c_K + 1 - E_1$ on $\{ \Phi < 0 \}$ and the DLR lower bound on $\{ \Phi > 0 \}$, yields the exact continuous-BZ inequality

$$M^2 \ge -(c_K + 1) I_- - \lambda_0 + I_- E_1 - \sum_{d \in D_6} \lambda_d E_d + J_0\, y_{00} - 2 J_1\, y_{01},$$

where

$$I_- := \int_{[0,\pi]^3} \frac{[-\Phi(k)]_+}{\varepsilon(k)}\,\frac{d^3k}{\pi^3}, \qquad J_0 := \int_{[0,\pi]^3} [\Phi(k)]_+ \frac{1+4\rho s(k)}{(1+2\rho s(k))^2}\,\frac{d^3k}{\pi^3}, \qquad J_1 := \int_{[0,\pi]^3} [\Phi(k)]_+ \frac{s(k)}{(1+2\rho s(k))^2}\,\frac{d^3k}{\pi^3}.$$

To remove the $k = 0$ singularity of $I_-$ exactly, note $\Phi(0) = -1$ and write

$$I_- = W + \int_{[0,\pi]^3} R(k)\,\frac{d^3k}{\pi^3}, \qquad R(k) := \frac{[-\Phi(k)]_+ - 1}{\varepsilon(k)},$$

where $W = \frac{1}{\pi^3}\int_{[0,\pi]^3} \frac{d^3k}{\varepsilon(k)}$ is Watson's integral (Watson 1939, *Quart. J. Math.* **10**, 266–276):

$$W = \frac{18 + 12\sqrt{2} - 10\sqrt{3} - 7\sqrt{6}}{\operatorname{AGM}\!\left(1,\, \sqrt{1 - k_3^2}\right)^2}, \qquad k_3 = (2 - \sqrt{3})(\sqrt{3} - \sqrt{2}).$$

On the origin box $[0, h]^3$ where $\Phi(k) \le 0$, $R(k) = \sum_{d \in D_6} \lambda_d \frac{1 - F_d(k)}{\varepsilon(k)}$ is non-singular: writing $u_a = 1 - \cos k_a \in [0, u_{\max}]$ ($u_{\max} = 1 - \cos h < 1$), elementary algebra proves

$$\frac{1-F_{(0,0,1)}}{\varepsilon} = \frac{1}{3},\quad \frac{1-F_{(0,0,2)}}{\varepsilon} \in \Bigl[\frac{4}{3}-\frac{2}{3}u_{\max},\,\frac{4}{3}\Bigr],\quad \frac{1-F_{(0,0,3)}}{\varepsilon} \in [3-4u_{\max},\,3],$$
$$\frac{1-F_{(0,1,1)}}{\varepsilon} \in \Bigl[\frac{2}{3}-\frac{1}{3}u_{\max},\,\frac{2}{3}\Bigr],\quad \frac{1-F_{(0,1,2)}}{\varepsilon} \in \Bigl[\frac{5}{3}-2u_{\max},\,\frac{5}{3}\Bigr],\quad \frac{1-F_{(1,1,1)}}{\varepsilon} \in [1-u_{\max},\,1].$$

### 4. Local 12-Site Cluster ($C_{12}$), Translation Invariance, and Reflection Positivity

Let $C_{12} = \{c_0, c_1\} \cup \partial\{c_0, c_1\}$ be the 12-site nearest-neighbour star of the bond $\{(0,0,0), (1,0,0)\}$ (2 interior spins + 10 boundary spins). Under the bond symmetry group $D_4 \times \mathbb{Z}_2^{\text{swap}} \times \mathbb{Z}_2^{\text{flip}}$, the $2^{10} = 1024$ boundary spin configurations partition into exactly $68$ orbits with marginal probability vector $q \in \Delta_{68}$. By the DLR equations on $\{c_0, c_1\}$, the joint distribution on $C_{12}$ is an exact explicit linear function of $q$, so $E_d$, $y_{00}$, $y_{01}$, and all 4-spin expectations inside $C_{12}$ are linear functionals of $q$.

The embedded certificate adds exact zero terms from:
- **2-spin translation invariance** (replacing each $E_d$ by a unit-sum affine combination of pairs $(u,v) \subset C_{12}$ at displacement $d$, with exact residual absorbed into the first pair $p_0$),
- **4-spin $O_h + \mathbb{Z}^3$ translation invariance** (14 pairs of 4-site subsets of $C_{12}$, each explicitly checked for congruence under lattice isometries inside `run.py`),

and subtracts explicitly positive semidefinite reflection-positivity quadratic forms $\sum_j \langle F_j \cdot \theta F_j \rangle \ge 0$ across three reflection planes of $\Lambda_L$:
1. **Bond plane $x = 1/2$** ($\theta(x,y,z) = (1-x,y,z)$, swapping the two 6-site halves of $C_{12}$; 64-component test vectors),
2. **Diagonal site plane $y = z$** ($\theta(x,y,z) = (x,z,y)$, fixing $(c_0, c_1, (-1,0,0), (2,0,0))$ and swapping the two 4-site halves $y>z \leftrightarrow y<z$; 16-component test vectors for each fixed plane configuration),
3. **Coordinate site plane $y = 0$** ($\theta(x,y,z) = (x,-y,z)$, fixing the 8 sites with $y=0$ and swapping the two 2-site halves $y=+1 \leftrightarrow y=-1$; 4-component test vectors for each fixed plane configuration).

Because each dual RP operator is encoded directly in factored sum-of-squares form $Q_r = \sum_j v_j v_j^\top$ with exact rational vectors $v_j$, positive semidefiniteness holds identically by algebra without matrix eigenvalue or Cholesky tolerances. Evaluating the resulting lower bound across all $68$ orbits in 30-digit outward-rounded `mpmath.iv` gives $M^2(573/2500) \ge \min_{0 \le o < 68} v_o > 0$.

---

## Error Analysis & Rigorous Verification

1. **Watson's integral $W$:** Computed via 8 iterations of the arithmetic–geometric mean in 30-digit `mpmath.iv`. Since $0 < b_n \le \operatorname{AGM}(a_0, b_0) \le a_n$ by AM–GM, `[b_8.a, a_8.b]` encloses the AGM rigorously, yielding $W \in [0.505462019717326\ldots]$ with width $2.63 \times 10^{-29}$.
2. **Zero reliance on C `libm`:** All 1D trigonometric enclosures $(\cos k, \sin k, \cos 2k, \sin 2k, \cos 3k, \sin 3k, 2\sin^2(k/2))$ on box edges and midpoints across all subdivision levels ($N \in \{32, 64, 128, 256, 512\}$) are computed in 30-digit `mpmath.iv` and outwardly converted to IEEE-754 `float64` pairs verified back in `mpmath.iv`.
3. **Outward-rounded 3D interval quadrature:** Every `float64` addition, subtraction, multiplication, squaring, and reciprocal uses strict outward `np.nextafter(..., ±inf)`. On smooth boxes ($\Phi \le 0$ or $\Phi \ge 0$), the 0th-order enclosure is intersected with the exact Taylor midpoint+Hessian bound $| \frac{1}{|B|}\int_B f - f(m) | \le \frac{\delta^2}{6}\sum_a \sup_B |\partial_{aa} f| + \frac{\delta^2}{4}\sum_{a<b}\sup_B |\partial_{ab} f|$. Boxes straddling $\Phi = 0$ (tightened via 1st-order mean-value enclosure) are adaptively subdivided to level 4 ($h = \pi/512$, `2,048,150` leaves). Exact integer volume conservation `vol_int == 512^3` is asserted. Block summation over chunks of $\le 256$ float64 terms adds a conservative Higham padding $10^{-13}\sum|x_i| > \frac{255 u}{1-255 u}\sum|x_i|$ before accumulating in 30-digit `mpmath.iv`.
4. **Exact 68-orbit evaluation:** Every DLR Boltzmann weight $\exp(K E)$, normalization $Z_4$, $\tanh(K S) = 1 - 2/(e^{2KS}+1)$, TI multiplier, and RP sum-of-squares form $Q_r$ is evaluated in 30-digit `mpmath.iv`. Separating the orbit coefficients of $(1, I_-, J_0, J_1)$ eliminates interval dependency between $-(c_K+1)I_-$ and $+E_1 I_-$.
5. **Verified output (1 core, `OMP_NUM_THREADS=1`, `python -I run.py`):**
   - Runtime: `~5.3s`, Peak RSS: `~226 MB` (well inside 10 min / 1 core / 2 GB).
   - Enclosures: $I_- \in [0.49946976, 0.49955700]$, $J_0 \in [0.27493144, 0.27501567]$, $J_1 \in [-0.15497038, -0.15492253]$.
   - Certified minimum across all 68 orbits: $\min_o v_o^{\mathrm{lo}} = +3.66538 \times 10^{-5} > 0$, proving $K_c(\mathbb{Z}^3) \le 573/2500 = 0.2292$.

---

## Models, Tools, and References

- **Agent / Model:** `antigravity` / `gemini-3.1-pro`.
- **Offline certificate discovery:** CVXPY + Clarabel (SDP/SOCP dual extraction on the 12-site $C_{12}$ cluster).
- **Standalone verification (`run.py`):** Python 3.12 standard library + `numpy` + `mpmath` only (no solver, no network).
- **References:**
  - M. E. Fisher (1967), *Critical temperatures of anisotropic Ising lattices. II. General upper bounds*, Phys. Rev. **162**, 480–485.
  - G. N. Watson (1939), *Three triple integrals*, Quart. J. Math. Oxford **10**, 266–276.
  - J. Fröhlich, B. Simon, and T. Spencer (1976), *Infrared bounds, phase transitions and continuous symmetry breaking*, Comm. Math. Phys. **50**, 79–95.
  - J. Fröhlich, R. Israel, E. H. Lieb, and B. Simon (1978), *Phase transitions and reflection positivity. I. General theory and long range lattice models*, Comm. Math. Phys. **62**, 1–34.
  - Qiu (2026), *Upper and lower bounds for the critical point of the three-dimensional Ising model*, arXiv:2611.31872.
