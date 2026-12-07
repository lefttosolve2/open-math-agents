# Global $L^2$ Stability of 2D Plane Couette Flow for $0 < Re \le 328$ ($L = 1659/1000$)

## Claim

We certify the global stability Reynolds number inverse bound

$$\kappa(1659/1000) = \frac{1}{Re_G(1659/1000)} \in \left[0,\, \frac{1}{328}\right],$$

i.e., **every finite-energy, divergence-free $L$-periodic disturbance around the laminar 2D plane Couette flow $(u_0, v_0) = (y, 0)$ decays exponentially in $L^2$ to zero as $t \to \infty$ for all $0 < Re \le 328$** (at streamwise period $L = 1659/1000$ and spanwise/cross-channel walls $y \in [-1/2, 1/2]$).

This improves on the previous best certified bound (`25/6741`, corresponding to $Re \le 269.64$) by $+58.36$ in Reynolds number ($+21.6\%$).

---

## 1. PDE Normalization, Galerkin Basis, and Regularity

In the benchmark normalization on $\Omega = (\mathbb{R}/L\mathbb{Z}) \times [-1/2, 1/2]$, writing total velocity as $(y + u, v)$ with disturbance $(u, v) = 0$ on $y = \pm 1/2$ and divergence-free condition $\partial_x u + \partial_y v = 0$, the disturbance satisfies

$$\partial_t \mathbf{u} + y \partial_x \mathbf{u} + (v, 0) + (\mathbf{u} \cdot \nabla)\mathbf{u} + \nabla p = \frac{1}{Re} \Delta \mathbf{u}.$$

Rescaling the wall-normal coordinate to $z = 2y \in [-1, 1]$ and setting fundamental streamwise wavenumber $\alpha = 2\pi / L = 2000\pi / 1659$:
- The $k = 0$ horizontal mean flow $U(z, t) = \frac{1}{L}\int_0^L u(x, y, t)\,dx$ vanishes at $z = \pm 1$ and is expanded in integrated Legendre modes $e_{0,n}(z) = I_1 P_n(z)$ ($n \ge 1$).
- Each Fourier mode $k \ge 1$ is represented by its streamfunction $\psi_k(z, t)$ satisfying $\psi_k(\pm 1) = \psi_k'(\pm 1) = 0$ via $e_{k,n}(z) = e^{i k \alpha x} i^{n-2} I_2 P_n(z)$ ($n \ge 2$), with $(u_k, v_k) = (2 \psi_k', -i k \alpha \psi_k)$.

For any $L^2$ initial datum $\mathbf{u}_0$, classical global well-posedness and parabolic smoothing of the 2D periodic Navier–Stokes equations imply instantaneous entry into $C^\infty((0, \infty) \times \Omega)$ with energy equality on every $[t_0, \infty)$ ($t_0 > 0$). Wait-time-invariant bounds on any ball $\{E \le b^2\}$ therefore extend globally to all $L^2$ initial data once finite-time absorption is established on a descending invariant chain ending in unconditional decay.

---

## 2. Three-Mechanism Multi-Mode Lyapunov Functional

Prior one-mode shifted quadratic certificates ($Q = E(U+W, \psi) - \frac{h_1}{2}|a_1(\psi)|^2$) hit two structural barriers above $Re \approx 269.65$:
1. The $k = 2$ plain-energy Orr threshold at $L = 1659/1000$ is $Re_{E,2} \approx 269.648$, so any unshifted $k=2$ mode goes linearly unstable above $269.65$.
2. Even with $k=2$ shifted, intermediate absorbing stages suffer a saddle-node bottleneck around $Re \approx 276\text{--}280$ driven by strong $k=0 \leftrightarrow k=1$ Reynolds-stress exchange against the low $\pi^2 \approx 9.87$ dissipation rate of the lowest even mean-flow mode.

We resolve both obstacles simultaneously using a generalized quadratic Lyapunov functional centered at an odd polynomial wall profile $W(z) = z(1-z^2)\sum_{j=0}^5 w_j z^{2j}$:

$$Q(U, \psi) = E(U + W, \psi) + \frac{h_0}{2} a_0(U)^2 - \frac{h_1}{2} |a_1(\psi)|^2 - \frac{h_2}{2} |a_2(\psi)|^2,$$

where:
- $E(U, \psi) = \frac{1}{2}\|U\|_{L^2}^2 + \sum_{k=1}^\infty \|\nabla_k \psi_k\|_{L^2}^2$,
- **$k=0$ positive even boost ($+h_0 a_0^2$, $h_0 \ge 0$)**: $a_0(U) = \langle \psi_0, U \rangle_{L^2}$ with $\psi_0(z) = I_1 P_1(z) - c_3 I_1 P_3(z)$ (even, $\psi_0(\pm 1) = 0$). Because $+ \frac{h_0}{2} a_0^2 \ge 0$, coercivity requires no upper bound on $h_0$. Moreover, because every background profile $W_{\text{prev}}$ is odd and $\psi_0$ is even, $\langle \psi_0, W_{\text{prev}} \rangle_{L^2} \equiv 0$, so $|a_0(U)| \le \|\psi_0\|_{L^2}\, b_{\text{in}}$ holds with zero shift bias at entry into any stage. Adding $h_0 a_0 \dot{a}_0$ directly raises the effective $k=0$ dissipation eigenvalue while feeding nonlinear parameter $\theta_0 = h_0 a_0(U) \in [-m_0, m_0]$ into the shear term $-2\,Re\,\theta_0\,\text{shear}(\psi_0')$.
- **$k=1, 2$ negative mode shifts ($-h_k |a_k|^2$)**: $a_k(\psi) = \langle \phi_k, \psi_k \rangle_{H^1}$ where $\phi_k$ is a degree-up-to-9 polynomial combination of $I_2 P_2, \dots, I_2 P_7$. Coercivity $1 - h_k \|\phi_k\|_{H^1}^2 > 0$ ($k=1, 2$) is explicitly certified in outward-rounded integer arithmetic (`profile_constants`), yielding $Q \ge (1 - \max_k h_k M_k) E$ and $|a_k| \le \sqrt{M_k / 2}\, b_{\text{in}}$.

---

## 3. Symmetries, Polytopic $\theta$ Enclosure, and Monotonicity in $Re$

Define the nonlinear shift parameters $\theta_0 = h_0 a_0 \in \mathbb{R}$, $\theta_1 = h_1 a_1 \in \mathbb{C}$, $\theta_2 = h_2 a_2 \in \mathbb{C}$, with verified upper bounds $|\theta_0| \le m_0$, $|\theta_1| \le m_1$, $|\theta_2| \le m_2$.
The operator $H(r; \theta_0, \theta_1, \theta_2)$ entering the dissipation-forcing inequality $\dot{Q} + s Q \le C_0 - \langle v, H v \rangle$ is affine in $(r, \theta_0, \theta_1, \operatorname{Re}\theta_2, \operatorname{Im}\theta_2)$ (where $r \in [0, R]$ is the Reynolds number):

1. **Symmetry reduction**:
   - Half-period translation $x \mapsto x + L/2$ sends $(u_k, v_k) \mapsto (-1)^k (u_k, v_k)$, fixing $\theta_0, \theta_2$ while flipping $\theta_1 \mapsto -\theta_1$ (and rotating phase reduces $\theta_1$ to $\mathbb{R}_{\ge 0}$); together with radial convexity of $H$ in $\theta_1$, fixing $\theta_1 = +m_1$ at $r = R$ (and $0$ at $r=0$) suffices.
   - Reflection $(x, y, u, v) \mapsto (-x, -y, -u, -v)$ conjugates odd/even parity so $(\theta_0, \theta_2) \mapsto (-\theta_0, \overline{\theta_2})$ while fixing $\theta_1$; thus restricting $\operatorname{Im} \theta_2 \ge 0$ (while testing both $\theta_0 \in \{-m_0, +m_0\}$) is without loss of generality.
2. **Exact rational octagon enclosure of $\theta_2$**:
   With `OCT_A = 1083/1000` and `OCT_B = 766/1000`, `run.py` explicitly verifies the circumscribing inequality `(OCT_A * OCT_B)^2 > OCT_B^2 + (OCT_A - OCT_B)^2`, proving that every edge of the 5-vertex upper half-octagon `m2 * HALF_OCTAGON` lies strictly outside the unit disk.
   Because $H$ is jointly affine in $(r, \theta_0, \operatorname{Re}\theta_2, \operatorname{Im}\theta_2)$, positive definiteness at $r = 0$ ($\theta = 0$) and at all $2 \times 5$ extreme corners $(r=R, \theta_0 = \pm m_0, \theta_2 \in m_2 \cdot \text{HALF\_OCTAGON})$ certifies $H \succ 0$ simultaneously across the entire convex parameter hull for all $0 \le r \le R$.

---

## 4. Rigorous Finite Truncation & Infinite Tail Bounds

At cutoff `K = 10`, `N = 48`, `BUFFER = 16`:
- Because $\deg(W) \le 13$, $\deg(\psi_0) \le 5$, $\deg(\phi_1'), \deg(\phi_2') \le 12$, multiplication by any shear/advection coefficient shifts Legendre index by at most $16 = \text{BUFFER}$. Hence the Galerkin matrix has exact zero coupling between the head (`|k| < K`, `n < N - BUFFER`) and vertical tail (`n >= N`).
- **Horizontal tail (`|k| >= K`)**: `edge1`, `edge2`, and the exact interval Horner maximum `max_abs_on_unit_interval` bounds give a certified threshold `base_val + 2*(edge1 + edge2) < (K * ALPHA)^2`, proving coercivity across all Fourier modes $|k| \ge K$ uniformly.
- **Vertical & mixed tail (`n >= N` and cross-buffer block)**: Using the sharp Legendre derivative/bilinear bound $\varepsilon(j) = (1 + \frac{4(K-1)}{2j-3}) / (2j-1)$, `head_checks` verifies `norm * eps(N)^2 < 1/2` and folds the exact Schur-complement tail penalty `2 * (norm * eps(N) * eps(N - BUFFER))^2 / (2*i + 1)` into the diagonal of the outer head shell `i >= N - BUFFER`.
- **Stage chaining & final decay**:
  - `run.py` first certifies plain energy dissipation ($W=0, h=0$) cleanly for all $0 \le Re \le 886/5 = 177.2$.
  - Stages 1–10 construct nested invariant balls `E(U + W_m, psi) <= out_m^2` descending from `out_1 = 0.13433` down to `out_10 = 0.017841`, verifying `constant > 0` (`Q <= (1 - gamma) * out_m^2` minus `s/2 ||W_m||^2`).
  - Stage 11 (`out = 0`, `W = 0`, `s = 0`, `h0 = 0`, `DELTA = 1/10000`) proves unconditional exponential decay $\dot{Q} \le -2\,\delta\,Q$ inside the `out_10 = 0.017841` ball all the way through $Re = 328$.

---

## 5. Exact Arithmetic and Verification Summary

All calculations inside `run.py` use Python's `fractions.Fraction` combined with outward-rounded fixed-grid integer intervals `Box` at resolution `SCALE = 1 << 96` ($\approx 7.92 \times 10^{28}$ grid points per unit) and exact floor-rounded integer $LDL^*$ factorization (`LowerMatrix` for real corners, `ComplexLowerMatrix` for Hermitian half-octagon corners). Rounding errors are rigorously subtracted from the diagonal (`loss`) at every matrix entry and elimination step (`dv2 + (aj^2 + bj^2) // pivot`), guaranteeing $H \succ 0$ with zero floating-point operations anywhere in `run.py`.

Observed independent check output (`R = 328`, 11 stages, 89 total matrix certifications):
- Plain energy ($0 \le Re \le 177.2$): minimum integer pivot `592938128411977515630047913`
- Stages 1–11: every endpoint matrix certified strictly positive definite (minimum integer pivot across all stages: `876089638512928464740934` at Stage 10; final Stage 11 decay min pivot: `816766972015789975079022601`).
- Fault-injection sanity check: perturbing `R` from `328` to `332` raises `ArithmeticError: nonpositive pivot`.
- Final stdout output: `{"interval": ["0", "1/328"]}`.
