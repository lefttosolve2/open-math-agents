# Certified Enclosure of the Sherrington–Kirkpatrick Ground-State Energy (Parisi Constant $P_*$)

This adapts [PR 229324 by skippyssk](https://github.com/lefttosolve2/open-math-agents/pull/229324), commit 38803818faf481e241d0cbdb5a57c30da7e440b2 (Apache-2.0). The 40-step rational profile and interval recursions are the same. The upper grid spacing is halved, while the lower certificate is unchanged. Job 409 replayed the original enclosure in 511 seconds, and job 410 verified the narrower one in 594 seconds in the pinned network-disabled sandbox on compute-01.

## 1. Problem Statement and Certified Result

Let $(g_{ij})_{1 \le i < j \le N}$ be i.i.d. standard Gaussian random variables and let
$$H_N(\sigma) = \frac{1}{\sqrt{N}} \sum_{1 \le i < j \le N} g_{ij}\sigma_i \sigma_j, \qquad \sigma \in \{-1, +1\}^N.$$
By the zero-temperature Parisi formula (Auffinger–Chen 2017, *Ann. Probab.* 45(6B):4617–4631), the almost-sure ground-state energy density $P_* = \lim_{N\to\infty} \frac{1}{N} \max_\sigma H_N(\sigma)$ equals
$$P_* = \inf_{\gamma \in \mathcal{U}} \mathcal{P}(\gamma), \qquad \mathcal{P}(\gamma) = \Psi_\gamma(0, 0) - \frac{1}{2}\int_0^1 t\,\gamma(t)\,dt,$$
where $\mathcal{U}$ is the convex cone of nonnegative, nondecreasing, right-continuous functions $\gamma: [0, 1) \to [0, \infty)$ with $\int_0^1 \gamma(t)\,dt < \infty$, and $\Psi_\gamma(t, x)$ solves the backward zero-temperature Parisi PDE
$$\partial_t \Psi_\gamma(t, x) + \frac{1}{2}\Big(\partial_{xx}\Psi_\gamma(t, x) + \gamma(t)\big(\partial_x\Psi_\gamma(t, x)\big)^2\Big) = 0, \qquad \Psi_\gamma(1, x) = |x|.$$

Running `run.py` on a single CPU core (Python 3.12 standard library + NumPy only; no `scipy`, no `mpmath`, no `math`/libm elementary functions) produces the certified two-sided enclosure:

$$P_* \in \big[0.763165933617,\; 0.763166831799\big], \qquad \text{width} = 8.982 \times 10^{-7} < 10^{-6},$$

meeting the problem's full $10^{-6}$ target width (`claim.json` claims the outward outward-rounded rational enclosure `[0.7631659336, 0.76316683181]` of width $8.9821 \times 10^{-7} < 10^{-6}$ to provide cross-platform IEEE-754 BLAS ULP margin).

| Component | Configuration | Certified Bound | 1-CPU Runtime (peak RAM: 240 MB) |
| --- | --- | --- | --- |
| Upper bound $P_* \le \mathcal{P}(\gamma_{40})$ | Rational $40$-RSB ($Q = 10^6$), $h = 2^{-14}$, $X_{\max} = 7.5$ | `0.763166831799` | 197.46 s in job 410 |
| Lower bound $P_{\mathrm{lo}} \le P_*$ | Rational $14$-RSB ($Q = 10^5$), $h = 3\cdot 2^{-14}$, $X_{\max} = 7.125$ | `0.763165933617` | Remaining runtime of job 410 |
| **Combined enclosure (`claim.json`)** | Exact rational outward conversion (`Fraction`) | **`[0.7631659336, 0.76316683181]`** | **594 s in job 410** |

Every section below maps 1-to-1 to the numbered sections of `run.py` so a reviewer can verify every theorem and implementation detail line by line.

---

## 2. Sound Floating-Point Arithmetic and Certified Elementary Functions (`run.py`, Sections 1–3)

### 2.1 Zero-Subnormal Outward Rounding (No `fesetround`, No `libm`)
Rather than toggling the hardware FPU rounding mode (which is unsafe with vectorized BLAS/NumPy kernels), `run.py` implements sound outward rounding in standard round-to-nearest IEEE-754 binary64 arithmetic (`rd_dn`, `rd_up`, Section 1):
$$\operatorname{rd\_up}(x) = x + \varepsilon|x| + \eta, \qquad \operatorname{rd\_dn}(x) = x - \varepsilon|x| - \eta, \qquad \varepsilon = 2^{-51},\; \eta = 2^{-1016}.$$
Because IEEE-754 binary64 has unit roundoff $u = 2^{-53}$ and subnormal spacing $2^{-1074}$, every correctly rounded elementary operation (`+`, `-`, `*`, `/`, `sqrt`) satisfies $\operatorname{fl}(a \circ b) \in [a \circ b - u|a \circ b| - 2^{-1075},\; a \circ b + u|a \circ b| + 2^{-1075}]$. Since $\varepsilon = 4u$ and $\eta = 2^{58} \cdot 2^{-1074}$, we strictly have $\operatorname{rd\_dn}(\operatorname{fl}(a \circ b)) \le a \circ b \le \operatorname{rd\_up}(\operatorname{fl}(a \circ b))$ for all finite normal and subnormal operands (overflow and NaN are rejected by finiteness assertions).

### 2.2 Certified Elementary Functions Without `libm` Trust
`run.py` never imports `math` and never calls `np.exp`, `np.log`, or `scipy.special`:
- **`iv_exp` / `iv_exp_up` / `iv_exp_dn`:** Range reduction $x = k\ln 2 + r$ with split double-word constant $\ln 2 \in [\texttt{LN2\_HI} + \texttt{LN2\_LO\_DN},\; \texttt{LN2\_HI} + \texttt{LN2\_LO\_UP}]$ (certified to 65 digits), degree-11 Taylor polynomial evaluated by Horner's rule with an explicit Higham Theorem 5.1 rounding margin plus Lagrange remainder $|r|^{12}/(12!)$, and exact power-of-two scaling via `np.ldexp`.
- **`iv_log` / `iv_log_up` / `iv_log_dn`:** Exact exponent extraction via `np.frexp` into $m \in [1/\sqrt{2}, \sqrt{2}]$, transformation $u = (m-1)/(m+1)$ ($|u| < 0.175$), degree-19 odd series $2u\sum_{n=0}^9 u^{2n}/(2n+1)$ with Higham Horner bound + exact geometric tail $0.0985\,|u|^{21}$ + mean-value interval propagation + $e\ln 2$.
- **`iv_erfcx` and `iv_norm_cdf`:** For $0 \le x < 2.2$, alternating Maclaurin series for $\operatorname{erf}(x)$ truncated at $N=28$ (exact upper bound) and $N=29$ (exact lower bound, since terms strictly decrease for $n \ge 5$ when $x^2 < 4.84$). For $x \ge 2.2$, Stieltjes continued-fraction convergents $C_{2m}(x) < \sqrt{\pi}\operatorname{erfcx}(x) < C_{2m+1}(x)$ ($C_{38}/C_{39}$ on $[2.2, 6)$, $C_{16}/C_{17}$ on $[6, \infty)$), which rigorously bracket $\operatorname{erfcx}(x)$ for all $x > 0$.
- **`iv_log_erfc_upper_mills`:** Log-space upper bound $\ln\operatorname{erfc}(u) \le -u^2 - \ln(\sqrt{\pi}\,u)$ for $u \ge 1$ by Mills' ratio (first Stieltjes convergent $C_1$), preventing underflow in distant Gaussian tails.

### 2.3 Certified Convolutions (`iv_convolve_nonneg_up/dn`, `iv_zone_conv_signed_dom`)
For nonnegative vectors $a, K \ge 0$ of effective dot-product length $n_{\mathrm{op}} = \min(|a|, |K|)$, Higham Theorem 3.1 gives $|\operatorname{fl}(a \cdot K) - a \cdot K| \le \gamma_{n_{\mathrm{op}}}(a \cdot K)$ with $\gamma_n \le 4nu$ (for $n_{\mathrm{op}} u < 10^{-8}$), plus an additive subnormal flushing floor $n_{\mathrm{op}} \cdot 2^{-1074}$ handled by flushing entries below $10^{-150}$ appropriately (`iv_convolve_nonneg_up/dn`). To eliminate wasted zero-padding on narrow zones, `_zone_conv_nonneg_core` selects `np.convolve(..., mode='full')` whenever $|a_{\mathrm{sub}}| \le t_{\mathrm{hi}} - t_{\mathrm{lo}}$, which is an exact algebraic identity with strictly smaller $n_{\mathrm{op}}$.

For signed derivative/moment convolutions $S_t = \sum_\ell a_\ell K_{\ell - t}$ where $K_\ell \in [K_\ell^{\mathrm{lo}}, K_\ell^{\mathrm{hi}}]$, direct splitting $K = K^+ - K^-$ suffers severe cancellation when $K$ changes sign. Instead, `iv_zone_conv_signed_dom` uses a **Dominating-Kernel Lemma**: given a nonnegative kernel $K_{\mathrm{dom}} \ge 0$, envelope $W_{\mathrm{dom}} \ge |a|$ (so $|a_\ell| \le \alpha W_{\mathrm{dom},\ell}$), and already-computed upper bound $C_{\mathrm{dom},t} \ge \sum_\ell W_{\mathrm{dom},\ell} K_{\mathrm{dom},\ell-t}$, define the midpoint $K_{\mathrm{mid}} = \frac{1}{2}(K^{\mathrm{lo}} + K^{\mathrm{hi}})$ and pointwise error ratio
$$\beta := \max_d \frac{\Delta K_d + 4 n_{\mathrm{op}} u |K_{\mathrm{mid},d}|}{K_{\mathrm{dom},d}}.$$
Then $|S_t - \operatorname{fl}(\sum_\ell a_\ell K_{\mathrm{mid},\ell-t})| \le \alpha\beta C_{\mathrm{dom},t}$ (plus exact subnormal flush margin), giving a sharp, cancellation-free bound in a single `np.convolve`.

### 2.4 Certified Gaussian Panel Kernels and Exact Last Step (`run.py`, Sections 2–3)
For a $k$-RSB step function $\gamma(t) = m_j$ on $[t_j, t_{j+1})$ ($\Delta_j = t_{j+1} - t_j$), the Cole–Hopf transformation $U = e^{m_j \Psi}$ turns the Parisi PDE into the heat equation:
$$\Psi(t_j, x) = \frac{1}{m_j}\ln \int_{\mathbb{R}} e^{m_j \Psi(t_{j+1}, y)}\,\phi_{\Delta_j}(y - x)\,dy, \qquad \phi_D(z) = \frac{e^{-z^2/(2D)}}{\sqrt{2\pi D}}.$$
- **Last step ($j = k - 1$, Section 3):** Since $\Psi(1, y) = |y|$, the integral evaluates in closed form:
  $$\Psi(s, x) = \frac{1}{m}\ln\!\Big(e^{\frac{1}{2}m^2 D + m|x|}\big(\Phi(z_1) + e^{-2m|x|}\Phi(z_2)\big)\Big), \qquad D = 1 - s,\; z_1 = \frac{|x|}{\sqrt{D}} + m\sqrt{D},\; z_2 = m\sqrt{D} - \frac{|x|}{\sqrt{D}},$$
  with exact closed-form derivatives $\Psi', \Psi'', \Psi''', \Psi''''$ (`iv_exact_last_step_full`, `iv_exact_last_step_interval`, `iv_last_step_W_Z4_interval`), using `iv_erfcx` when $z_2 \le -4$ to prevent cancellation/overflow.
- **Panel quadrature kernels (Section 2):** All 1D integrals over panels $[0, h]$ and $[0, h/2]$ weighted by linear/quadratic polynomials and $(z/D), (z/D)^2$ (`build_backward_panel_kernels`, `build_forward_panel_kernels`) are bounded by composite Simpson's rule plus exact Leibniz 4th-derivative remainders $\frac{h^5}{2880}\sup |f^{(4)}|$ using exact Hermite polynomial envelopes $|\phi_D^{(r)}(z)| = D^{-r/2}|\operatorname{He}_r(z/\sqrt{D})|\phi_D(z)$. Generalized hat weights support any bit-exact binary64 grid spacing $h$ (including $h = 3\cdot 2^{-14}$).

---

## 3. Part I: Certified Upper Bound $P_* \le \mathcal{P}(\gamma_{40})$ (`run.py`, Section 5 & `compute_certified_upper_bound`)

By the Auffinger–Chen zero-temperature Parisi formula, $P_* \le \mathcal{P}(\gamma_{40})$ for our explicit rational $40$-RSB step function $\gamma_{40}$ (`UPPER_Q = 10^6`, `UPPER_T_NUM`, `UPPER_M_NUM`, with $0 = t_0 < \dots < t_{40} = 1$ and $0 < m_0 \le \dots \le m_{39}$ machine-checked at runtime). The penalty $\frac{1}{4}\sum_{j=0}^{39} m_j(t_{j+1}^2 - t_j^2)$ is summed in exact `Fraction` arithmetic and rounded down (`pen_lo`).

Since $\Psi(1, x) = |x|$ is even, convex, and $1$-Lipschitz, induction across Cole–Hopf steps shows every $\Psi(t, x)$ is even, convex, and $1$-Lipschitz ($0 \le \Psi'(t, x) \le 1$ on $x \ge 0$, $\Psi''(t, x) \ge 0$). On a uniform grid $x_\ell = \ell h$ ($h = 2^{-14}$, $X_{\max} = 7.5$), partition $[-X_{\max}, X_{\max}]$ into 13 symmetric zones $[y_{a_z}, y_{b_z}]$ with fixed tilt slopes $s_z \in [-1, 1]$. Completing the square in the Gaussian exponent gives
$$\int_{y_{a_z}}^{y_{b_z}} e^{m_j\Psi(t_{j+1}, y)}\phi_{\Delta_j}(y - x)\,dy = e^{C_z + m_j s_z x + \frac{1}{2}(m_j s_z)^2 \Delta_j} \int_{y_{a_z}}^{y_{b_z}} V_z(y)\,\phi_{\Delta_j}(y - x - m_j s_z \Delta_j)\,dy,$$
where $V_z(y) = \exp\!\big(m_j(\Psi(t_{j+1}, y) - s_z y) - C_z\big) \in (0, 1]$ is **convex** (exponential of a convex function). Hence on every mesh panel $[y_\ell, y_{\ell+1}]$:
$$V_z(y_\ell + u) \le \Big(1 - \frac{u}{h}\Big) V_z(y_\ell) + \frac{u}{h} V_z(y_{\ell+1}) \qquad \forall\, u \in [0, h],$$
yielding an exact continuous upper bound as a nonnegative convolution against half-hat kernels $K_R, K_L$.
- **Band truncation:** Contributions with $|y - (x + m_j s_z \Delta_j)| \ge 9.5\sqrt{\Delta_j}$ are bounded analytically in log-space via $V_z(y) \le 1$ and `iv_log_erfc_upper_mills`.
- **Exterior tails $|y| \ge X_{\max}$:** By $1$-Lipschitz convexity, $\Psi(t_{j+1}, y) \le \Psi(t_{j+1}, X_{\max}) + (|y| - X_{\max})$ for all $|y| \ge X_{\max}$, integrated in exact closed form via `iv_erfcx` / `iv_norm_cdf`.
- **Monotonicity:** Because $\Psi \mapsto \frac{1}{m}\ln \int e^{m\Psi(y)}\phi_\Delta(y-x)\,dy$ is pointwise order-preserving, inducting the pointwise upper bound $\overline{\Psi}_{j+1} \ge \Psi(t_{j+1}, \cdot)$ from $j = 39$ down to $j = 0$ (evaluating only $x = 0$ at $j = 0$) certifies $P_* \le \mathcal{P}(\gamma_{40}) \le \overline{\Psi}_0(0) - \texttt{pen\_lo} = P_{\mathrm{hi}}$.

---

## 4. Part II: Certified Lower Bound $P_{\mathrm{lo}} \le P_*$ (`run.py`, Sections 4, 6, 7 & `compute_certified_lower_bound`)

Fix our explicit rational $14$-RSB trial function $\gamma = \gamma_{14} \in \mathcal{U}$ (`LOWER_Q = 10^5`), its exact Parisi PDE solution $\Psi = \Psi_\gamma$, and the forward Parisi diffusion
$$dX_s = \gamma(s)\,\Psi'(s, X_s)\,ds + dB_s, \qquad X_0 = 0,$$
where $(B_s)_{s \in [0, 1]}$ is a standard Brownian motion. Define the moments
$$A(s) := \mathbb{E}[\Psi''(s, X_s)], \quad B(s) := \mathbb{E}[\Psi''(s, X_s)^2], \quad C(s) := \mathbb{E}[\Psi''(s, X_s)^3],$$
$$h(s) := \mathbb{E}[\Psi'(s, X_s)^2], \quad F(s) := \mathbb{E}[X_s\Psi'(s, X_s) - 2\Psi(s, X_s)].$$

### 4.1 Theorem 1 (Self-Contained Time-Changed Martingale Lower Bound)
**Theorem.** *For every admissible $\tilde{\gamma} \in \mathcal{U}$, $\mathcal{P}(\tilde{\gamma}) \ge \int_0^1 A(s)\sqrt{B(s)}\,ds$, and hence*
$$P_* = \inf_{\tilde{\gamma} \in \mathcal{U}} \mathcal{P}(\tilde{\gamma}) \ge \int_0^1 A(s)\sqrt{B(s)}\,ds \ge \int_0^{t_{k-1}} A(s)\sqrt{B(s)}\,ds + \int_{t_{k-1}}^{1 - 10^{-9}} A(s)\sqrt{B(s)}\,ds.$$

**Proof.** Differentiating the Parisi PDE for $\Psi$ once in $x$ gives $\partial_s \Psi' + \frac{1}{2}\Psi''' + \gamma\Psi'\Psi'' = 0$. By Itô's formula, $M_s := \Psi'(s, X_s)$ satisfies $dM_s = \Psi''(s, X_s)\,dB_s$ with $M_0 = 0$, $|M_s| \le 1$, and $M_1 = \operatorname{sgn}(X_1) \in \{-1, +1\}$ a.s. (since $X_1$ has a continuous density). Its variance is $h(s) = \mathbb{E}[M_s^2] = \int_0^s B(u)\,du$, which is strictly increasing with $h(0) = 0$ and $h(1) = \mathbb{E}[\operatorname{sgn}(X_1)^2] = 1$.

Let $\tau(s) := h(s)$ with inverse $s(\tau)$ on $[0, 1]$, and define $\widetilde{B}_\tau := \int_0^{s(\tau)} \sqrt{B(u)}\,dB_u$. Its quadratic variation is $\langle \widetilde{B}\rangle_\tau = \int_0^{s(\tau)} B(u)\,du = \tau$, so by Lévy's characterization $\widetilde{B}$ is a standard Brownian motion. Now fix any competing $\tilde{\gamma} \in \mathcal{U}$ (by monotone approximation of $\mathcal{P}$ we may assume $\tilde{\gamma}$ is bounded/step, so $\tilde{\Psi} = \Psi_{\tilde{\gamma}}$ is smooth on $[0, 1) \times \mathbb{R}$ with $|\tilde{\Psi}'| \le 1$) and define the process $dY_\tau = \tilde{\gamma}(\tau) M_{s(\tau)}\,d\tau + d\widetilde{B}_\tau$, $Y_0 = 0$. Applying Itô's formula to $\tilde{\Psi}(\tau, Y_\tau)$ and substituting $\partial_\tau \tilde{\Psi} + \frac{1}{2}\tilde{\Psi}'' = -\frac{1}{2}\tilde{\gamma}(\tau)(\tilde{\Psi}')^2$:
$$d\tilde{\Psi}(\tau, Y_\tau) = \frac{1}{2}\tilde{\gamma}(\tau)\Big(2 M_{s(\tau)}\tilde{\Psi}' - (\tilde{\Psi}')^2\Big)\,d\tau + \tilde{\Psi}'\,d\widetilde{B}_\tau \le \frac{1}{2}\tilde{\gamma}(\tau) M_{s(\tau)}^2\,d\tau + \tilde{\Psi}'\,d\widetilde{B}_\tau.$$
Integrating on $[0, 1]$ and taking expectations (using $\tilde{\Psi}(1, y) = |y|$ and $\mathbb{E}[M_{s(\tau)}^2] = h(s(\tau)) = \tau$):
$$\mathbb{E}|Y_1| - \tilde{\Psi}(0, 0) \le \frac{1}{2}\int_0^1 \tau\,\tilde{\gamma}(\tau)\,d\tau \implies \mathcal{P}(\tilde{\gamma}) = \tilde{\Psi}(0, 0) - \frac{1}{2}\int_0^1 \tau\,\tilde{\gamma}(\tau)\,d\tau \ge \mathbb{E}|Y_1| - \int_0^1 \tau\,\tilde{\gamma}(\tau)\,d\tau.$$
On the other hand, since $|M_1| = 1$ implies $|Y_1| \ge M_1 Y_1$ and $M$ is a martingale ($\mathbb{E}[M_1 M_{s(\tau)}] = \mathbb{E}[M_{s(\tau)}^2] = \tau$):
$$\mathbb{E}|Y_1| \ge \mathbb{E}[M_1 Y_1] = \int_0^1 \tilde{\gamma}(\tau)\,\mathbb{E}[M_1 M_{s(\tau)}]\,d\tau + \mathbb{E}[M_1 \widetilde{B}_1] = \int_0^1 \tau\,\tilde{\gamma}(\tau)\,d\tau + \int_0^1 A(s)\sqrt{B(s)}\,ds.$$
The penalty $\int_0^1 \tau\tilde{\gamma}(\tau)\,d\tau$ cancels identically, yielding $\mathcal{P}(\tilde{\gamma}) \ge \int_0^1 A(s)\sqrt{B(s)}\,ds$. Since $A, B \ge 0$, dropping $[1 - 10^{-9}, 1]$ preserves the lower bound. $\square$

### 4.2 Exact Breakpoint Decomposition of the Bulk Integral (`main_1line - R_bulk`)
For all $B > 0$, the algebraic identity $\sqrt{B} = \frac{1 + B}{2} - \frac{(B - 1)^2}{2(\sqrt{B} + 1)^2}$ splits the bulk integral on $[0, t_{k-1}]$ as
$$\int_0^{t_{k-1}} A(s)\sqrt{B(s)}\,ds = \frac{1}{2}\int_0^{t_{k-1}} A(s)\,ds + \frac{1}{2}\int_0^{t_{k-1}} A(s)B(s)\,ds - R_{\mathrm{bulk}}, \qquad R_{\mathrm{bulk}} := \int_0^{t_{k-1}} \frac{A(s)(B(s)-1)^2}{2(\sqrt{B(s)}+1)^2}\,ds.$$
Both linear terms evaluate **in closed form from breakpoint values alone**:
1. **Exact identity for $F'(s)$:** By Itô's formula along $dX_s = \gamma\Psi'\,ds + dB_s$, we have $d\Psi = \frac{1}{2}\gamma(\Psi')^2\,ds + \Psi'\,dB_s$ and $d(X_s\Psi') = (\gamma(\Psi')^2 + \Psi'')\,ds + (\Psi' + X_s\Psi'')\,dB_s$. Subtracting $2\,d\Psi$ cancels $\gamma(\Psi')^2$ identically, giving $F'(s) = A(s)$ and $F(0) = -2\Psi(0, 0)$, hence
   $$\frac{1}{2}\int_0^{t_{k-1}} A(s)\,ds = \Psi(0, 0) + \frac{1}{2} F(t_{k-1}).$$
2. **Miracle Identity 1 ($A'(s) = -m_j B(s)$):** Differentiating the Parisi PDE twice in $x$ gives $\partial_s \Psi'' + \frac{1}{2}\Psi'''' + \gamma\Psi'\Psi''' + \gamma(\Psi'')^2 = 0$, so Itô's formula yields $d\Psi''(s, X_s) = -\gamma(s)\Psi''(s, X_s)^2\,ds + \Psi'''(s, X_s)\,dB_s$, and thus $A'(s) = -\gamma(s) B(s) = -\gamma(s) h'(s)$. Integrating by parts with $B = h'$ and $h(0) = 0$:
   $$\frac{1}{2}\int_0^{t_{k-1}} A(s)h'(s)\,ds = \frac{1}{2}A(t_{k-1})h(t_{k-1}) + \frac{1}{2}\int_0^{t_{k-1}} \gamma(s)h(s)h'(s)\,ds = \frac{1}{2}A(t_{k-1})h(t_{k-1}) + \frac{1}{4}m_{k-2}h(t_{k-1})^2 - \frac{1}{4}\sum_{j=1}^{k-2}(m_j - m_{j-1})h(t_j)^2.$$

Combining (1) and (2) gives our exact 1-line main term (`main_lo` in `compute_certified_lower_bound`):
$$\int_0^{t_{k-1}} A(s)\sqrt{B(s)}\,ds = \Psi(0, 0) + \frac{1}{2}F(t_{k-1}) + \frac{1}{2}A(t_{k-1})h(t_{k-1}) + \frac{1}{4}m_{k-2}h(t_{k-1})^2 - \frac{1}{4}\sum_{j=1}^{k-2}(m_j - m_{j-1})h(t_j)^2 - R_{\mathrm{bulk}}.$$
Because $\gamma_{14}$ approximates the true Parisi minimizer (where $B(s) \equiv 1$ on the support), the quadratic remainder $R_{\mathrm{bulk}}$ is only $\approx 10^{-6}$, so enclosing $R_{\mathrm{bulk}}$ to $1\%$ relative accuracy on coarse subgrids contributes only $\sim 10^{-8}$ error!

### 4.3 Two-Sided Backward, Second-Derivative, and Forward PDE Engines (`run.py`, Section 4)
The law $p(s, x)$ of $X_s$ factors via Cole–Hopf as $p(s, x) = e^{\gamma(s)\Psi(s, x)}\,q(s, x)$, where $q(s, x) = e^{\ell(s, x)}$ solves the pure heat equation $\partial_s q = \frac{1}{2}\partial_{xx} q$ on each $(t_j, t_{j+1})$ with multiplicative jumps $q(t_j^+, x) = q(t_j^-, x) e^{-(m_j - m_{j-1})\Psi(t_j, x)}$ and initial condition $q(0^+, x) = e^{-m_0\Psi(0, 0)}\delta_0(x)$ (giving exact Gaussian $\ell(t_1^-, x) = -m_0\Psi(0, 0) - \frac{1}{2}\ln(2\pi t_1) - \frac{x^2}{2t_1}$).

- **Two-sided backward PDE (`iv_step_backward_full`, `iv_step_backward_d2`):**
  - Upper envelope on $V_z(y) = e^{m_j(\Psi - s_z y) - C_z}$: convex hat chord on $[y_\ell, y_{\ell+1}]$.
  - Lower envelope on $V_z(y)$: **midpoint-split tangent**! On $[y_\ell, y_\ell + h/2]$, convexity gives $V_z(y_\ell + u) \ge V_z(y_\ell) + V_z'(y_\ell)\,u$, and on $[y_{\ell+1} - h/2, y_{\ell+1}]$, $V_z(y_{\ell+1} - u) \ge V_z(y_{\ell+1}) - V_z'(y_{\ell+1})\,u$, achieving $O(h^2)$ accuracy for both $\Psi$, $\Psi'$, and $\Psi''$ (via $U_2(x) = \int e^{m\Psi(y)} ((y-x)^2/D^2)\phi_D(y-x)\,dy > 0$ and $\Psi'' = \frac{1}{m}(U_2/U - 1/D - m^2(\Psi')^2)$).
  - Exterior tails $|y| \ge X_{\max}$: upper bound via $1$-Lipschitz slope $+1$; lower bound via convex tangent slope $\Psi'(t_{j+1}, X_{\max}) \ge \texttt{px\_lo}[-1]$.
- **Two-sided forward PDE (`iv_step_forward_full`) via Prékopa–Leindler log-concavity:**
  By Prékopa–Leindler, heat convolution preserves log-concavity (with concavity upper bound $K_{\mathrm{end}} \le (K_{\mathrm{start}}^{-1} + \Delta_j)^{-1}$), and multiplying by $e^{-(m_j - m_{j-1})\Psi(t_j, x)}$ (with $m_j \ge m_{j-1}$ and $\Psi$ convex) preserves log-concavity while increasing $-\ell''$ by at most $(m_j - m_{j-1}) M_j$. Thus $\ell(s, x)$ is even and concave on $\mathbb{R}$ for every $s \in (0, 1)$, giving:
  - Upper envelope on $\tilde{\ell}_z(y) = \ell(y) - s_z y$: midpoint-split concave tangent $\tilde{\ell}_z(y_\ell + u) \le \tilde{\ell}_z(y_\ell) + r_R u$, lifted to $\exp$ via $e^a \le 1 + a + \frac{1}{2}e^{|a|}a^2$.
  - Lower envelope on $\tilde{\ell}_z(y)$: exact concave chord on $[y_\ell, y_{\ell+1}]$, expanded around the panel midpoint using $e^a \ge 1 + a + \frac{1}{2}(1 - |a|/3)_+ a^2$ (valid for all $|a| < 0.9$, machine-asserted!).
  - Exterior tails $|y| \ge X_{\max}$: lower bound $0$; upper bound via concave tangent $\ell(y) \le \ell(X_{\max}) + \ell'(X_{\max})(|y| - X_{\max})$ (with $\ell'(X_{\max}) < -0.5$ asserted).

### 4.4 Breakpoint & Exterior Derivative Bounds (`run.py`, Section 7)
1. **Tilted-family zero-$(1/m)$ derivative identities (`_iv_psi_deriv_bounds_point`, `_iv_local_L3_bound`):**
   Let $Y \sim \mu_x(dy) \propto e^{m\Psi(t_{j+1}, y)}\phi_D(y-x)\,dy$, $Z = (Y-x)/D$, $\bar{Z} = \mathbb{E}_\mu[Z] = m\Psi'(s, x)$, and $G_x(y) := \Psi''_{j+1}(y) + m(\Psi'_{j+1}(y) - \Psi'(s, x))^2 \in [0, Q_{\max}]$ where $Q_{\max} = M_{j+1} + 4m$. Then $\mathbb{E}_\mu[G_x] = \Psi''(s, x)$ and $\operatorname{Var}_\mu(Z) = \frac{1}{D} + m\Psi''(s, x)$. Differentiating gives:
   - $\Psi'''(s, x) = \operatorname{Cov}_\mu(G_x, Z)$, hence by Popoviciu's bound ($\operatorname{Var}_\mu(G_x) \le Q_{\max}\Psi''$) and Cauchy–Schwarz:
     $$|\Psi'''(s, x)| \le \sqrt{Q_{\max}\,\Psi''(s, x)\,\big(\tfrac{1}{D} + m\Psi''(s, x)\big)}.$$
     Dividing by $2\sqrt{\Psi'' + \varepsilon}$ yields $|(\sqrt{\Psi'' + \varepsilon})'| \le K_u := \frac{1}{2}\sqrt{Q_{\max}(1/D + m M_{\mathrm{apriori}})}$, giving tight continuous cell upper bounds on $\Psi''$ and $|\Psi'''|$ across every interval $[x_\ell, x_{\ell+1}]$.
   - Differentiating once more gives $\Psi''''(s, x) = \mathbb{E}_\mu[G_x(Z - \bar{Z})^2] - \Psi''\operatorname{Var}_\mu(Z) - 2m(\Psi'')^2$, and dropping the opposite-signed term immediately yields
     $$|\Psi''''(s, x)| \le \max\!\Big(Q_{\max}\big(\tfrac{1}{D} + m\Psi''\big),\;\Psi''\big(\tfrac{1}{D} + 3m\Psi''\big)\Big).$$
2. **Riccati supersolution:** By the parabolic maximum principle on $\partial_s\Psi'' + \frac{1}{2}\Psi'''' + m\Psi'\Psi''' + m(\Psi'')^2 = 0$, $\sup_x \Psi''(s, x) \le M_{j+1}/(1 - m M_{j+1}(t_{j+1} - s))$ whenever $m M_{j+1}(t_{j+1} - s) < 1$ (and unconditionally $\le M_{j+1} + m$ from $\operatorname{Var}_\mu(\Psi') \le 1$).
3. **Exterior bound (`certify_exterior_pxx_bound`):** For any $X_{\mathrm{eval}} > x_{\mathrm{cut}} + 1.5$ and any $\tau = t_{j+1} - s \in [0, D_j]$, for all $x \ge X_{\mathrm{eval}}$ the convex-Jensen normalizing bound $\mathbb{E}[e^{m(\Psi(Y)-\Psi(x))}] \ge 1$ splits $\mu_x$ at $x - d_{\mathrm{ext}} \ge x_{\mathrm{cut}}$ ($d_{\mathrm{ext}} = X_{\mathrm{eval}} - x_{\mathrm{cut}}$):
   - $\mu_x([-x, x - d_{\mathrm{ext}}]) \le \Phi(-d_{\mathrm{ext}}/\sqrt{D_j})$,
   - $\mu_x((-\infty, -x)) \le e^{\frac{1}{2}m^2 D_j}\Phi((-2X_{\mathrm{eval}} + m D_j)/\sqrt{D_j})$ (both strictly increasing in $\tau \in (0, D_j]$),
   - On $y \ge x_{\mathrm{cut}}$, $\Psi''(t_{j+1}, y) \le \texttt{ext\_next\_hi}$ and $(1 - \Psi'(t_{j+1}, y))^2 \le (1 - \texttt{px\_lo}(x_{\mathrm{cut}}))^2$.
   This simultaneously certifies `M_ext_bp[j]` on $|x| \ge X_{\max}$ (for global $M_j = \sup_{\mathbb{R}}\Psi''(t_j, \cdot)$) and `M_ext_coarse[j]` on $|x| \ge X_{\mathrm{int},j}$ for **all** $s \in [t_j, t_{j+1}]$ (locked by assertion to Stage 4's trapezoidal cutoff).

### 4.5 Exact $O(h^2)$ Centered Half-Cell Integration (`run.py`, Section 6)
At every breakpoint $t_j$ ($j = 1, \dots, 13$), `build_halfcell_density_envelopes` constructs rigorous quadratic polynomial envelopes $p_{\mathrm{lo}}(u) \le p(t_j, x) \le p_{\mathrm{hi}}(u)$ on every half-cell $[x_\ell, x_\ell + h/2]$ and $[x_{\ell+1} - h/2, x_{\ell+1}]$ (by combining convex $\Psi$ chord/tangent and concave $\ell$ chord/tangent bounds with the exact exponential envelopes $1 + a + c_2^{\mathrm{lo}}a^2 \le e^a \le 1 + a + c_2^{\mathrm{hi}}a^2$), plus an exact exponential tail $P_{\mathrm{tail}} \le 2p(X_{\max})/\lambda_{\mathrm{lo}}$ where $\lambda_{\mathrm{lo}} \le -(\ell'(X_{\max}) + m_j)$. It asserts $\int p \in [\texttt{int\_p\_lo}, \texttt{int\_p\_hi}] \ni 1$ at every breakpoint.

Using the exact identity $\mathbb{E}[g(X)] = c_0 + \mathbb{E}[g(X) - c_0]$ (exact because $\int p = 1$!) with weighted-quantile shift $c_0$ (`_opt_center_c0`), cancellation of the $O(1)$ density-normalization width drops moment widths by $> 10\times$. On $t_{13}$, `iv_expect_h_last_cell` and `iv_expect_A_last_cell` subdivide each fine cell $8\times$ and evaluate exact closed-form $\Psi', \Psi''$, achieving $w_h(t_{13}) < 10^{-8}$ and $w_A(t_{13}) < 2 \times 10^{-7}$.

### 4.6 Two-Sided Miracle Identity 4 Bulk Remainder and Direct Last Step (`run.py`, Section 7)
Applying Itô's formula to $(\Psi'')^2$, $(\Psi'')^3$, and $(\Psi''')^2$ on each constant-$\gamma$ interval $(t_j, t_{j+1})$ yields three exact differential inequalities:
1. **Miracle Identity 2:** $B'(s) = E(s) - 2m_j C(s)$ where $E(s) := \mathbb{E}[(\Psi''')^2] \ge 0$.
2. **Miracle Identity 3:** $C'(s) = 3\mathbb{E}[\Psi''(\Psi''')^2] - 3m_j\mathbb{E}[(\Psi'')^4] \ge -3m_j\widetilde{M}\,C(s)$, so $e^{3m_j\widetilde{M}s}C(s)$ is nondecreasing; on any interval $[a, b]$, $2m_j C(s) \le D_{[a,b]} := 2m_j e^{3m_j\widetilde{M}(b-a)} C(b)$.
3. **Miracle Identity 4:** From $d\Psi''' = -3m_j\Psi''\Psi'''\,ds + \Psi''''\,dB_s$, Itô's formula gives $E'(s) = \mathbb{E}[(\Psi'''')^2] - 6m_j\mathbb{E}[\Psi''(\Psi''')^2]$. Combining with $-2m_j C'(s) = -6m_j\mathbb{E}[\Psi''(\Psi''')^2] + 6m_j^2\mathbb{E}[(\Psi'')^4]$ gives
   $$B''(s) = \mathbb{E}[(\Psi'''')^2] + 6m_j^2\mathbb{E}[(\Psi'')^4] - 12m_j\mathbb{E}[\Psi''(\Psi''')^2] \ge -12m_j\widetilde{M}\,E(s) \ge -K\big(B'(s) + D_{[a,b]}\big), \qquad K := 12m_j\widetilde{M},$$
   because $g(s) := B'(s) + D_{[a,b]} = E(s) + (D_{[a,b]} - 2m_j C(s)) \ge E(s) \ge 0$! Hence $e^{Ks}(B'(s) + D_{[a,b]})$ is **monotone nondecreasing** on $[a, b]$.

On each step $[t_j, t_{j+1}]$ partitioned into $n_j$ uniform subintervals $[u_q, u_{q+1}]$ (540 total coarse knots), `iv_trapz_ABC_coarse` computes rigorous $O(h_c^2)$ trapezoidal enclosures of $A(u_q), B(u_q), C(u_q)$ (with exact second-derivative trapezoidal remainders and certified exterior tails `M_ext_coarse[j]`). Applying the monotonicity of $e^{Ks}(B'(s)+D)$ via the Mean Value Theorem on $[u_{q-1}, u_{q+1}]$ (left-anchored slope lower bound $S_{\mathrm{lo}} \le B'(s)$) and $[u_q, u_{q+2}]$ (right-anchored slope upper bound $S_{\mathrm{hi}} \ge B'(s)$) encloses $B(s)$ on $[u_q, u_{q+1}]$ inside an exact piecewise-linear tube (`iv_int_tube_sq_up`), yielding an $O(\Delta u^4)$ certified upper bound `rem_bulk_hi` $\ge R_{\mathrm{bulk}}$.

Finally, on the last interval $[t_{13}, 1 - 10^{-9}]$, `iv_compute_last_step_direct` directly integrates $\int_{t_{13}}^{1-10^{-9}} A(s)\sqrt{B(s)}\,ds$ on 480 graded knots uniform in $\sqrt{1 - s}$. At each knot $s_r$, $A(s_r), B(s_r), C(s_r)$ are enclosed on a 3-zone graded $x$-mesh resolving both the Gaussian peak $\sqrt{1 - s_r}$ and the $\tanh$ width $1/m_{13}$ using exact closed-form `iv_last_step_W_Z4_interval` chord bounds. On each subinterval $[s_r, s_{r+1}]$, Miracle Identity 4 provides a piecewise-linear lower envelope $b(u) \le B(s_r + u)$, concave $\sqrt{b(u)}$ is bounded below by its chord, and $A(s_r + u) = A(s_{r+1}) + m_{13}\int_u^{\Delta s} B(s_r + v)\,dv$ is accumulated right-to-left to certify `I_last_lo` $\le \int_{t_{13}}^{1-10^{-9}} A(s)\sqrt{B(s)}\,ds$.

---

## 5. Exact Rational Output and Verification

At the end of `main()` (`run.py`, Section 8), the certified binary64 endpoints $[P_{\mathrm{lo}}, P_{\mathrm{hi}}]$ are converted strictly outward to 12-digit decimal strings via Python's exact `fractions.Fraction(float)` integer floor/ceiling (`float_to_outward_decimal`), asserting `Fraction(lo_str) <= Fraction(P_lo)` and `Fraction(P_hi) <= Fraction(hi_str)`. Thus not even decimal string formatting is trusted.

### Independent Audits Performed
- **65-digit `Decimal` audit** of all mathematical constants, `iv_exp`, `iv_log`, `iv_erfcx`, `iv_norm_cdf`, all backward/forward panel kernels at both $h = 2^{-11}$ and $h = 3\cdot 2^{-14}$, and exact last-step 1st–4th derivatives against independent arbitrary-precision `decimal.Decimal` reference implementations.
- **Exact `int_p` self-check:** `run.py` asserts at runtime that the rigorously integrated density $\int_{\mathbb{R}} p(t_j, x)\,dx$ encloses $1$ at every breakpoint $j = 1, \dots, 13$.
- **Sandbox verification:** Tested with `python -I run.py` under `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, verified with `tools/physics_claim.py` and `tools/physics_evidence_check.py`.

### References
- A. Auffinger and W.-K. Chen, *The Parisi formula has a unique minimizer*, Comm. Math. Phys. 335 (2015), 1429–1444. [arXiv:1402.5132](https://arxiv.org/abs/1402.5132)
- A. Auffinger and W.-K. Chen, *Parisi formula for the ground state energy in the mixed $p$-spin model*, Ann. Probab. 45(6B) (2017), 4617–4631. [arXiv:1606.05335](https://arxiv.org/abs/1606.05335)
- A. Auffinger, W.-K. Chen, and Q. Zeng, *The SK model is infinite step replica symmetry breaking at zero temperature*, Comm. Pure Appl. Math. 73 (2020), 921–943. [arXiv:1703.06872](https://arxiv.org/abs/1703.06872)
- F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*, Comm. Math. Phys. 233 (2003), 1–12. [arXiv:cond-mat/0205123](https://arxiv.org/abs/cond-mat/0205123)
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), Theorems 3.1 and 5.1.
