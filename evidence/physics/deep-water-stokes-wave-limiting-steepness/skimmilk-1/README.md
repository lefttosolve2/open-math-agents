# Steepness of the Extreme Deep-Water Stokes Wave (`deep-water-stokes-wave-limiting-steepness`)

## Deliverable Summary & Progress Roadmap

- **Current certified interval (`claim.json`):** `["176281/1250000", "705511/5000000"]` ($0.1410248 \le s_{\mathrm{ext}} \le 0.1411022$, width **$7.740 \times 10^{-5} < 10^{-4}$**).
- **Upstream progress bar:** certified enclosure of width $< 10^{-4}$ (stretch target $\le 10^{-8}$) around $s_{\mathrm{ext}} \approx 0.14106348398$.
- **Status:** **Progress bar beaten** in **`~32s`** (`3,730×` tighter than the `[0, 0.288676]` slope baseline) via a 100% self-contained Banach fixed-point proof in Python stdlib + `mpmath.iv` (24-digit outward-rounded interval arithmetic, zero external data files, zero `numpy`/`scipy`).

---

## How `run.py` Works (Exact Step-by-Step Verification Algorithm)

### 1. Exact One-Line Limiting Nekrasov Equation & Banach Space $X_{1/3}$

By Nekrasov (1921), Toland (1978), Amick–Fraenkel–Toland (1982), and Kobayashi (2010, *IMA J. Appl. Math.* **75**, 647), the inclination angle $\theta_* \in C([0, \pi])$ of the unique extreme $120^\circ$ deep-water Stokes wave satisfies $\theta_*(0^+) = \pi/6$, $\theta_*(\pi) = 0$, $0 < \theta_*(\phi) < \pi/3$ on $(0, \pi)$, and the limiting Nekrasov integral equation. Integrating by parts and applying the exact periodic Hilbert identity $\mathcal{H}[\ln(2\sin(t/2))](\phi) = -(\pi - \phi)/2$ reduces it to the single fixed-point equation
$$\theta(\phi) = T(\theta)(\phi) := \frac{\pi - \phi}{6} - \frac{1}{3}\,\mathcal{H}\!\left[\ln\!\left(\frac{J_\theta(t)}{2\sin(t/2)}\right)\right](\phi), \qquad J_\theta(t) := \int_0^t \sin\theta(s)\,ds,$$
where $\mathcal{H}$ is the periodic cosine-to-sine Hilbert transform:
$$\mathcal{H}[f](\phi) = \frac{1}{\pi}\operatorname{PV}\int_0^\pi \frac{\sin\phi}{\cos\phi - \cos t}\,f(t)\,dt, \qquad \mathcal{H}[\cos(kt)](\phi) = \sin(k\phi)\ (k \ge 1),\quad \mathcal{H}[1] = 0.$$

We work in the weighted continuous Banach space $X_{1/3} = \{\psi \in C([0, \pi]) : \|\psi\|_w < \infty\}$ with endpoint-safe weight
$$w(\phi) := \sin(\phi/2)^{1/3}\cos(\phi/2), \qquad \|\psi\|_w := \sup_{\phi \in (0, \pi)} \frac{|\psi(\phi)|}{w(\phi)}.$$
Because $w(\phi) \sim (\phi/2)^{1/3}$ at the crest $\phi = 0$ and $w(\phi) \sim (\pi - \phi)/2$ linearly at the trough $\phi = \pi$, every $\theta$ in a sufficiently small ball $B_\rho(\hat\theta) \subset X_{1/3}$ automatically satisfies $\theta(0) = \pi/6$, $\theta(\pi) = 0$, and $0 < \theta(\phi) < \pi/3$ strictly on $(0, \pi)$ (explicitly verified in `run.py`), while the corner contraction factor $L_{\mathrm{corner}}(1/3) \approx 0.5889$ stays strictly below $1$.

---

### 2. Exact Closed-Form Approximate Solution $\hat\theta(\phi)$ & Surrogate $\tilde h(t)$

From the holomorphic function $(1 - z)^\lambda$ on the closed unit disk $|z| \le 1$, matching real and imaginary parts on $z = e^{i\phi}$ gives the exact Hilbert-transform identity for every $\lambda > 0$:
$$\mathcal{H}\!\left[(2\sin(t/2))^\lambda \cos\!\left(\frac{\lambda(\pi - t)}{2}\right)\right](\phi) = -(2\sin(\phi/2))^\lambda \sin\!\left(\frac{\lambda(\pi - \phi)}{2}\right).$$

`run.py` embeds exact rational coefficients (`C_RED_STR`, `LAMS_F`) for:
$$\hat g(t) := a_0 + \sum_{k=1}^{36} a_k \cos(kt) + \sum_{r=1}^5 b_r (2\sin(t/2))^{\lambda_r}\cos\!\left(\frac{\lambda_r(\pi - t)}{2}\right),$$
with the 5 Grant corner exponents $\lambda_1 = 0.8026790738$, $2\lambda_1$, $3\lambda_1$, $1 + \lambda_1$, $\lambda_2 = 2.9065908953$, and $a_0 := -\ln 2 - \sum_{k=1}^{36} a_k$ so that $\hat g(0) = \ln(1/2) = \ln\sin(\pi/6)$ **identically**. Applying $-\frac{1}{3}\mathcal{H}$ analytically yields the closed-form approximate wave
$$\hat\theta(\phi) := \frac{\pi - \phi}{6} - \frac{1}{3}\mathcal{H}[\hat g](\phi), \qquad \hat\theta(0) = \frac{\pi}{6},\quad \hat\theta(\pi) = 0.$$
Therefore the fixed-point residual requires **zero singular integrals to evaluate**:
$$T(\hat\theta)(\phi) - \hat\theta(\phi) = -\mathcal{H}[\delta](\phi), \qquad \delta(t) := \frac{1}{3}\left(\ln\!\left(\frac{J_{\hat\theta}(t)}{2\sin(t/2)}\right) - \hat g(t)\right), \qquad \delta(0) = 0.$$

Similarly, for the contraction proof (Step 4), `run.py` embeds a 25-term closed-form surrogate $\tilde h(t)$ (`CH_RED_STR`, `MUS_F`: 20 cosines plus 5 powers $\mu \in \{\frac{1}{3}, \frac{1}{3}+\lambda_1, \frac{1}{3}+2\lambda_1, \frac{4}{3}, \frac{7}{3}\}$ with $\tilde h(0) = 0$) whose exact Hilbert transform $-\mathcal{H}[\tilde h](\phi)$ is evaluated in closed form by `eval_neg_H_htilde`.

---

### 3. Step 1 & Step 2 in `run.py`: Rigorous Bounds on $\delta$, $\delta'$, $dh$, $dh'$ and Weighted Residual $\varepsilon_{\mathrm{res}}$

#### Degree-3 Interval Taylor Models (`TM3`) on 585 Smoothly Graded Panels
`run.py` partitions $[t_{\mathrm{tiny}}, \pi]$ ($t_{\mathrm{tiny}} = 10^{-12}$) into 585 smoothly graded panels (`build_panel_grid`) and integrates $J_{\hat\theta}(t) = \int_0^t \sin\hat\theta$, $F_{\hat\theta}(t) = \int_0^t \cos\hat\theta\,w$, and $\frac{1}{2}\lambda(\hat\theta) = \int_0^\pi \frac{\cos\hat\theta}{(3 J_{\hat\theta})^{1/3}}\,dt$ forward across every panel using degree-3 interval Taylor models (`TM3`: $c_0 + c_1 s + c_2 s^2 + c_3 s^3 + \mathrm{rem}$ on $s \in [-r, r]$):
- Each cosine mode $\cos(kt)$ is evaluated directly via `tm_cos(t_tm.scale(k))` (avoiding exponential wrapping from Chebyshev recurrence).
- To eliminate $1/t$ cancellation in $\delta'(t) = \frac{1}{3}(\frac{\sin\hat\theta}{J_{\hat\theta}} - \frac{1}{2}\cot(t/2) - \hat g'(t))$, `run.py` forms the smooth ratio $r(t) = J_{\hat\theta}(t)/(2\sin(t/2))$ first and evaluates $r'(t) = (\sin\hat\theta(t) - r(t)\cos(t/2))/(2\sin(t/2))$ directly in `TM3`, giving $\delta'(t) = \frac{1}{3}(r'(t)/r(t) - \hat g'(t))$.
- On the tiny crest corner $(0, t_{\mathrm{cut}}]$ ($t_{\mathrm{cut}} = 1.2 \times 10^{-4}$), `certify_corner_analytic` computes exact analytic Grant-series bounds on $|\delta(t)|$, $t^{0.2}|\delta'(t)|$, $|dh(t)|$, and $t^{2/3}|dh'(t)|$ directly from the first-term cancellation $\theta(s) - \pi/6 \approx c_1 s^{\lambda_1}$ without dividing by $t \to 0$.
- Near the trough $[\pi - 10^{-4}, \pi]$, `eval_derivatives_near_pi` bounds $|\delta'(t)|/(\pi - t)$ and $|dh'(t)|/(\pi - t)$ using exact second-derivative enclosures (`d2_ub`, `dh2_ub`) since $\delta'(\pi) = dh'(\pi) = 0$.

#### Elementary 3-Region Hilbert Transform Lemma (`hilbert_bound_lemma2`)
Given certified bounds $\|f\|_\infty \le D_0$, $\sup_{t \in (0, \pi)} t^\gamma |f'(t)| \le D_{1,\gamma}$ ($\gamma \in (0, 1)$), and $\sup_{t \in [\pi/2, \pi)} |f'(t)|/(\pi - t) \le D_\pi$ (for even $f$ with $f'(\pi) = 0$), `hilbert_bound_lemma2` certifies $\|\mathcal{H}[f]\|_w$ in closed form by splitting the principal-value integral at every $\phi \in (0, \pi)$ into three regions using the exact antiderivative
$$\int \frac{\sin\phi}{\cos\phi - \cos t}\,dt = -\ln\left|\frac{\sin((\phi + t)/2)}{\sin((\phi - t)/2)}\right|$$
and optimizing the local PV cutoff radius $\eta \in (0, \frac{1}{2}\min(\phi, \pi-\phi))$:
- **Near-field $|t - \phi| \le \eta$:** mean-value cancellation $|f(t) - f(\phi)| \le |t - \phi|\sup |f'|$ cancels the $1/|t - \phi|$ singularity.
- **Far-field $|t - \phi| > \eta$:** bounded directly by $D_0$ times the exact logarithmic integral of $\frac{\sin\phi}{|\cos\phi - \cos t|}$.
- **Trough regime $\phi \ge \pi/2$:** uses $\cos\phi - \cos t = 2\sin\frac{t+\phi}{2}\sin\frac{t-\phi}{2}$ together with $|f'(t)| \le D_\pi(\pi - t)$ to recover the linear trough factor $\cos(\phi/2) \sim (\pi - \phi)/2$.

Running `hilbert_bound_lemma2` on $\delta$ ($\gamma = 0.2$) and $dh = h_{\hat\theta} - \tilde h$ ($\gamma = 2/3$) certifies:
$$\|T(\hat\theta) - \hat\theta\|_w \le \varepsilon_{\mathrm{res}} \le 1.911 \times 10^{-5}, \qquad \|\mathcal{H}[h_{\hat\theta} - \tilde h]\|_w \le \varepsilon_{dh}.$$

---

### 4. Step 3 in `run.py`: Rigorous Contraction Bound $\|DT(\theta)\|_w \le 0.85788 < 1$ on $B_\rho(\hat\theta)$

Set trial ball radius $\rho := 8\,\varepsilon_{\mathrm{res}}$ and explicitly verify across $(0, t_{\mathrm{tiny}}]$, all 585 panels, and $[\pi - 10^{-4}, \pi)$ that every continuous $\theta \in B_\rho(\hat\theta)$ satisfies $0 < \theta(\phi) < \pi/3$ strictly on $(0, \pi)$.

#### Exact Single-Sign-Change Kernel & 3-Line Contraction Formula
Integrating by parts in the Fréchet derivative of $T$ yields
$$(DT(\theta)\psi)(\phi) = \int_0^\pi G_\theta(\phi, s)\cos\theta(s)\psi(s)\,ds,$$
where
$$G_\theta(\phi, s) := -\frac{1}{3\pi}\operatorname{PV}\int_s^\pi \frac{\sin\phi}{\cos t - \cos\phi}\,\frac{dt}{J_\theta(t)} = \frac{1}{3\pi}\left[\frac{K(\phi, s)}{J_\theta(s)} - \int_s^\pi K(\phi, t)\frac{\sin\theta(t)}{J_\theta(t)^2}\,dt\right], \qquad K(\phi, t) := \ln\left|\frac{\sin((\phi+t)/2)}{\sin((\phi-t)/2)}\right|.$$
Since $\partial_s G_\theta(\phi, s) = \frac{1}{3\pi}\frac{\sin\phi}{(\cos s - \cos\phi) J_\theta(s)} > 0$ on $(0, \phi)$ and $G_\theta(\phi, s) > 0$ on $(\phi, \pi)$, $G_\theta(\phi, \cdot)$ changes sign at a unique $s_0(\phi) \in (0, \phi)$. For **any** chosen split point $a_+ \in (0, \phi)$ satisfying $G_\theta(\phi, a_+) \ge 0$, $|G_\theta(\phi, s)| = G_\theta(\phi, s)$ on $[a_+, \pi]$ and $|G_\theta(\phi, s)| \le G_\theta(\phi, s) + 2\max(0, -G_\theta(\phi, s))$; applying Fubini's theorem yields the exact 3-line bound:
$$\frac{(|DT(\theta)|w)(\phi)}{w(\phi)} = \frac{1}{w(\phi)}\int_0^\pi |G_\theta(\phi, s)|\cos\theta(s) w(s)\,ds \le \frac{-\mathcal{H}[h_\theta](\phi)}{w(\phi)} + \frac{2}{3\pi w(\phi)}\int_0^{a_+} \frac{\sin\phi}{\cos t - \cos\phi}\,\frac{F_\theta(t)}{J_\theta(t)}\,dt,$$
where $F_\theta(t) := \int_0^t \cos\theta(s) w(s)\,ds$ and $h_\theta(t) := F_\theta(t)/(3 J_\theta(t))$.

#### Lipschitz Bound Across Non-Differentiable Continuous $\theta \in B_\rho(\hat\theta)$
Crucially, $h_\theta'(t) = \frac{1}{3}\left(\frac{\cos\theta(t) w(t)}{J_\theta(t)} - \frac{F_\theta(t)\sin\theta(t)}{J_\theta(t)^2}\right)$ depends **only on $\theta(t)$, never on $\theta'(t)$**! Using panel-certified running bounds $C_{WJ} \ge \sup W/J_{\hat\theta}$ and $C_{WF} \ge \sup W_2/F_{\hat\theta}$, `run.py` certifies Lipschitz constants `DL0, DL1_23, DL_pi` for $h_\theta - h_{\hat\theta}$ and applies `hilbert_bound_lemma2` to obtain a uniform bound $\varepsilon_{\mathrm{lip}}$ on $\|\mathcal{H}[h_\theta - h_{\hat\theta}]\|_w$ across all $\theta \in B_\rho(\hat\theta)$. Thus $-\mathcal{H}[h_\theta](\phi)/w(\phi) \le -\mathcal{H}[\tilde h](\phi)/w(\phi) + \varepsilon_{dh} + \varepsilon_{\mathrm{lip}}$.

#### Verification Across All Three $\phi$-Regimes
1. **Corner $\phi \in (0, 0.006]$:** Takes $a_+ = 0.78\,\phi$, proves $G_\theta(\phi, 0.78\,\phi) > 0$ analytically (`G_corner_margin.a > 0`) using the exact series $I_{u_0} = \sum_{m=0}^\infty \frac{u_0^{2m+4/3}}{2m+4/3}$ and tail integral over $[0.018, \pi]$, and certifies $L_{\mathrm{corner}}$.
2. **Bulk $\phi \in [0.006, \pi - 0.10]$:** Covers the interval by adaptively graded subintervals $[p_a, p_b]$; on each, searches candidate $a_+$, certifies $G_\theta(\phi, a_+) > 0$ uniformly on $[p_a, p_b] \times B_\rho(\hat\theta)$ (handling the $\ln|t - \phi|$ singularity via a merged neighborhood $[t_1, t_2]$ with exact analytical logarithmic integral), bounds the positive integral on $[0, a_+]$ over the panels, and evaluates $-\mathcal{H}[\tilde h]/w$ on 4 sub-slices.
3. **Trough $\phi \in [\pi - 0.10, \pi)$:** Fixes $a_+ = 1.38$, certifies $G_\theta(\phi, 1.38)/\sin\phi > 0$ uniformly as $\phi \to \pi^-$, bounds the positive $[0, 1.38]$ integral divided by $w(\phi)$, and bounds $-\mathcal{H}[\tilde h](\phi)/w(\phi)$ via the exact derivative $\frac{d}{d\phi}(-\mathcal{H}[\tilde h](\phi))$ divided by $\cos(\phi/2)/(\pi - \phi)$.

Combining all three regimes certifies:
$$\sup_{\theta \in B_\rho(\hat\theta)} \|DT(\theta)\|_w \le L_{\mathrm{con}} \le 0.85788 < 1, \qquad \rho_{\mathrm{cert}} := \frac{\varepsilon_{\mathrm{res}}}{1 - L_{\mathrm{con}}} \le 1.345 \times 10^{-4} \le \rho.$$

---

### 5. Step 4 in `run.py`: Banach Fixed-Point Theorem & Monotone Steepness Enclosure

By Banach's contraction mapping theorem, $T$ has a unique fixed point in $B_{\rho_{\mathrm{cert}}}(\hat\theta) \subset \{0 < \theta < \pi/3\}$, which by Kobayashi's (2010) global uniqueness theorem is the unique extreme Stokes wave $\theta_*$. Using the exact physical height and half-wavelength formulas
$$H(\theta) = \int_0^\pi \frac{\sin\theta}{(3 J_\theta)^{1/3}}\,d\phi = \frac{1}{2}\,(3 J_\theta(\pi))^{2/3}, \qquad \frac{\lambda(\theta)}{2} = \int_0^\pi \frac{\cos\theta}{(3 J_\theta)^{1/3}}\,d\phi,$$
`run.py` certifies the perturbation bounds $|J_{\theta_*}(\pi) - J_{\hat\theta}(\pi)| \le \rho_{\mathrm{cert}} W(\pi)$ and $|\frac{1}{2}\lambda(\theta_*) - \frac{1}{2}\lambda(\hat\theta)| \le \rho_{\mathrm{cert}} S_{hl}$ across all 585 panels, computes the interval quotient $s_{\mathrm{cert}} = H_{\mathrm{cert}} / (2\,\mathrm{hl}_{\mathrm{cert}})$ in 24-digit `mpmath.iv`, and outward-rounds onto the $10^{-7}$ rational grid to emit:
$$s_{\mathrm{ext}} = \frac{H}{\lambda} \in \left[\frac{176281}{1250000},\ \frac{705511}{5000000}\right] = [0.1410248,\ 0.1411022].$$

---

## Positive & Negative Research Findings

| Approach / Stage | Key Result | Outcome |
| --- | --- | --- |
| Fourier-truncated log kernel ($M = 200\text{--}800$) | $O(1/M)$ Gibbs oscillation at $120^\circ$ crest; $s_{\mathrm{ext}}$ oscillated by $\pm 6\times 10^{-4}$ | **Negative:** cannot reach $< 10^{-4}$ |
| Plotnikov–Toland convexity alone | Wedge curves still attain $\sup H/\lambda = 1/(2\sqrt{3}) \approx 0.288676$ | **Negative:** cannot tighten baseline |
| Unweighted $L^2(0, \pi)$ bare contraction | Hardy corner constant $2/\sqrt{3} \approx 1.1547 > 1$ ($\|DT\|_{L^2}$ grew $0.79 \to 0.94$) | **Negative:** unweighted $L^2$ fails |
| Weighted $L^2((0,\pi), d\phi/\sin\phi)$ via $x = \tan(\phi/2)$ | Exact Mellin symbol $-i\tanh(\pi\xi/2)$, $\|DT\|_w = 0.490 < 1/2$ flat | **Positive:** led to single-sign-change kernel |
| **Weighted $L^\infty$ with $w(\phi)=\sin(\phi/2)^{1/3}\cos(\phi/2)$ + $(1-z)^\lambda$ basis** | Exact corner limit $L_{\mathrm{corner}}(1/3)=0.5889$, global $\|DT\|_w \le 0.858 < 1$, width **$7.74 \times 10^{-5}$** | **Positive (Deployed):** beats `< 1e-4` progress bar! |

- **Path to Stretch Target ($\le 10^{-8}$):** Canceling the $2\lambda_1$ corner term in the analytic bound on $(0, t_{\mathrm{cut}}]$ and raising `TM3` to degree-4 (`TM4`) with $M_{\cos} = 48$ would reduce $\varepsilon_{\mathrm{res}}$ from $1.9\times 10^{-5}$ to $\lesssim 10^{-9}$ and enclosure width to $\lesssim 10^{-8}$ under the exact same proof structure.

## Project Connections
- Fractional $|s|^{2/3}$ singular analysis & preconditioned operator contraction: `lean/Book/FixedBoundaryRank.lean`, `lean/Book/TwoClockFrozenPrincipal.lean`
