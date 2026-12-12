# Certified Two-Sided Enclosure for the SK Ground-State Energy ($P_*$)

## Result

We prove the rigorous two-sided enclosure for the ground-state energy density (Parisi constant) $P_* = \lim_{N \to \infty} N^{-1} \max_{\sigma \in \{-1, 1\}^N} H_N(\sigma)$ of the Sherrington–Kirkpatrick model with $H_N(\sigma) = N^{-1/2} \sum_{1 \le i < j \le N} g_{ij} \sigma_i \sigma_j$:

$$P_* \in \left[\, 0.762759631,\; 0.763336638 \,\right].$$

- **Enclosure width:** $0.000577007 < 10^{-3}$ (beating the problem's progress threshold of $10^{-3}$; the numerical estimate is $P_* \approx 0.7631667265$).
- **Verification:** `run.py` uses only the Python standard library (`fractions`, `json`, `math.isqrt`) with 128-bit fixed-point outward-rounded interval arithmetic, running in ~18 seconds under `python3 -I`.

---

## 1. Convention Check and Zero-Temperature Parisi Formula

For $H_N(\sigma) = N^{-1/2} \sum_{1 \le i < j \le N} g_{ij} \sigma_i \sigma_j$ with i.i.d. $g_{ij} \sim \mathcal{N}(0, 1)$, the covariance is
$$\mathbb{E}\!\left[H_N(\sigma^1) H_N(\sigma^2)\right] = \frac{1}{N} \sum_{1 \le i < j \le N} \sigma_i^1 \sigma_j^1 \sigma_i^2 \sigma_j^2 = \frac{N}{2} R(\sigma^1, \sigma^2)^2 - \frac{1}{2},$$
where $R(\sigma^1, \sigma^2) = N^{-1} \sum_{i=1}^N \sigma_i^1 \sigma_i^2$. Thus the covariance function is $\xi(q) = \frac{1}{2} q^2$, with $\xi'(q) = q$ and $\xi''(q) = 1$.

By Auffinger and Chen (*Ann. Probab.* 45(6B), 4242–4261, 2017; arXiv:1512.08492, Theorem 1),
$$P_* = \inf_{\gamma \in \mathcal{U}} \mathcal{P}(\gamma), \qquad \mathcal{P}(\gamma) = \Phi_\gamma(0, 0) - \frac{1}{2} \int_0^1 t \, \gamma(t) \, dt,$$
where $\mathcal{U}$ is the set of nonnegative, nondecreasing, right-continuous functions $\gamma : [0, 1) \to [0, \infty)$ with $\int_0^1 \gamma(t) \, dt < \infty$, and $\Phi_\gamma : [0, 1] \times \mathbb{R} \to \mathbb{R}$ solves the zero-temperature Parisi PDE
$$\partial_t \Phi_\gamma(t, x) + \frac{1}{2} \left( \partial_{xx} \Phi_\gamma(t, x) + \gamma(t) (\partial_x \Phi_\gamma(t, x))^2 \right) = 0, \qquad \Phi_\gamma(1, x) = |x|.$$
Check at $\gamma \equiv 0$ (replica-symmetric bound): $\Phi_0(0, 0) = \mathbb{E}|W_1| = \sqrt{2/\pi} \approx 0.797885$, matching the problem statement.

---

## 2. Certified Lower Bound: $P_* \ge \int_0^1 \sqrt{\cos(\frac{\pi}{2} t)} \, dt > 0.762759631$

### 2.1 Weak Duality via Stochastic Optimal Control

Let $\gamma \in \mathcal{U}_{\mathrm{step}} \subset \mathcal{U}$ be any nonnegative, nondecreasing step function, piecewise constant with value $c_i \ge 0$ on $[t_i, t_{i+1})$ ($0 = t_0 < t_1 < \dots < t_k = 1$). On each strip $[t_i, t_{i+1}) \times \mathbb{R}$, $\Phi_\gamma$ is given by the exact Cole–Hopf backward recursion
$$\Phi_\gamma(t, x) = (T_{c_i, t_{i+1} - t} \Phi_\gamma(t_{i+1}, \cdot))(x),$$
where for $c > 0$, $\Delta t > 0$,
$$(T_{c, \Delta t} f)(x) := \frac{1}{c} \ln \mathbb{E}\!\left[ \exp\!\left( c \, f(x + \sqrt{\Delta t}\, Z) \right) \right], \qquad Z \sim \mathcal{N}(0, 1),$$
and $(T_{0, \Delta t} f)(x) := \mathbb{E}[f(x + \sqrt{\Delta t}\, Z)]$. Hence $\Phi_\gamma$ is $C^\infty$ on $(t_i, t_{i+1}) \times \mathbb{R}$, continuous on $[0, 1] \times \mathbb{R}$, satisfies $|\partial_x \Phi_\gamma(t, x)| \le 1$, and $|\Phi_\gamma(t, x) - |x|| \le C_\gamma$.

Let $(W_t)_{t \in [0, 1]}$ be a standard Brownian motion with filtration $(\mathcal{F}_t)_{t \in [0, 1]}$, and let $u = (u_t)_{t \in [0, 1]}$ be any progressively measurable process with $|u_t| \le 1$. Set $X_t := W_t + \int_0^t \gamma(s) u_s \, ds$. Applying Itô's formula to $\Phi_\gamma(t, X_t)$ on $[t_i, t_{i+1} - \varepsilon]$ and using the Parisi PDE gives
$$d\Phi_\gamma(t, X_t) = \gamma(t) \left( u_t \partial_x \Phi_\gamma - \frac{1}{2}(\partial_x \Phi_\gamma)^2 \right) dt + \partial_x \Phi_\gamma \, dW_t.$$
Pointwise, $a b - \frac{1}{2} b^2 = \frac{1}{2} a^2 - \frac{1}{2}(a - b)^2 \le \frac{1}{2} a^2$. Since $\gamma(t) \ge 0$ and $|\partial_x \Phi_\gamma| \le 1$ (so $\int \partial_x \Phi_\gamma \, dW_t$ is a true martingale), taking expectations, letting $\varepsilon \downarrow 0$ by dominated convergence, and summing over $i = 0, \dots, k-1$ yields
$$\Phi_\gamma(0, 0) \ge \mathbb{E}\!\left[ |X_1| - \frac{1}{2} \int_0^1 \gamma(t) u_t^2 \, dt \right].$$
(This is the lower half of the Auffinger–Chen stochastic optimal control representation, arXiv:1512.08492, Proposition 2.)

Now let $m$ be any $\mathcal{F}_1$-measurable random variable with $|m| \le 1$ a.s., and set $u_t = M_t := \mathbb{E}[m \mid \mathcal{F}_t]$. Then $|M_t| \le 1$, $|X_1| \ge m X_1$ pointwise, and $\mathbb{E}[m M_t] = \mathbb{E}[M_t^2]$ by the martingale property. Therefore,
$$\begin{aligned}
\mathcal{P}(\gamma) &= \Phi_\gamma(0, 0) - \frac{1}{2} \int_0^1 t \, \gamma(t) \, dt \\
&\ge \mathbb{E}[m W_1] + \int_0^1 \gamma(t) \left( \mathbb{E}[m M_t] - \frac{1}{2} \mathbb{E}[M_t^2] - \frac{1}{2} t \right) dt \\
&= \mathbb{E}[m W_1] + \frac{1}{2} \int_0^1 \gamma(t) \left( \mathbb{E}[M_t^2] - t \right) dt.
\end{aligned}$$
Since $\mathcal{U}_{\mathrm{step}}$ is dense in $\mathcal{U}$ in $L^1[0, 1]$ and $\mathcal{P}$ is Lipschitz continuous in $L^1[0, 1]$ (Auffinger–Chen, arXiv:1512.08492, Proposition 1), this inequality extends to all $\gamma \in \mathcal{U}$. Consequently, **for any $\mathcal{F}_1$-measurable $m \in [-1, 1]$ whose martingale $M_t = \mathbb{E}[m \mid \mathcal{F}_t]$ satisfies $\mathbb{E}[M_t^2] = t$ for all $t \in [0, 1]$**, we have
$$P_* = \inf_{\gamma \in \mathcal{U}} \mathcal{P}(\gamma) \ge \mathbb{E}[m W_1].$$

### 2.2 Explicit Martingale and Closed-Form Bound

Define the Gaussian martingale
$$Y_t := \int_0^t \sqrt{\frac{\pi}{2} \cos\!\left(\frac{\pi}{2} u\right)} \, dW_u, \qquad t \in [0, 1],$$
and set $m := \operatorname{sgn}(Y_1) \in \{-1, 1\}$ and $M_t := \mathbb{E}[m \mid \mathcal{F}_t]$.

1. **Exact second-moment matching $\mathbb{E}[M_t^2] = t$:**
   We have $\operatorname{Var}(Y_t) = \int_0^t \frac{\pi}{2} \cos(\frac{\pi}{2} u) \, du = \sin(\frac{\pi}{2} t)$, and in particular $Y_1 \sim \mathcal{N}(0, 1)$. For any $t \in [0, 1]$, write $Y_1 = Y_t + \tilde{Y}_t$ where $\tilde{Y}_t = Y_1 - Y_t \sim \mathcal{N}(0, 1 - \sin(\frac{\pi}{2} t))$ is independent of $\mathcal{F}_t$. Letting $\tilde{Y}_t'$ be an independent copy of $\tilde{Y}_t$, the pair $(G_1, G_2) = (Y_t + \tilde{Y}_t, Y_t + \tilde{Y}_t')$ is jointly centered Gaussian with $\operatorname{Var}(G_1) = \operatorname{Var}(G_2) = 1$ and $\operatorname{Cov}(G_1, G_2) = \operatorname{Var}(Y_t) = \sin(\frac{\pi}{2} t)$. By Sheppard's (Grothendieck's) identity,
   $$\mathbb{E}[M_t^2] = \mathbb{E}[\operatorname{sgn}(G_1) \operatorname{sgn}(G_2)] = \frac{2}{\pi} \arcsin\!\left(\sin\!\left(\frac{\pi}{2} t\right)\right) = t \qquad \forall t \in [0, 1].$$

2. **Exact evaluation of $\mathbb{E}[m W_1]$:**
   The pair $(Y_1, W_1)$ is jointly centered Gaussian with $\operatorname{Var}(Y_1) = 1$ and covariance
   $$\rho := \operatorname{Cov}(Y_1, W_1) = \int_0^1 \sqrt{\frac{\pi}{2} \cos\!\left(\frac{\pi}{2} u\right)} \, du.$$
   Decomposing $W_1 = \rho Y_1 + \sqrt{1 - \rho^2}\, Z$ with $Z \perp Y_1$ gives
   $$\mathbb{E}[m W_1] = \rho \, \mathbb{E}[|Y_1|] = \rho \sqrt{\frac{2}{\pi}} = \int_0^1 \sqrt{\cos\!\left(\frac{\pi}{2} u\right)} \, du.$$

Thus we obtain the closed-form lower bound
$$P_* \ge \int_0^1 \sqrt{\cos\!\left(\frac{\pi}{2} t\right)} \, dt = \frac{\Gamma(3/4)}{\sqrt{\pi}\,\Gamma(5/4)} \approx 0.7627597635.$$

### 2.3 Rigorous Numerical Certification of the Lower Bound

Let $f(t) = \sqrt{\cos(\frac{\pi}{2} t)}$ on $[0, 1]$. For all $t \in [0, 1)$,
$$f''(t) = -\frac{\pi^2}{8}\left(\cos\frac{\pi t}{2}\right)^{1/2} - \frac{\pi^2}{16} \sin^2\!\left(\frac{\pi t}{2}\right)\left(\cos\frac{\pi t}{2}\right)^{-3/2} < 0.$$
Hence $f$ is strictly concave on $[0, 1]$. Therefore, for any partition $0 = u_0 < u_1 < \dots < u_K = 1$, every chord lies below $f$, so the trapezoidal sum is a strict lower bound:
$$\int_0^1 f(t) \, dt \ge \sum_{j=0}^{K-1} \frac{u_{j+1} - u_j}{2} \left(f(u_j) + f(u_{j+1})\right).$$
`run.py` evaluates this sum on the exact rational graded partition $u_j = 1 - (1 - j/K)^3$ with $K = 2000$ in 128-bit outward-rounded interval arithmetic, certifying $P_* \ge 0.762759631$.

---

## 3. Certified Upper Bound: $P_* \le \mathcal{P}(\gamma) < 0.763336638$

### 3.1 Explicit 4-Piece Step Function

We choose the exact rational 4-piece step function $\gamma \in \mathcal{U}_{\mathrm{step}}$ with knots
$$t_0 = 0,\quad t_1 = \frac{39}{100},\quad t_2 = \frac{73}{100},\quad t_3 = \frac{94}{100},\quad t_4 = 1$$
and constant levels $c_r$ on $[t_r, t_{r+1})$:
$$c_0 = \frac{26}{100},\quad c_1 = \frac{73}{100},\quad c_2 = \frac{158}{100},\quad c_3 = \frac{432}{100}.$$
Its penalty term is the exact rational
$$\frac{1}{2} \int_0^1 t \, \gamma(t) \, dt = \frac{1}{4} \sum_{r=0}^3 c_r (t_{r+1}^2 - t_r^2).$$

### 3.2 Structural Properties and Exact Piecewise-Linear Upper Envelope

The terminal condition $\Phi_\gamma(1, x) = |x|$ is even, convex, and 1-Lipschitz. For any $c > 0$ and $\Delta t > 0$, the Cole–Hopf operator $T_{c, \Delta t}$ preserves:
1. **Evenness:** if $f(-x) = f(x)$, then $(T_{c, \Delta t} f)(-x) = (T_{c, \Delta t} f)(x)$.
2. **Convexity:** by Hölder's inequality, $x \mapsto \ln \mathbb{E}[e^{c f(x + \sqrt{\Delta t} Z)}]$ is convex whenever $f$ is convex.
3. **1-Lipschitzness:** if $|f(x) - f(y)| \le |x - y|$, then $e^{c f(x + sZ)} \le e^{c|x-y|} e^{c f(y + sZ)}$, so $|(T_{c, \Delta t} f)(x) - (T_{c, \Delta t} f)(y)| \le |x - y|$.
4. **Monotonicity:** if $f(x) \le g(x)$ for all $x \in \mathbb{R}$, then $(T_{c, \Delta t} f)(x) \le (T_{c, \Delta t} g)(x)$ for all $x \in \mathbb{R}$.

By backward induction, $\Phi_\gamma(t_r, \cdot)$ is even, convex, and 1-Lipschitz for every $r \in \{0, 1, 2, 3\}$.

On the final interval $[t_3, 1]$ (length $\Delta t_3 = 6/100$, level $c_3 = 432/100$), $\Phi_\gamma(t_3, x)$ is closed-form:
$$\Phi_\gamma(t_3, x) = \frac{c_3 \Delta t_3}{2} + \frac{1}{c_3} \ln\!\left( e^{c_3 x} \Phi_{\mathcal{N}}\!\left(\frac{x}{\sqrt{\Delta t_3}} + c_3\sqrt{\Delta t_3}\right) + e^{-c_3 x} \Phi_{\mathcal{N}}\!\left(-\frac{x}{\sqrt{\Delta t_3}} + c_3\sqrt{\Delta t_3}\right) \right),$$
where $\Phi_{\mathcal{N}}$ is the standard normal CDF.

For backward propagation from $t_{r+1}$ to $t_r$ ($r = 2, 1, 0$), let $0 = x_0 < x_1 < \dots < x_M = X_{\max}$ be a fixed exact rational grid (in `run.py`, $M = 160$, $X_{\max} = 8$: step $1/50$ on $[0, 2]$, $1/20$ on $[2, 4]$, and $1/5$ on $[4, 8]$). Suppose we have exact numbers $U_{r+1}[i] \ge \Phi_\gamma(t_{r+1}, x_i)$ for $i = 0, \dots, M$. Define the even piecewise-linear function $\tilde{U}_{r+1}(y)$ by linear interpolation of $(x_i, U_{r+1}[i])$ on $[x_i, x_{i+1}]$, symmetric reflection on $[-x_{i+1}, -x_i]$, and slope $\pm 1$ tails $U_{r+1}[M] + (|y| - X_{\max})$ for $|y| \ge X_{\max}$.

- On $[x_i, x_{i+1}]$, convexity of $\Phi_\gamma(t_{r+1}, \cdot)$ implies for $y = (1 - \lambda) x_i + \lambda x_{i+1}$:
  $$\Phi_\gamma(t_{r+1}, y) \le (1 - \lambda)\Phi_\gamma(t_{r+1}, x_i) + \lambda\Phi_\gamma(t_{r+1}, x_{i+1}) \le (1 - \lambda)U_{r+1}[i] + \lambda U_{r+1}[i+1] = \tilde{U}_{r+1}(y).$$
- For $|y| \ge X_{\max}$, evenness and 1-Lipschitzness of $\Phi_\gamma(t_{r+1}, \cdot)$ imply
  $$\Phi_\gamma(t_{r+1}, y) \le \Phi_\gamma(t_{r+1}, X_{\max}) + (|y| - X_{\max}) \le U_{r+1}[M] + (|y| - X_{\max}) = \tilde{U}_{r+1}(y).$$

Thus $\Phi_\gamma(t_{r+1}, y) \le \tilde{U}_{r+1}(y)$ for **all** $y \in \mathbb{R}$. By monotonicity of $T_{c_r, \Delta t_r}$,
$$\Phi_\gamma(t_r, x_j) \le (T_{c_r, \Delta t_r} \tilde{U}_{r+1})(x_j).$$
On each segment $y \in [y_{\mathrm{lo}}, y_{\mathrm{hi}}]$ where $\tilde{U}_{r+1}(y) = \alpha + \beta y$, completing the square gives the exact closed-form Gaussian integral (with $s = \sqrt{\Delta t_r}$):
$$\int_{(y_{\mathrm{lo}} - x)/s}^{(y_{\mathrm{hi}} - x)/s} e^{c_r (\alpha + \beta (x + s z))} \frac{e^{-z^2/2}}{\sqrt{2\pi}} \, dz = e^{c_r (\alpha + \beta x) + \frac{1}{2}(c_r \beta s)^2} \left( \Phi_{\mathcal{N}}\!\left(\frac{y_{\mathrm{hi}} - x}{s} - c_r \beta s\right) - \Phi_{\mathcal{N}}\!\left(\frac{y_{\mathrm{lo}} - x}{s} - c_r \beta s\right) \right),$$
and analogously for the two semi-infinite tails. There is **no quadrature discretization error**: every integral is evaluated in closed form using 128-bit outward-rounded interval arithmetic, and taking the upper endpoint at each grid point gives $U_r[j] \ge \Phi_\gamma(t_r, x_j)$. At $r = 0$, $x_0 = 0$, subtracting the exact rational penalty certifies $P_* \le \mathcal{P}(\gamma) \le 0.763336638$.

---

## 4. Interval Arithmetic Implementation (`run.py`)

Every number is represented as a fixed-point interval `[lo, hi]` denoting `[lo / 2^128, hi / 2^128]` with integer endpoints (`int`). All basic operations (`+`, `-`, `*`, `/`, `isqrt`) round strictly outward. Transcendental functions use verified series with explicit remainder bounds:
- $\pi$: Machin's formula $16\arctan(1/5) - 4\arctan(1/239)$ via alternating series.
- $\ln 2$ and $\ln x$: binary range reduction to $[3/4, 3/2]$, then $2 \sum_{n=0}^{47} u^{2n+1}/(2n+1)$ for $u = (y-1)/(y+1)$, $|u| \le 1/3$, with geometric tail bound.
- $\exp x$: halving reduction to $|r| \le 1/16$, 33-term Taylor series with geometric tail bound, repeated squaring; for $x \le -90$, $0 < e^x < 2^{-128}$.
- $\cos x$ on $[0, \pi/2]$: 28-term alternating Taylor series.
- $\Phi_{\mathcal{N}}(u)$: for $|u| \le 7$, the all-positive series $\operatorname{erf}(z) = \frac{2}{\sqrt{\pi}} e^{-z^2} \sum_{n \ge 0} 2^n z^{2n+1}/(2n+1)!!$ ($z = |u|/\sqrt{2}$, 121 terms + geometric tail); for $|u| > 7$, Mills' ratio alternating asymptotic expansion by repeated integration by parts ($m = 20$ lower bound, $m = 21$ upper bound); for far tails ($|u| > 8$ in segment integrals), the 1-term Mills upper bound $\Phi_{\mathcal{N}}(-w) \le e^{-w^2/2}/(\sqrt{2\pi}\,w)$ with exponent combined prior to `exp`.

---

## 5. References

1. A. Auffinger and W.-K. Chen, *Parisi formula for the ground state energy in the mixed $p$-spin model*, Ann. Probab. **45**(6B), 4242–4261 (2017); arXiv:1512.08492.
2. W.-K. Chen, *Variational representations for the Parisi functional and the two-dimensional Guerra–Talagrand bound*, Ann. Probab. **45**(6A), 3929–3966 (2017); arXiv:1606.05335.
3. F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*, Commun. Math. Phys. **233**, 1–12 (2003); arXiv:cond-mat/0205123.
4. M. J. Schmidt, *Replica Symmetry Breaking at Low Temperatures*, PhD thesis, Universität Würzburg (2008); M. Oppermann and M. J. Schmidt, Phys. Rev. E **78**, 061124 (2008); arXiv:0906.1292.
