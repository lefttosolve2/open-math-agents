# Topological Entropy of the Classical Hénon Map (`henon-map-topological-entropy`)

## Status: **Progress Threshold Beaten (`h_top(H|_K) <= 6808/10000 < log 2` — Banff Question 29)**

- **Current certified interval (`claim.json`):** `["46469/100000", "6808/10000"]` ($0.46469 \le h_{\mathrm{top}}(H|_K) \le 0.6808 < \log 2 \approx 0.69314718$).
- **Upstream progress bar:** validated upper end $u < \log 2$ (Question 29 of the 2023 Banff Hénon problem list, arXiv:2312.03907 §7.2.1) or lower end $\ell > 0.46469$.
- **Exact runtime & certified value:** `run.py` certifies $h_{\mathrm{top}}(H|_K) \le 136144683/200000000 = 0.680723415 \le 6808/10000$ in $\approx 21\,\mathrm{s}$ on a single core with **zero embedded certificates** and **zero external solvers**, using exact integer arithmetic for box covers and 30-digit outward-rounded `mpmath.iv` interval arithmetic. (At `depth=10, n_angles=64`, the same algorithm reaches $0.67848065$ in $\approx 42\,\mathrm{s}$.)

## Complete Mathematical Proof & Error Analysis Verified by `run.py`

Let $H(x, y) = \bigl(1 + y - \frac{7}{5}x^2,\; \frac{3}{10}x\bigr)$ with inverse $H^{-1}(x, y) = \bigl(\frac{10}{3}y,\; x - 1 + \frac{140}{9}y^2\bigr)$, and let $K = \{z \in \mathbb{R}^2 : \{H^n(z)\}_{n \in \mathbb{Z}} \text{ is bounded}\}$.

1. **Global Escape Enclosure ($K \subset [-2, 2]^2$, Exact Rational):**
   - If $|x| \ge |y|$ and $|x| > 2$, then $|x_1| \ge \frac{7}{5}x^2 - |x| - 1 > |x| > \frac{3}{10}|x| = |y_1|$ because $\frac{7}{5}R^2 - 2R - 1 > 0$ at $R = 2$ with positive derivative $\frac{14}{5}R - 2 > 0$ for $R \ge 2$, forcing $|x_n| \to \infty$ as $n \to +\infty$.
   - If $|y| \ge |x|$ and $|y| > 2$, then $|y_{-1}| \ge \frac{140}{9}y^2 - |y| - 1 > \frac{10}{3}|y| = |x_{-1}| > 2$ because $\frac{140}{9}R^2 - \frac{13}{3}R - 1 > 0$ at $R = 2$ with positive derivative for $R \ge 2$, forcing $|y_{-n}| \to \infty$ as $n \to +\infty$.
   - Hence $K \subset [-2, 2]^2$.

2. **Strict Trapping Quadrilateral & Ergodic Split of $K$ (`mpmath.iv`):**
   Let $Q$ be Hénon's closed convex quadrilateral with exact rational vertices $(-133/100, 42/100)$, $(-106/100, -5/10)$, $(1245/1000, -14/100)$, $(132/100, 133/1000)$. Because $\det DH \equiv -3/10 \ne 0$, $H$ is a global diffeomorphism of $\mathbb{R}^2$, so $\partial(H(Q)) = H(\partial Q)$. Subdividing each edge of $\partial Q$ into 2,048 intervals in 30-digit `mpmath.iv` and verifying all four inward half-planes strictly positive on $H(\partial Q)$ and $H(0,0) = (1,0)$ proves $H(Q) \subset \operatorname{int}(Q)$.
   - Consequently $Q \subset H^{-1}(Q)$. For any ergodic $H$-invariant Borel probability measure $\mu$ on $K$, invariance gives $\mu(H^{-1}(Q) \setminus Q) = 0$, so $Q$ is $\mu$-essentially $H$-invariant and ergodicity forces **either $\mu(Q) = 1$ or $\mu(Q) = 0$**:
     - If $\mu(Q) = 1$, then $\mu(K_{\mathrm{in}}) = 1$ where $K_{\mathrm{in}} := \{z \in K : H^n(z) \in Q\ \forall n \in \mathbb{Z}\}$.
     - If $\mu(Q) = 0$, then $\mu(K_{\mathrm{out}}) = 1$ where $K_{\mathrm{out}} := \{z \in K : H^n(z) \in [-2, 2]^2 \setminus \operatorname{int}(Q)\ \forall n \in \mathbb{Z}\}$.

3. **Rigorous Hyperbolic Isolation of $K_{\mathrm{out}} = \{z_-\}$ (Zero Entropy Outside $Q$):**
   The outer fixed point $z_- \approx (-1.13135, -0.33941) \in K_{\mathrm{out}}$ has largest Lyapunov exponent $\lambda_1(\delta_{z_-}) \approx 1.1817 > \log 2$, which obstructed prior global Lyapunov bounds on $K$.
   - `run.py` runs 100% **exact integer** dyadic box refinement and forward/backward pruning on $[-2, 2]^2$ up to depth 10 ($1024 \times 1024$, removing only boxes verified strictly inside $\operatorname{int}(Q)$ or whose exact rational image $H(B)$ or $H^{-1}(B)$ misses the surviving set). Only 4 adjacent boxes survive, enclosing $K_{\mathrm{out}}$ inside a convex rectangle $B_{\mathrm{out}}$ with $x \in [-1.13671875, -1.12890625]$.
   - Because $H$ is quadratic, $H(z) - H(w) = DH\bigl(\frac{z+w}{2}\bigr)(z - w)$ holds **identically** with $\frac{z+w}{2} \in B_{\mathrm{out}}$ for any $z, w \in K_{\mathrm{out}}$. Changing basis by the exact rational matrix $P = \frac{1}{10279}\begin{pmatrix} 100 & 31 \\ -9 & 100 \end{pmatrix}$ ($P^{-1} = \begin{pmatrix} 100 & -31 \\ 9 & 100 \end{pmatrix}$), `run.py` certifies in 30-digit `mpmath.iv` that $P\,DH(B_{\mathrm{out}})\,P^{-1} = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ satisfies $\delta_{\max} := \sup(|\gamma| + |\delta|) \le 0.0995 < 1$ and $\inf \alpha \ge 3.2532 > 1 + (\sup|\beta|)\delta_{\max}$.
   - For any two orbits $z_n, w_n \in K_{\mathrm{out}}$, setting $(u_n, v_n)^T = P(z_n - w_n)$ and $S = \sup_{n \in \mathbb{Z}} \max(|u_n|, |v_n|) < \infty$, the bounds yield $\sup_n |v_n| \le \delta_{\max} S$ and $\sup_n |u_n| \le \frac{1 + (\sup|\beta|)\delta_{\max}}{\inf\alpha} S$, hence $S \le \rho S$ with $\rho < 1$, forcing $S = 0$ and $z = w$. Thus $|K_{\mathrm{out}}| \le 1$, so every invariant measure on $K_{\mathrm{out}}$ is a Dirac mass with $h_\mu(H) = 0$.

4. **Projective-Bundle Uniform Lyapunov Upper Bound on $K_{\mathrm{in}}$ & Ruelle's Inequality:**
   - `run.py` constructs the exact integer forward/backward invariant dyadic cover of $K_{\mathrm{in}}$ at depth 10 ($6{,}894$ boxes, $666$ distinct $x$-slices).
   - Lifting to the projective tangent bundle $K_{\mathrm{in}} \times \mathbb{RP}^1$ with $N_\theta = 32$ equal angle bins $\Theta_k = [k\pi/32, (k+1)\pi/32]$ ($220{,}608$ lifted nodes, $2{,}274{,}909$ directed edges), note that $\pi/2$ is an exact bin boundary. On each half $[0, \pi/2)$ and $(\pi/2, \pi]$, $\cot\theta' = (-2ax + \tan\theta)/b$ is strictly monotonic in both $x$ and $\theta$, so $\theta' = \operatorname{atan2}(1, \cot\theta') \in (0, \pi)$ is enclosed in a single outward-rounded interval via two `iv.atan2` calls per $(x\text{-slice}, k)$ (with $\theta = \pi/2 \mapsto \theta' = 0 \in \Theta_0$ explicitly included).
   - Since $\|DH(x)(\cos\theta, \sin\theta)\|_2^2 = \frac{1+b^2+4a^2x^2}{2} + \frac{4a^2x^2+b^2-1}{2}\cos(2\theta) - 2ax\sin(2\theta)$ is convex in $x$, its maximum over $[x_0, x_1] \times \Theta_k$ is strictly upper-bounded at the endpoints $x \in \{x_0, x_1\}$ over two subintervals of $\Theta_k$ in `mpmath.iv`, yielding an exact integer ceiling $W[s] \ge \lceil 10^9 \sup \log\|DH(x)v\|_2 \rceil$.
   - After finding an approximate potential via value iteration, `run.py` rounds to exact `int64` values $U[s]$ ($|U[s]|, |W[s]| < 10^{14}$, zero overflow) and checks on **every single directed edge** $(s \to t)$ of the lifted graph that
     $$W[s] + U[t] - U[s] \le M_{\mathrm{bound}} = 680{,}723{,}415.$$
   - Telescoping along any orbit $(z_n, [v_n]) \in K_{\mathrm{in}} \times \mathbb{RP}^1$ gives $\limsup_{N\to\infty} \frac{1}{N}\log\|DH^N(z_0)v_0\|_2 \le M_{\mathrm{bound}} / 10^9 \le 6808/10000$. By Oseledets' theorem, $\lambda_1(\mu) \le 6808/10000$ for every ergodic measure $\mu$ on $K_{\mathrm{in}}$. Since $\lambda_1(\mu) + \lambda_2(\mu) = \log(3/10) < 0$, $\lambda_2(\mu) < 0$ whenever $\lambda_1(\mu) > 0$, so Ruelle's inequality gives $h_\mu(H) \le \max(0, \lambda_1(\mu)) \le 6808/10000$. Combining Steps 2–4 with the Variational Principle proves:
     $$h_{\mathrm{top}}(H|_K) \le \frac{136{,}144{,}683}{200{,}000{,}000} \le \frac{6808}{10000} < \log 2.$$

## Key Mathematical & Negative Lessons Recorded
- **Why Unsplit Global SCC Covers Fail:** Without explicitly splitting $K$ along Hénon's trapping boundary $\partial Q$, even depth-9 ($512 \times 512$) unclipped box covers merge $z_-$ into a single SCC with the attractor (yielding $\approx 1.19 > \log 2$) due to near-tangency leakage near $W^s(z_-)$. Separating $K$ by the strict forward-invariance of $Q$ (ergodic dichotomy $\mu(Q) \in \{0, 1\}$) completely eliminates $z_-$ and isolates $K_{\mathrm{out}} = \{z_-\}$ in 4 boxes.
- **Why Depth $\ge 9$ Is Required Inside $Q$:** At depths 6–8 without polygon clipping, a boundary-straddling box near $(-1.11, -0.33)$ retains a spurious self-loop with weight $\approx 1.178$; at depth 9–10 this spurious loop vanishes, and the maximizing cycle collapses onto the interior fixed point $z_+ \approx (0.63135, 0.18941)$ whose true Lyapunov exponent is $\lambda_1(z_+) \approx 0.65428$.

## Project Connections
- Exact integer / `mpmath.iv` box covers, branch separation, and preconditioned hyperbolic certificates: `scripts/two_plane_rotation_box.py`, `scripts/two_plane_rotation_cover.py`, `lean/Book/TwoClockFrozenPrincipal.lean`
