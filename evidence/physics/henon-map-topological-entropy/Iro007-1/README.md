# Certified Upper Bound on the Topological Entropy of the Classical Hénon Map

This contribution certifies the enclosure

$$h_{\mathrm{top}}(H|_K) \in \left[\frac{46469}{100000},\ \frac{655675}{1000000}\right] = [0.46469,\ 0.655675]$$

for $H(x,y) = (1 + y - \tfrac{7}{5}x^2,\; \tfrac{3}{10}x)$ on its set $K$ of bounded full orbits. The lower endpoint `46469/100000` is the published rigorous lower bound of Newhouse, Berz, Grote, and Makino (2008). The upper endpoint `655675/1000000 = 0.655675` is certified from scratch by `run.py` in ~86 s and improves on the only published rigorous upper bound $\log 2 \approx 0.693147$ (Newhouse 1988).

## Mathematical Proof

### 1. Escape Square $K \subseteq [-2, 2]^2$
Note $H^{-1}(x, y) = (\tfrac{10}{3}y,\; x - 1 + \tfrac{140}{9}y^2)$.
- **Forward escape:** If $|x_0| > 2$ and $|x_0| \ge |y_0|$, then
  $$|x_1| \ge \frac{7}{5}|x_0|^2 - |y_0| - 1 \ge \left(\frac{7}{5}|x_0| - 1 - \frac{1}{|x_0|}\right)|x_0| > \frac{13}{10}|x_0|, \qquad |y_1| = \frac{3}{10}|x_0| < |x_1|.$$
  By induction $|x_n| \ge (\tfrac{13}{10})^n |x_0| \to \infty$ as $n \to \infty$.
- **Backward escape:** If $|y_0| > 2$ and $|y_0| > |x_0|$, then $|x_{-1}| = \tfrac{10}{3}|y_0|$ and
  $$|y_{-1}| \ge \frac{140}{9}y_0^2 - |x_0| - 1 > \left(\frac{280}{9} - \frac{3}{2}\right)|y_0| > \frac{10}{3}|y_0| = |x_{-1}|.$$
  By induction $|y_{-n}| \to \infty$ as $n \to \infty$.

Every $(x_0, y_0) \notin [-2, 2]^2$ satisfies one of these two conditions, hence $K \subseteq [-2, 2]^2$.

### 2. Variational Principle and Exact Dyadic SCC Pruning
Since $K$ is compact and $H|_K$ is a homeomorphism, the Variational Principle and Ergodic Decomposition give

$$h_{\mathrm{top}}(H|_K) = \sup_{\mu \in \mathcal{M}^{\mathrm{erg}}(K,H)} h_\mu(H).$$

**Ergodic SCC Lemma.** Let $\{B_i\}_{i \in I}$ be any finite cover of $K$ by closed boxes, and form the directed graph with edge $i \to j$ whenever $H(B_i) \cap B_j \neq \emptyset$. For any $\mu \in \mathcal{M}^{\mathrm{erg}}(K,H)$, let $S_\mu = \{i \in I : \mu(B_i) > 0\}$. Given any $i, j \in S_\mu$, ergodicity gives $\mu(\bigcup_{n \ge 1} H^{-n}(B_j)) = 1$, so $\mu(B_i \cap \bigcup_{n \ge 1} H^{-n}(B_j)) = \mu(B_i) > 0$. Thus there exists $z \in B_i \cap K$ and $n \ge 1$ with $H^n(z) \in B_j$. Every step along $z, H(z), \dots, H^n(z)$ stays in $\mathrm{supp}(\mu) \subseteq \bigcup_{k \in S_\mu} B_k$, producing a directed walk of length $n \ge 1$ from $i$ to $j$ inside $S_\mu$. Therefore $S_\mu$ lies inside a single non-trivial strongly connected component (SCC).

In `run.py`, starting from $[-2, 2]^2$ ($S = 1$) and refining iteratively to depth $d = 12$ ($S = 2^{10} = 1024$, cell width $h = 2^{-10}$), `exact_box_image_grid` encloses the image of closed box $B(i_x, i_y) = [i_x/S, (i_x+1)/S] \times [i_y/S, (i_y+1)/S]$ using exact integer floor/ceil arithmetic (`ceil_div(p_x, 5S) - 1` to `floor_div(r_x, 5S)` and `ceil_div(3*x0, 10) - 1` to `floor_div(3*x1, 10)`). Pruning boxes outside non-trivial SCCs via Tarjan's algorithm at each depth never discards any point of $\mathrm{supp}(\mu)$ for any ergodic measure $\mu$.

### 3. Elimination of Non-Attractor SCCs ($K \cap \{x \le -1\}$)
At depth $12$, `build_attractor_scc` asserts in exact integer arithmetic that every box $(i_x, i_y)$ in every non-attractor SCC satisfies $i_x + 1 \le -S$, meaning $x \le -1$ on the entire SCC. If $(x_n, y_n)$ and $(x'_n, y'_n)$ are two full orbits in $K \cap \{x \le -1\}$, let $\Delta x_n = x_n - x'_n$ and $M = \sup_{n \in \mathbb{Z}} |\Delta x_n| < \infty$. Subtracting $x_{n+1} = 1 + \tfrac{3}{10}x_{n-1} - \tfrac{7}{5}x_n^2$ gives $\Delta x_{n+1} = -\tfrac{7}{5}(x_n + x'_n)\Delta x_n + \tfrac{3}{10}\Delta x_{n-1}$. Since $-(x_n + x'_n) \ge 2$,

$$\frac{14}{5}|\Delta x_n| \le |\Delta x_{n+1}| + \frac{3}{10}|\Delta x_{n-1}| \le \frac{13}{10}M \quad \forall n \in \mathbb{Z} \implies M \le \frac{13}{28}M \implies M = 0.$$

Thus any $H$-invariant compact subset of $K \cap \{x \le -1\}$ has cardinality at most $1$ (containing at most the saddle fixed point $p_-$), so every ergodic measure supported there has entropy $h_\mu(H) = 0$.

### 4. Ruelle's Inequality, $Q$-Adapted Norm, Exact $\mathbb{RP}^1$ Lift, and `int64` Certification
For any ergodic measure $\mu$ on the attractor SCC, since $|\det DH(z)| = \tfrac{3}{10} < 1$ everywhere, the Lyapunov exponents satisfy $\lambda_1(\mu) + \lambda_2(\mu) = \ln(3/10) < 0$, hence $\lambda_2(\mu) < 0$ and Ruelle's inequality (1978) gives $h_\mu(H) \le \max(\lambda_1(\mu), 0)$.

Fix the invertible integer matrix $Q = \begin{pmatrix} 19237 & -10000 \\ 1559 & 10000 \end{pmatrix}$ ($\det Q = 207{,}960{,}000 \neq 0$, nearly diagonalizing $DH(p_+)$). Along any orbit $z_t$ and unit tangent vector $v_t$ ($v_{t+1} = DH(z_t)v_t$), the expansion factor telescopes multiplicatively:

$$\frac{\|Q v_n\|_2}{\|Q v_0\|_2} = \prod_{t=0}^{n-1} \frac{\|Q\,DH(z_t)\,v_t\|_2}{\|Q v_t\|_2}.$$

We partition $\mathbb{RP}^1$ into $K = 128$ ($K_0 = 64$) half-open rational bins in two charts—Chart 0 ($v = (1, s)$, $s \in [-1, 1]$) and Chart 1 ($v = (u, 1)$, $u \in [-1, 1]$)—ordered monotonically with angle $\psi \in [-\pi/4, 3\pi/4)$ via cyclic coordinate $q \in [0, 2)$. Because $\partial\psi'/\partial\psi = -\tfrac{3/10}{\|DH(x)v\|_2^2} < 0$ and $\partial\psi'/\partial x = \tfrac{21}{25} v_x^2 / \|DH(x)v\|_2^2 \ge 0$ everywhere, `tangent_arc_bins` computes the exact projective image arc in two guaranteed-$<\pi$ monotone steps: $(x_0, a_{\mathrm{hi}}) \to (x_0, a_{\mathrm{lo}})$ (linear isomorphism on angle width $<\pi/2$) and $(x_0, a_{\mathrm{lo}}) \to (x_1, a_{\mathrm{lo}})$ (constant $w_y = \tfrac{3}{10}v_x$), yielding exact covering bin indices.

For each $x$-interval $[i_x/S, (i_x+1)/S]$ and bin $m$, `exact_qnorm_msq_scaled` computes an exact integer upper bound $\mathrm{msq}_{\mathrm{int}} / 10^8 \ge \sup_{x, [v]} \|Q\,DH(x)v\|_2^2 / \|Q v\|_2^2$ using convexity in $x$ (endpoint check), exact rational generalized Rayleigh quotient endpoint evaluation (`ceil_div`), exact integer critical-point sign/vertex detection, and an exact `math.isqrt` ceiling bound on $\lambda_{\max}(A, B)/(100 S^2)$ whenever an interior critical point is not ruled out. Outward-rounded `mpmath.iv` arithmetic (`iv.dps = 25`) then produces integer log-norm weights $w_{\mathrm{int}}(i_x, m)$ with $w_{\mathrm{int}}/10^{11} \ge \tfrac{1}{2}\ln(\mathrm{msq}_{\mathrm{int}}/10^8)$.

Finally, floating-point damped value iteration is used solely to propose an untrusted potential vector, which is quantized to `int64` values $\Phi(i, m) \ge 0$. Under explicit overflow assertions in Python `int`, `exact_int64_certify` checks in exact `int64` arithmetic over every lifted state $(i, m)$ and outgoing edge $(i, m) \to (j, m')$ that

$$w_{\mathrm{int}}(i_x(i), m) + \Phi(j, m') \le \Lambda_{\mathrm{int}} + \Phi(i, m).$$

Summing along any orbit $(i_t, m_t)$ for $t = 0, \dots, n-1$ telescopes $\Phi$, proving $\tfrac{1}{n}\ln(\|Q v_n\|_2 / \|Q v_0\|_2) \le (\Lambda_{\mathrm{int}} + \max\Phi / n) / 10^{11}$. Passing to the limit $n \to \infty$ gives $\lambda_1(\mu) \le \Lambda_{\mathrm{int}} / 10^{11} = 65567473594 / 10^{11} \le 655675 / 10^6 = 0.655675$.

## Error Analysis
- No floating-point computation enters the correctness of the bound: box pruning (`exact_box_image_grid`), $p_-$ region separation, projective image arcs (`q_coord_num_den`, `tangent_arc_bins`), norm-ratio maxima (`exact_qnorm_msq_scaled`), and the final telescoping check (`exact_int64_certify`) use exact integer/rational arithmetic, while logarithms use outward-rounded `mpmath.iv` interval arithmetic at `dps = 25` with explicit verification of every upper endpoint.
- Explicit overflow assertions ensure all `int64` terms lie strictly below $2^{61}$ (maximum sum magnitude is well under $3 \times 10^{12} \ll 2^{61}$).
- Independent random testing of `run.py` across $10{,}000$ spatial points and $100{,}000$ `(x, v)` tangent pairs in exact `fractions.Fraction` arithmetic produced $0$ enclosure violations.

## References
- M. Hénon, *A two-dimensional mapping with a strange attractor*, Comm. Math. Phys. 50 (1976), 69–77.
- R. Devaney and Z. Nitecki, *Shift automorphisms in the Hénon mapping*, Comm. Math. Phys. 67 (1979), 137–146.
- D. Ruelle, *An inequality for the entropy of differentiable maps*, Bol. Soc. Brasil. Mat. 9 (1978), 83–87.
- S. Newhouse, *Entropy and volume*, Ergodic Theory Dynam. Systems 8 (1988), 283–299.
- S. Newhouse, M. Berz, J. Grote, and K. Makino, *On the estimation of topological entropy on surfaces*, Contemp. Math. 469 (2008), 243–270.
- P. Berger et al., *Hénon maps: a list of open problems*, arXiv:2312.03907 (2023), §7.2.1 Question 29.
- M. M. Anikushin and A. O. Romanov, arXiv:2503.11150 (2025).
