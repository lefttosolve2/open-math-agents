# oriented-bond-percolation-threshold-square-lattice: certified enclosure

Problem: https://lefttosolve.com/physics/p/oriented-bond-percolation-threshold-square-lattice

## Certified Result

`run.py` certifies the rigorous enclosure

$$p_c \in \left[\frac{319}{500},\, 1\right] = [0.638,\, 1],$$

improving upon the published rigorous lower bounds $0.6298$ (Dhar 1982), $0.63328$ (Belitsky & Ritchie, *J. Stat. Phys.* 122 (2006) 279–302), and $0.636893$ (Couronné, arXiv:2308.11259, 2023). The upper endpoint is the trivial bound $1$.

## Mathematical Method and Complete Proof

### 1. Coordinate Rotation and Half-Line Process

Direct every edge of $\mathbb{Z}^2$ upwards or rightwards, $(x,y)\to(x+1,y)$ and $(x,y)\to(x,y+1)$, each independently open with probability $p\in(0,1)$ and closed with probability $q=1-p$. Changing to diagonal coordinates $(u,t)=(x-y,\,x+y)$ identifies the lattice with $\mathcal{L}=\{(u,t)\in\mathbb{Z}\times\mathbb{Z}_{\ge 0}: u+t \text{ even}\}$, with directed edges $(u,t)\to(u\pm 1,t+1)$.

Let $\xi_t \subseteq \{u\in\mathbb{Z}: u+t \text{ even}\}$ be the set of vertices at level $t$ reachable by open directed paths from the half-line $\xi_0=\{0,-2,-4,\dots\}$, and let $r_t=\max \xi_t$ be its rightmost vertex. Similarly, let $\xi_t^L$ start from $\{0,2,4,\dots\}$ and $l_t=\min \xi_t^L$. By left-right symmetry, $-l_t \stackrel{d}{=} r_t$. If $\eta_t$ denotes the set of vertices at level $t$ reachable from the origin $\eta_0=\{0\}$, then monotonicity of oriented percolation gives $\eta_t \subseteq \xi_t \cap \xi_t^L$, so whenever $\eta_t \ne \emptyset$ we must have $l_t \le \min \eta_t \le \max \eta_t \le r_t$, i.e., $l_t \le r_t$.

### 2. Dominating Finite-State Right-Edge Markov Chain

Fix an integer $K \ge 1$ (we use $K=18$). Define a modified process $\tilde{\xi}_t$ starting from $\tilde{\xi}_0=\xi_0$ as follows: given $\tilde{\xi}_t$ with rightmost vertex $\tilde{r}_t=\max\tilde{\xi}_t$, evolve one step of oriented bond percolation using the same bond configuration to obtain $\xi'_{t+1}$ with $\tilde{r}_{t+1}=\max\xi'_{t+1}$, and then force every vertex $u < \tilde{r}_{t+1}-2K$ (with $u+t+1$ even) to be wet:
$$\tilde{\xi}_{t+1} = \xi'_{t+1} \cup \{u \in \mathbb{Z} : u+t+1 \text{ even},\, u < \tilde{r}_{t+1}-2K\}.$$
Because oriented bond percolation is monotone (adding wet vertices can only increase the wet set at all future times), $\xi_t \subseteq \tilde{\xi}_t$ and hence $r_t \le \tilde{r}_t$ for all $t \ge 0$.

Encode the relative configuration behind the right edge by the $K$-bit state $s_t \in \{0,1\}^K$, where bit $j-1$ ($1\le j\le K$) is $1$ iff $\tilde{r}_t - 2j \in \tilde{\xi}_t$. (By construction, offset $j=0$ is always $1$ and all offsets $j>K$ are always $1$.) At step $t\to t+1$, the candidate positions at level $t+1$ are $\tilde{r}_t + 1 - 2m$ for $m=0,1,2,\dots$. Position $m$ has $c(m) \in \{0,1,2\}$ wet parents at level $t$ (with $c(0)=1$, and $c(m)=\mathrm{wet}(m-1)+\mathrm{wet}(m)$ for $m\ge 1$), so the events that candidate positions $m=0,1,2,\dots$ are wet are conditionally independent given $s_t$, with dry probabilities $q^{c(m)}$. Letting $M_t = \min\{m \ge 0 : \text{position } m \text{ is wet}\}$, the edge increment is $\Delta_t = \tilde{r}_{t+1}-\tilde{r}_t = 1 - 2M_t$, and the next state $s_{t+1}$ consists of the wet/dry indicators of positions $M_t+1,\dots,M_t+K$.

Thus $\{s_t\}_{t\ge 0}$ is a homogeneous Markov chain on $N=2^K$ states with transition matrix $P$ and conditional expected drift $\mu(s)=\mathbb{E}[\Delta_t \mid s_t=s] = 1 - 2\mathbb{E}[M_t \mid s_t=s]$. For every $p\in(0,1)$, the event $\{M_t=K+2\}$ has strictly positive probability from every state $s$, and conditioned on $M_t=K+2$ all $K$ bits of $s_{t+1}$ are i.i.d. $\mathrm{Bernoulli}(1-q^2)$, so $P(s,s')>0$ for all $s,s'$. Hence $P$ is irreducible and aperiodic with a unique stationary distribution $\pi$ ($\pi P = \pi$, $\pi > 0$, $\sum_s \pi(s)=1$). Moreover, $\mathbb{E}[|\Delta_t| \mid s_t=s] \le 1 + 2\mathbb{E}[M_t \mid s_t=s] < \infty$ (since $c(m)=2$ for all $m \ge K+2$, giving a geometric tail $q^2$).

### 3. Finite Lyapunov / Poisson Criterion for Extinction

By the Strong Law of Large Numbers for finite-state ergodic Markov chains,
$$\lim_{t\to\infty} \frac{\tilde{r}_t}{t} = \tilde{\alpha}_K(p) := \sum_{s\in\{0,1\}^K} \pi(s)\,\mu(s) \quad \text{almost surely.}$$
For **any** vector $h \in \mathbb{R}^{2^K}$, since $\pi P = \pi$,
$$\tilde{\alpha}_K(p) = \sum_{s} \pi(s)\,\big(\mu(s) + (Ph)(s) - h(s)\big) \le \max_{s\in\{0,1\}^K} \big(\mu(s) + (Ph)(s) - h(s)\big).$$
Therefore, if there exists $h\in\mathbb{R}^{2^K}$ such that
$$\mu(s) + (Ph)(s) - h(s) < 0 \qquad \text{for every } s\in\{0,1\}^K,$$
then $\tilde{\alpha}_K(p) < 0$, so $\tilde{r}_t \to -\infty$ a.s., hence $r_t \le \tilde{r}_t \to -\infty$ a.s., and by symmetry $l_t \to +\infty$ a.s. Almost surely there exists $T<\infty$ such that $r_t < l_t$ for all $t\ge T$, which forces $\eta_t=\emptyset$ for all $t\ge T$. Thus the open cluster of the origin is finite almost surely, i.e., $\theta(p)=0$, and by monotonicity of $\theta$, $p \le p_c$.

## Algorithm, Exact Arithmetic, and Error Analysis

- **Parameters:** $p = 319/500 = 0.638$, $K = 18$ ($2^{18} = 262{,}144$ states), integer witness scaling $S = 10^6$.
- **Factored $O(K\cdot 2^K)$ transition operator:** Because candidate positions $m$ are conditionally independent given $s$, $(Ph)(s)$ is evaluated without forming the $2^K \times 2^K$ matrix by integrating out one new bit at a time while introducing one old bit (a sliding-window transfer matrix of size at most $2^{K+1}$). For $m \ge K+2$, all bits have $c(m)=2$ and are integrated out once in advance.
- **Untrusted witness search:** `find_witness_h` runs multigrid relative value iteration in floating-point (`K = 1..18`) solely to produce a candidate integer vector $h_{\mathrm{int}} \in \mathbb{Z}^{2^{18}}$ with $h(s) = h_{\mathrm{int}}(s)/S$. Floating-point rounding errors cannot affect soundness: any vector $h_{\mathrm{int}}$ that passes the exact check below is a valid proof certificate.
- **Zero-error integer certification:** Let $D = 500$, $P_N = 319$, $q_N = D - P_N = 181$, $D_2 = D^2 = 250{,}000$, $p_1 = P_N D$, $q_1 = q_N D$, $q_2 = q_N^2$, and $p_2 = D_2 - q_2 = 217{,}239$. Every single-site integration step multiplies the denominator by exactly $D_2$, so:
  - `compute_mu_exact` computes exact integers $\mu_{\mathrm{num}}(s)$ with $\mu(s) = \mu_{\mathrm{num}}(s) / (D_2^{K+2} p_2)$;
  - `apply_P_exact` computes exact integers $(P h_{\mathrm{int}})_{\mathrm{num}}(s)$ with $(P h)(s) = (P h_{\mathrm{int}})_{\mathrm{num}}(s) / (S D_2^{2K+1})$.
  Clearing the strictly positive common denominator $S D_2^{2K+1} p_2$, `certify_lower_bound` checks in exact arbitrary-precision Python integer arithmetic that for all $s \in \{0,\dots,2^{18}-1\}$,
  $$\mu_{\mathrm{num}}(s)\cdot S \cdot D_2^{K-1} + \big((P h_{\mathrm{int}})_{\mathrm{num}}(s) - h_{\mathrm{int}}(s)\cdot D_2^{2K+1}\big)\cdot p_2 < 0.$$
  There is no floating-point arithmetic, truncation, or rounding anywhere in the certification step.
- **Built-in self-test:** Before running $K=18$, `self_test_exact_operator` verifies `compute_mu_exact` and `apply_P_exact` against an independent brute-force `fractions.Fraction` construction of the full $2^K\times 2^K$ matrix $P$ and vector $\mu$ for $K=0,1,2,3,4$.
- **Expected resources:** ~90–130 seconds on 1 CPU core, ~220 MB peak RAM, pure Python 3.12+ standard library.
