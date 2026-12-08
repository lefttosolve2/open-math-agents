# henon-map-topological-entropy: certified enclosure

Problem: https://lefttosolve.com/physics/p/henon-map-topological-entropy

## Claimed Interval

$$h = h_{\mathrm{top}}(H|_K) \in \left[\frac{46469}{100000},\ \frac{65583}{100000}\right] = [0.46469,\ 0.65583].$$

- **Lower bound (`46469/100000`):** Known refereed bound from Newhouse, Berz, Grote, and Makino (*Contemp. Math.* 469, 2008, pp. 243–270), explicitly permitted by the problem brief for a one-sided upper-bound contribution.
- **Upper bound (`65583/100000`, certified by `run.py` as `32791469141/50000000000` $\approx 0.65582938282 < \log 2 \approx 0.693147$):** Proved from first principles in exact integer arithmetic by `run.py`.

---

## Proof and Method

Let $H(x, y) = \bigl(1 + y - \tfrac{7}{5}x^2,\ \tfrac{3}{10}x\bigr)$ and $K = \{z \in \mathbb{R}^2 : \{H^n(z) : n \in \mathbb{Z}\}\text{ is bounded}\}$.

### 1. Certified Bounding Square $K \subseteq [-2, 2]^2$

For any $(x, y) \notin [-2, 2]^2$, we have $\max(|x|, |y|) > 2$:

- **Forward escape ($|x| \ge |y|$ and $|x| > 2$):** Let $(x_1, y_1) = H(x, y)$. Then
  $$|x_1| = \left|1 + y - \tfrac{7}{5}x^2\right| \ge \tfrac{7}{5}|x|^2 - |x| - 1 = |x|\!\left(\tfrac{7}{5}|x| - 1 - \tfrac{1}{|x|}\right) > 1.3\,|x| > 2,$$
  and $|y_1| = \tfrac{3}{10}|x| < |x| < |x_1|$. By induction, $|x_n| > 1.3^n |x| \to \infty$ as $n \to +\infty$, so $(x, y) \notin K$.
- **Backward escape ($|y| > |x|$ and $|y| > 2$):** Let $(x_{-1}, y_{-1}) = H^{-1}(x, y) = \bigl(\tfrac{10}{3}y,\ x - 1 + \tfrac{140}{9}y^2\bigr)$. Then $|x_{-1}| = \tfrac{10}{3}|y| > 3|y| > 2$ and
  $$|y_{-1}| \ge \tfrac{140}{9}|y|^2 - |y| - 1 = |x_{-1}|\!\left(\tfrac{14}{3}|y| - \tfrac{3}{10} - \tfrac{3}{10|y|}\right) > 8\,|x_{-1}| > |x_{-1}| > 3|y| > 2.$$
  By induction, $|y_{-n}| > 3^n |y| \to \infty$ as $n \to +\infty$, so $(x, y) \notin K$.

Hence $K \subseteq [-2, 2]^2$.

### 2. Exact Integer Box Cover and Strongly Connected Components

On the dyadic grid $S = 2^\ell$ ($\ell = 1, \dots, 10$, reaching $S = 1024$), each grid cell is the closed rectangle $B(i_x, i_y) = [i_x/S, (i_x+1)/S] \times [i_y/S, (i_y+1)/S]$.

For any two cells $B(i_x, i_y)$ and $B(j_x, j_y)$, a point $(x, y) \in B(i_x, i_y)$ with $(x', y') = H(x, y) \in B(j_x, j_y)$ must satisfy $u := 3Sx = 10Sy' \in [\max(3i_x, 10j_y), \min(3(i_x+1), 10(j_y+1))]$ and
$$45S(Sy) = 45S(Sx' - S) + 7u^2 \in 45S[i_y, i_y+1].$$
`box_image_bbox` computes an outward-rounded integer bounding box of $H(B(i_x, i_y))$, and `exact_intersects` checks the necessary integer inequalities above. Thus the directed graph $\mathcal{G}$ includes an edge $B \to B'$ whenever $H(B) \cap B' \neq \emptyset$.

Let $\mu \in \mathcal{E}(K, H)$ be any ergodic $H$-invariant Borel probability measure on $K$, and let $\mathcal{S}(\mu) = \{B \in \mathcal{B} : \mu(B) > 0\}$. By ergodicity and $H$-invariance of $\mu$, for every $B_1, B_2 \in \mathcal{S}(\mu)$ there exists a point $z \in B_1$ whose entire orbit lies in $\bigcup_{B \in \mathcal{S}(\mu)} B$ and satisfies $H^n(z) \in B_2$ for some $n \ge 1$. Hence $\mathcal{S}(\mu)$ lies inside a single nontrivial strongly connected component (SCC) $C$ of $\mathcal{G}$, and $\mu(\mathrm{Inv}(C)) = 1$ where $\mathrm{Inv}(C) = \bigcap_{n \in \mathbb{Z}} H^n(\bigcup_{B \in C} B)$. Discarding boxes outside nontrivial SCCs before each subdivision therefore preserves the covering of $\mathrm{supp}(\mu)$ for every $\mu \in \mathcal{E}(K, H)$.

At $S = 1024$, $\mathcal{G}$ has 4 nontrivial SCCs:
- `SCC 0` (31,753 boxes): the main attractor component.
- `SCC 1`, `SCC 2`, `SCC 3` (1 box each): three cells near the outer saddle fixed point $p_- \approx (-1.13135, -0.33941)$, all satisfying $x \le -1157/1024 < -1$.

### 3. Zero Entropy on Hyperbolic SCCs ($x \le -1$)

For any SCC $C$ whose boxes all satisfy $x \le -1$ (verified by `assert max_ix_plus_1 <= -S`), suppose $z, w \in \mathrm{Inv}(C)$. Write $H^n(z) = (x_n, y_n)$, $H^n(w) = (x'_n, y'_n)$, and $(\xi_n, \eta_n) = (x_n - x'_n, y_n - y'_n)$. Since $x_n, x'_n \le -1$ for all $n \in \mathbb{Z}$, we have $c_n := -\tfrac{7}{5}(x_n + x'_n) \ge \tfrac{14}{5} = 2.8$ and the exact algebraic identities
$$\xi_{n+1} = c_n \xi_n + \eta_n, \qquad \eta_{n+1} = \tfrac{3}{10}\xi_n.$$
- If $|\xi_0| \ge |\eta_0|$ and $(\xi_0, \eta_0) \neq (0, 0)$, induction gives $|\xi_{n+1}| \ge 1.8|\xi_n| > |\eta_{n+1}| = 0.3|\xi_n|$ for all $n \ge 0$, so $|\xi_n| \ge 1.8^n|\xi_0| \to \infty$, contradicting boundedness of $C$.
- If $|\eta_0| > |\xi_0|$, backward induction using $\xi_{n-1} = \tfrac{10}{3}\eta_n$ and $\eta_{n-1} = \xi_n - c_{n-1}\xi_{n-1}$ gives $|\xi_{n-1}| = \tfrac{10}{3}|\eta_n| > 3|\eta_n|$ and $|\eta_{n-1}| \ge 2.8|\xi_{n-1}| - |\xi_n| > 2.4|\xi_{n-1}| > 8|\eta_n| > |\xi_{n-1}|$, so $|\eta_{-k}| > 8^k|\eta_0| \to \infty$, again contradicting boundedness of $C$.

Thus $|\mathrm{Inv}(C)| \le 1$, so every $\mu \in \mathcal{E}(K, H)$ supported in $C$ is a Dirac mass with $h_\mu(H) = 0$.

### 4. Projective Bundle Lift and Coboundary Certificate on `SCC 0`

The Jacobian $DH(x, y) = \begin{pmatrix} -\frac{14}{5}x & 1 \\ \frac{3}{10} & 0 \end{pmatrix}$ depends only on $x$ and has constant determinant $-\tfrac{3}{10}$. We cover $\mathbb{RP}^1$ by 33 closed rational slope intervals across two charts:
- **Chart 0:** $u = (1, m)$ with $m \in [-1, 1]$ (25 subintervals, refined to width $1/2048$ near the unstable slope $m \approx -0.15595$ of the fixed point $p_+$).
- **Chart 1:** $u = (s, 1)$ with $s \in [-1, 1]$ (8 subintervals).

For each $x$-column $[i_x/S, (i_x+1)/S]$ and slope bin $b$, `proj_step_exact` computes in exact integer rational arithmetic:
1. A superset `proj_out[(ix, b)]` of all slope bins intersected by $DH(x)u$ for $x \in [i_x/S, (i_x+1)/S]$ and $u \in b$.
2. A rigorous integer upper bound `w_int` satisfying
   $$\frac{w_{\mathrm{int}}}{\mathrm{LOG\_SCALE}} \ge \sup_{x \in [i_x/S,(i_x+1)/S],\, u \in b} \frac{1}{2}\log\frac{\|DH(x)u\|_2^2}{\|u\|_2^2}, \qquad \mathrm{LOG\_SCALE} = 10^{12}.$$
   The logarithm bound `log_upper_int(p, q)` reduces $p/q = 2^e y$ with $y \in [7/10, 7/5]$ and bounds $\log y = 2\operatorname{atanh}\!\bigl(\tfrac{y-1}{y+1}\bigr)$ and $\log 2 = 2\operatorname{atanh}(\tfrac{1}{3})$ via truncated odd-power Taylor series with an explicit remainder bound $\tfrac{8}{3}|t|^{2K+1}/(2K+1)$, all in outward-rounded integer arithmetic (with `ceil_div(w, 2)` for the factor $\tfrac{1}{2}$).

Howard's policy iteration (`howard_implicit`) is run as an **untrusted oracle** to produce a candidate potential $\phi$ on the $31{,}753 \times 33 = 1{,}047{,}849$ lifted states, which is then rounded to integers `phi_int`. The certification step checks in **exact integer arithmetic** over every lifted edge $(i, b) \to (j, b')$ that
$$w_{\mathrm{int}}(i_x, b) + \phi_{\mathrm{int}}(j, b') - \phi_{\mathrm{int}}(i, b) \le U_{\mathrm{int}},$$
yielding $U_{\mathrm{int}} = 655{,}829{,}382{,}820$, i.e. $U = U_{\mathrm{int}} / 10^{12} = 32791469141 / 50000000000 \approx 0.65582938282$.

### 5. Deduction of $h_{\mathrm{top}}(H|_K) \le U$

For any $z \in \mathrm{Inv}(\mathrm{SCC}_0)$, any unit vector $u_0 \in S^1$, and any $n \ge 1$, choose lifted states $(i_k, b_k)$ containing $(H^k(z), DH^k(z)(\mathbb{R}u_0))$ for $k = 0, \dots, n$. Telescoping the coboundary inequality gives
$$\log\|DH^n(z)u_0\|_2 \le \sum_{k=0}^{n-1} \frac{w_{\mathrm{int}}(i_{x,k}, b_k)}{\mathrm{LOG\_SCALE}} \le n U + \frac{\phi_{\mathrm{int}}(i_0, b_0) - \phi_{\mathrm{int}}(i_n, b_n)}{\mathrm{LOG\_SCALE}} \le n U + C,$$
where $C = (\max \phi_{\mathrm{int}} - \min \phi_{\mathrm{int}})/\mathrm{LOG\_SCALE}$ is finite and independent of $n, z, u_0$. Taking $\sup_{\|u_0\|_2=1}$, dividing by $n$, and letting $n \to \infty$ yields $\lambda_1(z) \le U$ for every $z \in \mathrm{Inv}(\mathrm{SCC}_0)$.

Since $\det DH \equiv -\tfrac{3}{10}$, for every ergodic $\mu \in \mathcal{E}(K, H)$ we have $\lambda_1(\mu) + \lambda_2(\mu) = \log\tfrac{3}{10} < 0$, so $\lambda_2(\mu) < 0$. By Ruelle's inequality (1978), $h_\mu(H) \le \max(\lambda_1(\mu), 0) \le U$ when $\mu$ is supported on `SCC 0`, and $h_\mu(H) = 0$ when $\mu$ is supported on any other SCC. By the Variational Principle and ergodic decomposition,
$$h_{\mathrm{top}}(H|_K) = \sup_{\mu \in \mathcal{E}(K, H)} h_\mu(H) \le U = \frac{32791469141}{50000000000} < \frac{65583}{100000}.$$

---

## Parameters and Runtime

- **Dependencies:** Python 3 standard library only (`json`, `sys`, `time`, `fractions`); zero external packages.
- **Parameters:** `LEVEL = 10` ($S = 1024$), `LOG_SCALE = 10**12`, 33 rational slope bins.
- **Expected runtime:** ~25 seconds on a single CPU core, < 300 MB peak RAM.
