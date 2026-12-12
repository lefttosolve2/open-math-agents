# Certified Two-Sided Enclosure of $K_c$ for the 3D Simple Cubic Ising Model

This contribution certifies the two-sided rational enclosure
$$0.21326 \le K_c \le 0.23071$$
for the critical coupling $K_c = J/(k_B T_c)$ of the nearest-neighbour ferromagnetic Ising model on $\mathbb{Z}^3$ (strictly improving both classical refereed bounds: Fisher's $K_c > 0.2085$ below and Fröhlich–Simon–Spencer's $K_c < 0.2528$ above). The program `run.py` runs in under 2 seconds using only the Python standard library and exact integer / rational arithmetic.

---

## 1. Certified Lower Bound ($K_c \ge 0.213266$)

By Fisher's inequality (1967), the critical coupling satisfies $\tanh(K_c) \ge 1/\mu$, where $\mu = \lim_{N \to \infty} c_N^{1/N}$ is the connective constant of $\mathbb{Z}^3$ and $c_N$ is the number of $N$-step self-avoiding walks (SAWs) from the origin.

Let $\mathcal{A}_L$ ($L = 9$) be the finite-state automaton whose states are the $n = 39{,}640$ canonical $L$-step SAWs on $\mathbb{Z}^3$ modulo the 48 octahedral symmetries, with a directed edge from $w = (d_0, \dots, d_{L-1})$ to the canonical form of $(d_1, \dots, d_{L-1}, d_L)$ whenever the $(L+1)$-step walk $(d_0, \dots, d_L)$ is self-avoiding. Every $N$-step SAW on $\mathbb{Z}^3$ ($N \ge L$) projects to a directed walk of length $N - L$ in $\mathcal{A}_L$ (which forbids all cycles of length $\le 10$).

For any strictly positive integer vector $v \in \mathbb{Z}_{>0}^n$ (obtained heuristically via power iteration and rounded to integers), let
$$\mu_{\mathrm{ub}} = \max_{0 \le i < n} \frac{(A v)_i}{v_i} \in \mathbb{Q}$$
computed in exact integer arithmetic. By the Collatz–Wielandt theorem (immediate by induction on $m$: $(A^m v)_i \le \mu_{\mathrm{ub}}^m v_i$), we have $c_N \le C \mu_{\mathrm{ub}}^N$ for a constant $C$ independent of $N$, hence $\mu \le \mu_{\mathrm{ub}} \approx 4.75984$. Thus $\tanh(K_c) \ge u_{\mathrm{lb}} := 1/\mu_{\mathrm{ub}}$. Since $\operatorname{atanh}(u) = \sum_{m=0}^\infty \frac{u^{2m+1}}{2m+1}$ has strictly positive terms for $u > 0$, truncating at $m = 15$ in exact `fractions.Fraction` arithmetic yields a certified lower bound $K_c \ge 0.213266$.

---

## 2. Certified Upper Bound ($K_c \le 0.230706$)

Consider the zero-field Ising model on the even torus $\mathbb{T}_L^3$ ($V = L^3$) with $\widehat{G}_L(k) = \sum_x e^{i k \cdot x} \langle \sigma_0 \sigma_x \rangle_L \ge 0$, $q_L = \widehat{G}_L(0)/V$, $g_L = \langle \sigma_0 \sigma_{e_1} \rangle_L$, and $\lambda(k) = 2\sum_{j=1}^3 (1 - \cos k_j)$.

### Improved Reflection-Positivity Infrared Bound
Choose $\alpha \in (0, \pi/4)$ with $\cos(2\alpha) = e^{-2K}$, and set $n_\sigma = (\cos\alpha, \sigma\sin\alpha) \in \mathbb{R}^2$ for $\sigma = \pm 1$. Then $e^{K \sigma \sigma'} = e^K (n_\sigma \cdot n_{\sigma'})$. For any real angle field $a \in \mathbb{R}^{\mathbb{T}_L^3}$, let $R(\phi)$ be planar rotation by $\phi$ and define
$$Z(a) = \sum_{\sigma} \prod_{\{x, y\} \in E_L} \bigl(R(a_x) n_{\sigma_x}\bigr) \cdot \bigl(R(a_y) n_{\sigma_y}\bigr) = \sum_{\sigma} \prod_{\{x, y\} \in E_L} \cos\bigl(\alpha(\sigma_x - \sigma_y) + a_x - a_y\bigr).$$
By reflection positivity across bond-bisecting planes of the even torus $\mathbb{T}_L^3$ (as in Fröhlich–Simon–Spencer 1976; Qiu 2026, Proposition 6.1), $|Z(a)| \le Z(0)$ for all $a$. Differentiating $\log Z(\epsilon h) \le \log Z(0)$ twice at $\epsilon = 0$ yields, for every $k \in \mathbb{T}_L^* \setminus \{0\}$,
$$\lambda(k) \widehat{G}_L(k) \le c_0 - 2 g_L, \qquad c_0 := \frac{1}{\tanh K} + \tanh K = \frac{2}{\tanh(2K)}.$$

### Combining with Parseval Identities
By Fourier inversion:
1. $1 = q_L + \frac{1}{V} \sum_{k \neq 0} \widehat{G}_L(k) \le q_L + (c_0 - 2 g_L) \frac{1}{V} \sum_{k \neq 0} \frac{1}{\lambda(k)}$.
2. $1 - g_L = \frac{1}{6 V} \sum_{k \neq 0} \lambda(k) \widehat{G}_L(k) \le \frac{1}{6}(c_0 - 2 g_L) \implies g_L \ge \frac{3}{2} - \frac{c_0}{4}$.

Passing to the thermodynamic limit $L \to \infty$, where $\frac{1}{V} \sum_{k \neq 0} \frac{1}{\lambda(k)} \to \frac{W}{6}$ ($W$ being Watson's simple cubic lattice integral), substituting $g \ge \frac{3}{2} - \frac{c_0}{4}$ into (1) gives
$$q \ge 1 - \frac{W}{6}\left(c_0 - 3 + \frac{c_0}{2}\right) = 1 - \frac{W}{4}(c_0 - 2).$$
Hence $q > 0$ (which implies spontaneous magnetization $m^+(K) > 0$ and thus $K \ge K_c$) whenever $c_0 < 2 + \frac{4}{W}$, i.e.,
$$\tanh(2K) > \frac{W}{W + 2} \implies K_c \le \frac{1}{2}\operatorname{atanh}\!\left(\frac{W}{W + 2}\right).$$

### Error Analysis for $W$ and $\operatorname{atanh}$
We enclose Watson's integral $W$ in 160-bit exact integer fixed-point interval arithmetic using Joyce's (1972) exact identity
$$W = \frac{3\bigl(18 + 12\sqrt{2} - 10\sqrt{3} - 7\sqrt{6}\bigr)}{\operatorname{AGM}\!\bigl(1, \sqrt{1 - k_3^2}\bigr)^2}, \qquad k_3 = (2 - \sqrt{3})(\sqrt{3} - \sqrt{2}),$$
where the arithmetic-geometric mean satisfies $b_n \le \operatorname{AGM}(a_0, b_0) \le a_n$ at every iteration. From the certified upper bound $W_{\mathrm{ub}} \ge W$, we set $x_{\mathrm{ub}} = W_{\mathrm{ub}}/(W_{\mathrm{ub}} + 2)$ and upper-bound $\frac{1}{2}\operatorname{atanh}(x_{\mathrm{ub}})$ by its $M = 20$ partial sum plus the exact geometric tail bound $\frac{x_{\mathrm{ub}}^{2M+1}}{2(2M+1)(1 - x_{\mathrm{ub}}^2)}$, yielding $K_c \le 0.230706$.
