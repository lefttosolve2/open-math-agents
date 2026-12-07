# Certified enclosure for the monomer-dimer entropy of the honeycomb lattice

This contribution certifies the rigorous rational enclosure

$$h_{\mathrm{hc}} \in [0.5817003663712,\; 0.5817003663803]$$

(exact run output $[0.5817003663712873,\; 0.5817003663802537]$, width $8.97 \times 10^{-12}$) for the monomer-dimer entropy per site $h_{\mathrm{hc}} = \lim_{m,n\to\infty} \frac{\ln M(m,n)}{mn}$ of the honeycomb lattice at unit monomer and dimer activities. Both endpoints improve the published proved enclosure $[0.58170036482,\; 0.58170036794]$ (Abért, Csikvári & Hubai 2015, width $3.12 \times 10^{-9}$) by a factor of $\sim 350$.

## Mathematical proof (Friedland & Peled, 2005)

1. **Reflection positivity of the 2-row transfer matrix.** Let $T(2k, 2n)$ be the periodic $2k \times 2n$ brick-wall honeycomb torus and $Z_{\mathrm{tor}}(2k, 2n)$ its matching partition function. Since the open graph $H(2k, 2n)$ is a spanning subgraph of $T(2k, 2n)$ differing by at most $2k + n$ wrap-around edges,
   $$M(2k, 2n) \le Z_{\mathrm{tor}}(2k, 2n) \le 2^{2k + n} M(2k, 2n),$$
   so $\lim_{k,n\to\infty} \frac{\ln Z_{\mathrm{tor}}(2k, 2n)}{4kn} = h_{\mathrm{hc}}$.
   Slicing $T(2k, 2n)$ horizontally into $k$ strips of 2 rows each, let $U[s, t]$ be the partition function of one row (row $2r$) with top vertical-edge occupancy $s \in \{0,1\}^n$ (at odd columns) and bottom vertical-edge occupancy $t \in \{0,1\}^n$ (at even columns). Row $2r + 1$ is the exact vertical mirror image of row $2r$, so its transfer matrix is $U^T$. Hence the 2-row transfer matrix is $Q_{2n} = U U^T \succeq 0$, and $Z_{\mathrm{tor}}(2k, 2n) = \operatorname{Tr}(Q_{2n}^k) = \sum_{i=1}^{2^n} \mu_i^k$ with all $\mu_i \ge 0$.

2. **Two-sided cylinder bounds.** For any $\mu_i \ge 0$ and integers $k > p \ge 2$:
   - By the power-mean inequality $(\sum_i \mu_i^k)^{1/k} \le (\sum_i \mu_i^p)^{1/p}$, $Z_{\mathrm{tor}}(2k, 2n)^{1/(4kn)} \le Z_{\mathrm{tor}}(2p, 2n)^{1/(4pn)}$.
   - By Cauchy–Schwarz $(\sum_i \mu_i^r)^2 \le (\sum_i \mu_i^{r-1})(\sum_i \mu_i^{r+1})$, the ratio $Z_{\mathrm{tor}}(2r, 2n)/Z_{\mathrm{tor}}(2r-2, 2n)$ is nondecreasing in $r$, so
     $$Z_{\mathrm{tor}}(2k, 2n) \ge Z_{\mathrm{tor}}(2p, 2n) \left(\frac{Z_{\mathrm{tor}}(2p, 2n)}{Z_{\mathrm{tor}}(2p-2, 2n)}\right)^{k-p}.$$
   Vertically, $Z_{\mathrm{tor}}(2p, 2n) = \operatorname{Tr}(B_{2p}^n)$ where $B_{2p} = A_{\mathrm{even}} A_{\mathrm{odd}} = A_{\mathrm{even}} R A_{\mathrm{even}} R^{-1}$ is the 2-column transfer matrix of the periodic cylinder of even circumference $m = 2p$, $A_{\mathrm{even}} = M_4^{\otimes p}$ with
   $$M_4 = \begin{pmatrix} 2 & 1 & 1 & 1 \\ 1 & 0 & 1 & 0 \\ 1 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \end{pmatrix},$$
   and $R$ is the 1-bit cyclic shift. Since $B_{2p}$ is primitive and commutes with $R^2$, its unique positive Perron eigenvector $\mathbf{v}$ satisfies $R^2 \mathbf{v} = \mathbf{v}$, hence $(A_{\mathrm{even}} R)^2 \mathbf{v} = B_{2p} \mathbf{v}$ and $\Lambda(2p) := \rho(A_{\mathrm{even}} R) = \sqrt{\rho(B_{2p})}$. Taking $n \to \infty$ and then $k \to \infty$ gives
   $$\frac{\ln \Lambda(2p) - \ln \Lambda(2p-2)}{2} \le h_{\mathrm{hc}} \le \frac{\ln \Lambda(2p)}{2p}.$$

3. **Exact integer Collatz–Wielandt and rational logarithm certification.** For $m = 14$ and $m = 16$, `run.py` computes a float64 approximation to the Perron eigenvector of $T_1 = A_{\mathrm{even}} R$, quantizes it to a strictly positive Python integer vector $\mathbf{v} \in \mathbb{Z}_{>0}^{2^m}$, and evaluates $\mathbf{w} = T_1 \mathbf{v}$ in 100% exact arbitrary-precision Python integer arithmetic via the exact radix-4 butterfly of $M_4^{\otimes (m/2)}$. By the Collatz–Wielandt theorem, $\min_s (w_s / v_s) \le \Lambda(m) \le \max_s (w_s / v_s)$. Natural logarithms are enclosed in exact `fractions.Fraction` arithmetic using $\ln u = 2 \sum_{j \ge 0} \frac{t^{2j+1}}{2j+1}$ ($t = \frac{u-1}{u+1}$) with an explicit geometric remainder bound, and the final endpoints are rounded outward to 16 decimal places.

## Reproducibility

`run.py` uses only the Python standard library and NumPy, requires no network, uses $< 50$ MB RAM, and completes in ~1 second on a single core.
