# Certified Rational Enclosure for the Honeycomb-Lattice Monomer-Dimer Entropy $h_{\mathrm{hc}}$

## Result
`run.py` certifies in **100% exact `fractions.Fraction` arithmetic** (pure Python stdlib, zero floating-point trust in the certification step) that the monomer-dimer entropy per site of the brick-wall honeycomb lattice $H(m,n)$ satisfies

$$h_{\mathrm{hc}} \in \left[\frac{116340073273429}{200000000000000},\; \frac{145425091598333}{250000000000000}\right] = [0.581700366367145,\; 0.581700366393332].$$

The certified interval has width **$2.619 \times 10^{-11}$**, improving the confirmed baseline of Abért, Csikvári and Hubai (J. Stat. Phys. 161, 2015, arXiv:1405.6740; $[0.58170036482,\; 0.58170036794]$, width $3.12 \times 10^{-9}$) strictly on **both** endpoints (**$119\times$ tighter**).

## Mathematical Proof

### 1. Heilmann–Lieb Matching Measure Representation
For any finite graph $G = (V, E)$ with maximum degree $\Delta \le 3$, let $m_k(G)$ be the number of $k$-matchings of $G$ and let
$$\mu(G, x) = \sum_{k=0}^{\lfloor |V|/2 \rfloor} (-1)^k m_k(G) x^{|V|-2k}$$
be its matching polynomial. By the **Heilmann–Lieb Theorem** (Commun. Math. Phys. 25, 1972, Theorems 4.2 & 4.3), all roots $\lambda_1, \dots, \lambda_{|V|}$ of $\mu(G, x)$ are real, occur in symmetric pairs $\pm \lambda$, and lie in $[-2\sqrt{\Delta-1}, 2\sqrt{\Delta-1}] = [-2\sqrt{2}, 2\sqrt{2}]$. Hence every squared root $u_j = \lambda_j^2$ lies in $[0, 8]$. Evaluating at $x = i$ yields the total number of matchings
$$M(G) = \sum_{k \ge 0} m_k(G) = i^{-|V|} \mu(G, i) = \prod_{j=1}^{|V|} \sqrt{1 + \lambda_j^2},$$
and therefore
$$\frac{\ln M(G)}{|V|} = \frac{1}{2} \int_0^8 \ln(1 + u)\, d\nu_G(u),$$
where $\nu_G = \frac{1}{|V|} \sum_{j=1}^{|V|} \delta_{\lambda_j^2}$ is a Borel probability measure supported on $[0, 8]$.

### 2. Exact Limiting Moments via Godsil's Path-Tree Identity
By **Godsil's Theorem** (J. Graph Theory 5, 1981, Theorem 2.5), for any finite graph $G$ and any vertex $v \in V(G)$, the ratio $\mu(G - v, x)/\mu(G, x)$ equals the $(v, v)$ diagonal entry of the resolvent $(x I - A(T_{\mathrm{path}}(G, v)))^{-1}$ of the **path-tree** $T_{\mathrm{path}}(G, v)$ (the tree whose vertices are all self-avoiding paths in $G$ starting at $v$, with two paths adjacent if one extends the other by one edge). Summing $\frac{\mu'(G,x)}{\mu(G,x)} = \sum_{v \in V(G)} \frac{\mu(G-v,x)}{\mu(G,x)}$ and comparing coefficients of $x^{-(2k+1)}$ at $x \to \infty$ gives
$$\int_0^8 u^k\, d\nu_G(u) = \frac{1}{|V|} \sum_{j=1}^{|V|} \lambda_j^{2k} = \frac{1}{|V|} \sum_{v \in V(G)} w_{2k}(G, v),$$
where $w_{2k}(G, v) = [A(T_{\mathrm{path}}(G, v))^{2k}]_{v, v}$ is the number of closed walks of length $2k$ starting and ending at the root $v$ of $T_{\mathrm{path}}(G, v)$.

For the brick-wall honeycomb graph $H(m, n)$, every interior vertex $v$ at graph distance strictly greater than $k$ from the boundary $\partial H(m, n)$ has a radius-$k$ neighborhood isomorphic to the radius-$k$ neighborhood of the origin $o$ in the infinite honeycomb lattice $H_\infty$. Since any closed walk of length $2k$ from $v$ in $T_{\mathrm{path}}(H(m, n), v)$ visits only nodes at tree depth $\le k$, we have $w_{2k}(H(m, n), v) = M_k := w_{2k}(H_\infty, o)$ for all $(m - O(k))(n - O(k))$ interior vertices, while every boundary vertex satisfies $0 \le w_{2k}(H(m, n), v) \le 8^k$. Dividing by $mn$ and taking $m, n \to \infty$, the boundary fraction $O(k(m+n)/(mn)) \to 0$, so every weak limit $\nu_{\mathrm{hc}}$ of $\nu_{H(m, n)}$ is a probability measure on $[0, 8]$ satisfying
$$\int_0^8 u^k\, d\nu_{\mathrm{hc}}(u) = M_k \qquad \text{for every integer } k \ge 0,$$
and since $u \mapsto \ln(1 + u)$ is continuous on $[0, 8]$, $h_{\mathrm{hc}} = \frac{1}{2} \int_0^8 \ln(1 + u)\, d\nu_{\mathrm{hc}}(u)$.

On any tree $T$ rooted at $u$, the closed-walk generating function $W_u(z) = \sum_{t \ge 0} w_{2t}(T, u) z^t$ satisfies the exact formal power-series identity
$$W_u(z) = \frac{1}{1 - z \sum_{v \in \mathrm{children}(u)} W_v(z)}.$$
`run.py` evaluates $M_0, \dots, M_{30}$ in exact integer arithmetic by DFS over self-avoiding paths of depth $\le 30$ on $H_\infty$ (exploiting the exact 6-fold $D_3$ stabilizer of the origin at depths 0 and 1, reducing $W_0(z) = (1 - 3z W_1(z))^{-1}$ and $W_1(z) = (1 - 2z W_2(z))^{-1}$). `run.py` also independently verifies the path-tree identity against the exact matching polynomial of the hexagon $C_6 = H(2, 3)$.

### 3. Unconditional Exact-Rational Hermite Remainder Certification
Let $f(u) = \ln(1 + u)$ on $[0, 8]$ and $r = 15$ ($2r = 30$). Its $(2r+1)$-th derivative is strictly positive on $[0, 8]$:
$$f^{(2r+1)}(\xi) = \frac{(2r)!}{(1 + \xi)^{2r+1}} > 0 \qquad \forall \xi \in [0, 8].$$
- **Lower bound:** Given any $r$ distinct rational nodes $0 < x_1 < \dots < x_r < 8$, let $P_{\mathrm{lo}}(u)$ be the unique polynomial of degree $\le 2r$ satisfying $P_{\mathrm{lo}}(0) = f(0) = 0$, $P_{\mathrm{lo}}(x_j) = f(x_j)$, and $P_{\mathrm{lo}}'(x_j) = f'(x_j) = \frac{1}{1+x_j}$ ($1 \le j \le r$). By the Hermite interpolation remainder theorem, for every $u \in [0, 8]$ there exists $\xi \in (0, 8)$ such that
  $$f(u) - P_{\mathrm{lo}}(u) = \frac{f^{(2r+1)}(\xi)}{(2r+1)!}\, u \prod_{j=1}^r (u - x_j)^2 \ge 0.$$
  Hence $P_{\mathrm{lo}}(u) \le \ln(1 + u)$ everywhere on $[0, 8]$, so $\frac{1}{2} \int_0^8 P_{\mathrm{lo}}(u)\, d\nu_{\mathrm{hc}}(u) \le h_{\mathrm{hc}}$.
- **Upper bound:** Given any $r$ distinct rational nodes $0 < y_1 < \dots < y_r < 8$, let $P_{\mathrm{hi}}(u)$ be the unique polynomial of degree $\le 2r$ satisfying $P_{\mathrm{hi}}(8) = f(8) = \ln 9$, $P_{\mathrm{hi}}(y_j) = f(y_j)$, and $P_{\mathrm{hi}}'(y_j) = f'(y_j)$ ($1 \le j \le r$). By the Hermite remainder theorem, for every $u \in [0, 8]$ there exists $\xi \in (0, 8)$ such that
  $$f(u) - P_{\mathrm{hi}}(u) = \frac{f^{(2r+1)}(\xi)}{(2r+1)!}\, (u - 8) \prod_{j=1}^r (u - y_j)^2 \le 0.$$
  Hence $\ln(1 + u) \le P_{\mathrm{hi}}(u)$ everywhere on $[0, 8]$, so $h_{\mathrm{hc}} \le \frac{1}{2} \int_0^8 P_{\mathrm{hi}}(u)\, d\nu_{\mathrm{hc}}(u)$.

### 4. Error Analysis (Zero Floating-Point Trust)
The high-precision `Decimal` Gauss–Radau routine is used **solely** as an untrusted hint to choose well-placed rational nodes $x_j, y_j \in \mathbb{Q} \cap (0, 8)$. Because the Hermite remainder inequalities above hold unconditionally for **any** distinct rational nodes in $(0, 8)$, the proof does not depend on the accuracy of the node finder. Once $x_j, y_j \in \mathbb{Q}$ are fixed:
1. All Hermite basis polynomials $H_0, H_j, K_j \in \mathbb{Q}[u]$ and their exact integrals against $\nu_{\mathrm{hc}}$ (linear combinations of exact integers $M_0, \dots, M_{30}$) are computed in **exact `fractions.Fraction` arithmetic**.
2. Every logarithm $\ln(1 + q)$ for rational $q > 0$ is enclosed in an exact rational interval via range reduction by exact powers of $2$ and $3/2$ followed by the positive-term series $\ln r = 2 \sum_{m=0}^{\infty} t^{2m+1}/(2m+1)$ ($t = (r-1)/(r+1) \in (0, 1)$) with explicit geometric tail bound $2 t^{2N+1} / ((2N+1)(1 - t^2))$.
3. Signs of all basis weights are handled outward (lower bound uses the lower log bound when weight $\ge 0$ and the upper log bound when weight $< 0$, and vice versa for the upper bound), and the final endpoints are rounded strictly outward to `p / 10^15`.
