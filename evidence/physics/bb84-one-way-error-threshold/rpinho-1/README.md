# Certified Enclosure for the One-Way BB84 Error Threshold $p^*$

This contribution certifies the exact rational interval
$$p^* \in \left[\frac{267}{2000},\ \frac{1464466094067263}{10^{16}}\right] = [0.1335,\ 0.1464466094067263]$$
for the asymptotic one-way secret-key error threshold $p^*$ of symmetric BB84.

## 1. Upper Bound: $p^* \le 1464466094067263 / 10^{16}$

Let $p_u = 1464466094067263 / 10^{16}$ and $r_2 = 2 - 4p_u = 14142135623730948 / 10^{16}$. Since $0 < r_2^2 < 2$, we construct an explicit $8 \times 8$ real symmetric matrix $\rho_{ABB'}$ with exact rational entries (the $1 \to 2$ XZ-plane phase-covariant cloner of Moroder, Curty, and Lütkenhaus, *Phys. Rev. A* 74, 052301, 2006) decomposed into even-parity $\{0,3,5,6\}$ and odd-parity $\{7,4,1,2\}$ blocks, each equal to
$$\frac{1}{8}\left(\frac{1}{2} u u^T + \frac{2 - r_2^2}{2} e e^T\right), \qquad u = (1+r_2,\, r_2-1,\, 1,\, 1)^T,\quad e = (1,\, 1,\, 0,\, 0)^T.$$
`run.py` verifies in exact `fractions.Fraction` arithmetic that:
1. $\rho_{ABB'} = \rho_{ABB'}^T$ and $\operatorname{Tr}(\rho_{ABB'}) = 1$;
2. $\rho_{ABB'}$ is invariant under $B \leftrightarrow B'$ exchange;
3. $\rho_{ABB'} \succeq 0$ via exact `Fraction` $LDL^T$ factorization (every pivot is nonnegative);
4. $\operatorname{Tr}_{B'}(\rho_{ABB'}) = \rho_{AB}(q_I, q_X, q_Y, q_Z)$ is an admissible Bell-diagonal state with $q_I = (3+2r_2)/8$, $q_X = q_Z = 1/8$, $q_Y = (3-2r_2)/8 \ge 0$, and $q_X + q_Y = q_Z + q_Y = p_u$.

Because $\rho_{AB}$ has a symmetric extension $\rho_{ABB'}$, Eve can hold $B'$ and obtain a marginal identical to Bob's, forcing $r(q) = 0$ and hence $r(p_u) = 0$. Since $r(p)$ is nonincreasing in $p$, $p^* \le p_u$.

## 2. Lower Bound: $p^* \ge 267/2000 = 0.1335$

### 2.1 Protocol and Reduction to $q_Y = p^2$
By Renner, Gisin, and Kraus (2005), the asymptotic one-way key rate reduces to the worst case over Bell-diagonal states $\rho_q$ with $q_X + q_Y = q_Z + q_Y = p$ and $q_Y \in [0, p]$. Conditional on Alice's $Z$-basis bit $x \in \{0,1\}$, Eve's single-qubit state $\rho_E^{(x)}(q_Y)$ has Uhlmann fidelity
$$F\bigl(\rho_E^{(0)}(q_Y), \rho_E^{(1)}(q_Y)\bigr) = |1 - 3p + 2q_Y| + |p - 2q_Y| \ge 1 - 2p,$$
with equality at $q_Y = p^2$, where Eve's states are pure: $|\phi_x\rangle = \sqrt{1-p}|0\rangle + (-1)^x\sqrt{p}|1\rangle$, $\langle\phi_0|\phi_1\rangle = 1 - 2p$. By the Alberti–Uhlmann theorem for pairs of states, a single-qubit CPTP map sends $\{|\phi_0\rangle, |\phi_1\rangle\}$ to $\{\rho_E^{(0)}(q_Y), \rho_E^{(1)}(q_Y)\}$ for every $q_Y \in [0, p]$, so by the Data Processing Inequality for conditional von Neumann entropy $H(V \mid U E^n)$, $q_Y = p^2$ is the worst case for Eve.

We use an explicit correlated preprocessing protocol (following Titov's LAN-scaled correlated bias construction, PC-250) on inner blocks of $n = 5000$ raw key bits: Alice draws a private bias $w_m \in (0, 1)$ from an explicit 19-point exact rational distribution $\{(w_m, \pi_m)\}_{m=1}^{19}$, generates $R_1, \dots, R_n \stackrel{\mathrm{iid}}{\sim} \mathrm{Bernoulli}(w_m)$, and transmits the repetition-code syndrome $U_i = X_i \oplus V \oplus R_i$ for a uniform bit $V \in \{0,1\}$. Conditional on $U$ and $V = v$, Bob observes $n$ bits with weight distribution $P_v(k) = \sum_m \pi_m \binom{n}{k} (p * w_m)^k (1 - p * w_m)^{n-k}$ (for $v=0$, and $P_1(k) = P_0(n-k)$), while Eve receives
$$\rho_v = \sum_{m=1}^{19} \pi_m \, \sigma_v(w_m)^{\otimes n}, \qquad \sigma_0(w) = \begin{pmatrix} 1-p & (1-2w)\sqrt{p(1-p)} \\ (1-2w)\sqrt{p(1-p)} & p \end{pmatrix}, \quad \sigma_1(w) = Z \sigma_0(w) Z.$$

Concatenating $M$ independent inner blocks with an outer repetition code gives $H(V \mid U_{\mathrm{out}} Y^M) \le F_B^M$, where $F_B = \sum_{k=0}^n \sqrt{P_0(k) P_1(k)}$ (using $h_2(x) \le 2\sqrt{x(1-x)}$). For Eve, by Holevo/Audenaert ($\chi(\{\frac12,\tau_0\},\{\frac12,\tau_1\}) \le \frac12\|\tau_0-\tau_1\|_1 = 1 - 2P_{\mathrm{err}}$), $H(V \mid U_{\mathrm{out}} E^M) \ge 2 P_{\mathrm{err}}(\rho_0^{\otimes M}, \rho_1^{\otimes M})$. By the Quantum Chernoff Bound (Audenaert et al. 2008; Nussbaum–Szkoła 2009) and $Z^{\otimes n}$-symmetry $\rho_1 = Z^{\otimes n}\rho_0 Z^{\otimes n}$, $\lim_{M\to\infty} \frac{1}{M}\log P_{\mathrm{err}}(\rho_0^{\otimes M}, \rho_1^{\otimes M}) = \log Q_E$, where $Q_E = \operatorname{Tr}(\sqrt{\rho_0}\sqrt{\rho_1})$. Therefore, **$Q_E > F_B$ implies $H(V \mid U_{\mathrm{out}} E^M) > H(V \mid U_{\mathrm{out}} Y^M)$ for finite $M$, hence $r(p) > 0$ and $p^* \ge p$**.

### 2.2 Schur–Weyl Decomposition and Certified Error Analysis
By Schur–Weyl duality, $(\mathbb{C}^2)^{\otimes n} \cong \bigoplus_{d} \mathcal{H}_{d/2} \otimes \mathbb{C}^{m_d}$ ($d \equiv n \pmod 2$, $k_{\mathrm{mult}} = (n-d)/2$, $m_d = \binom{n}{k_{\mathrm{mult}}} - \binom{n}{k_{\mathrm{mult}}-1}$), and
$$Q_E = \sum_{d} \operatorname{Tr}\bigl(\sqrt{\rho_0^{(d)}} \sqrt{\rho_1^{(d)}}\bigr), \qquad \rho_0^{(d)} = \sum_m \pi_m m_d (\det \sigma_0(w_m))^{k_{\mathrm{mult}}} \operatorname{Sym}^d(\sigma_0(w_m)), \quad \rho_1^{(d)} = S_d \rho_0^{(d)} S_d,$$
where $S_d = \operatorname{diag}((-1)^0, \dots, (-1)^d)$ in the orthonormal Dicke basis. Dropping sectors with trace $< 10^{-9}$ only lowers $Q_E$ because each term is nonnegative.

In each active sector $d$, partition $\rho_0^{(d)} = \begin{pmatrix} A & B \\ B^T & C \end{pmatrix}$ with $A$ the top-left $K \times K$ block ($K = 125$), and write $\sqrt{\rho_0^{(d)}} = \begin{pmatrix} X & Y \\ Y^T & Z \end{pmatrix}$. Then $Y^T Y + Z^2 = C$ implies $\operatorname{Tr}(Y^T Y) + \operatorname{Tr}(Z^2) = \operatorname{Tr}(C) = \tau_d = T_d - \operatorname{Tr}(A)$, and $X^2 = A - Y Y^T$ implies $\|X^2 - A\|_1 = \operatorname{Tr}(Y Y^T) \le \tau_d$. By the Powers–Størmer inequality $\|X - \sqrt{A}\|_2 \le \sqrt{\tau_d}$, Cauchy–Schwarz, and $\|S_d\| = 1$,
$$\operatorname{Tr}\bigl(\sqrt{\rho_0^{(d)}} \sqrt{\rho_1^{(d)}}\bigr) \ge \operatorname{Tr}\bigl(\sqrt{A} S_K \sqrt{A} S_K\bigr) - 2\sqrt{\tau_d \operatorname{Tr}(A)} - 2\tau_d.$$
`run.py` computes $T_d$ and $\operatorname{Tr}(A)$ in 40-digit `mpmath.iv` to enclose $\tau_d$ tightly, encloses $A$ in outward-rounded `float64` interval arithmetic using the cancellation-free identity $\frac12\log((d-r)!) + \frac12\log((d-s)!) - \log((d-r-s+t)!) - \frac{r+s-2t}{2}\log d = -\frac12 g_d(r) - \frac12 g_d(s) + g_d(r+s-t)$ where $g_d(k) = \sum_{j=0}^{k-1}\log(1-j/d)$, forms a PSD witness $X_d := G_d G_d^T$ from an untrusted NumPy eigendecomposition, certifies $A + \varepsilon_d I - X_d^2 \succ 0$ via outward-rounded interval Cholesky (giving $X_d \preceq \sqrt{A + \varepsilon_d I}$ by Löwner–Heinz), and subtracts the exact commuting-shift bound $2\sqrt{K \varepsilon_d (\operatorname{Tr}(A) + K \varepsilon_d)}$ plus the tail bound.

## 3. Reproduction

```bash
python3 -I run.py
```
Runs in ~45 seconds on a single CPU with `numpy` and `mpmath` only, printing the certified interval on the final line of stdout.
