# Certified Bounds on the One-Way BB84 Error Threshold

We certify the exact rational interval
$$p^* \in \left[\frac{1327}{10000},\; \frac{146447}{1000000}\right] = [0.1327,\; 0.146447]$$
for the asymptotic one-way (Alice-to-Bob) secret-key error threshold $p^*$ of symmetric BB84 against general attacks. This improves the lower bound well beyond the refereed record $0.129379$ (Kern and Renes, 2008), the checker-certified noisy-repetition bound $0.13011$, and the i.i.d. noisy-repetition asymptotic limit $0.13115101\ldots$, while matching the Moroder–Curty–Lütkenhaus symmetric-extension upper bound $(2-\sqrt{2})/4 \approx 0.1464466$ to six decimal places.

## 1. Lower Bound ($p^* \ge 1327/10000$)

### Protocol (Correlated Preprocessing + Outer Repetition)
Fix an inner block length $n = 250$ and an explicit 15-point rational mixture $\{(w_\ell, \eta_\ell)\}_{\ell=1}^{15}$ with $w_\ell > 0$, $\sum_\ell w_\ell = 1$, and $\eta_\ell \in (0, 1)$. For an outer repetition length $M \ge 1$ (total block length $nM$), Alice draws a uniform bit $V \in \{0, 1\}$. Independently for each outer block $m \in \{1, \dots, M\}$, she draws a private random bias $\eta_m$ from $\{(w_\ell, \eta_\ell)\}$ if $V = 0$ or $\{(w_\ell, 1 - \eta_\ell)\}$ if $V = 1$, samples $N^{(m)} \sim \mathrm{Bernoulli}(\eta_m)^{\otimes n}$, and sends $U^{(m)} = X^{(m)} \oplus N^{(m)}$ over the authenticated public channel. This is a valid classical one-way channel $X^{nM} \mapsto (V, U)$.

### Exact Reduction over All Admissible Bell-Diagonal States
For any Bell-diagonal state $\rho_q$ with $q_X + q_Y = q_Z + q_Y = p$, Bob's channel $X \to Y$ is $\mathrm{BSC}(p)$ independent of $q_Y$, while Eve's single-qubit state given $X = x$ is $\rho_x(q_Y) = (1-p)|\phi_{x,0}\rangle\langle\phi_{x,0}| \oplus p|\phi_{x,1}\rangle\langle\phi_{x,1}|$ with overlaps $\lambda_0 = (1 - 3p + 2q_Y)/(1 - p)$ and $\lambda_1 = (p - 2q_Y)/p$. At $q_Y = p^2$, $\lambda_0 = \lambda_1 = 1 - 2p$, so Eve's state is unitarily equivalent to a pure-state pair $\{|\psi_0\rangle, |\psi_1\rangle\}$ with $|\langle\psi_0|\psi_1\rangle| = 1 - 2p$ tensored with an independent classical register. For every $q_Y \in [0, p]$, the Uhlmann fidelity satisfies
$$F(\rho_0(q_Y), \rho_1(q_Y)) = (1 - p)|\lambda_0| + p|\lambda_1| \ge |(1 - p)\lambda_0 + p\lambda_1| = 1 - 2p = |\langle\psi_0|\psi_1\rangle|.$$
By the existence of a qubit CPTP map taking pure pairs to mixed pairs of equal or larger fidelity (Jozsa–Schlienz / Chefles–Jozsa–Winter 2004) and the Data Processing Inequality for Holevo information, $H(V \mid U E^{nM})_{q_Y} \ge H(V \mid U E^{nM})_{q_Y = p^2}$ for all $q_Y \in [0, p]$.

### Positive Rate from $Q_E > F_B$
For Bob, $h_2(t) \le 2\sqrt{t(1-t)}$ gives $H(V \mid U Y^{nM}) \le F_B^M$, where $F_B = \sum_{k=0}^n \binom{n}{k}\sqrt{p_0(k) p_0(n-k)}$ is the inner-block Bhattacharyya affinity. For Eve at $q_Y = p^2$, $\rho_1 = Z^{\otimes n} \rho_0 Z^{\otimes n}$. By $1 - \chi(\{\tfrac{1}{2}, \sigma_0\}, \{\tfrac{1}{2}, \sigma_1\}) \ge 1 - \tfrac{1}{2}\|\sigma_0 - \sigma_1\|_1 = 2 P_{\mathrm{err}}(\sigma_0, \sigma_1)$ (Ruskai–Stillinger 1990; Audenaert 2014) and the Quantum Chernoff Bound (Audenaert et al. 2007; Nussbaum–Szkoła 2009),
$$\lim_{M \to \infty} \frac{1}{M} \ln H(V \mid U E^{nM}) \ge \ln \inf_{s \in [0,1]} \mathrm{Tr}(\rho_0^s \rho_1^{1-s}) = \ln Q_E,$$
where $Q_E = \mathrm{Tr}(\sqrt{\rho_0}\sqrt{\rho_1})$ (the symmetry $\rho_1 = Z^{\otimes n}\rho_0 Z^{\otimes n}$ fixes $s = 1/2$). Hence $Q_E > F_B$ implies $H(V \mid U E^{nM}) > H(V \mid U Y^{nM})$ and $r(p) > 0$ for sufficiently large $M$.

### Rigorous Verification in `run.py`
- $F_B$ is upper-bounded in exact `Fraction` and integer `isqrt` arithmetic.
- By Schur–Weyl duality, $\rho_0$ decomposes into $(2j+1)\times(2j+1)$ spin-$j$ blocks $A^{(j)} = \mathrm{mult}(n, 2j)\,\rho_0^{(j)}$. Each mixture term $M_\ell^{\otimes 2j}|_{\mathrm{Sym}^{2j}}$ is computed via its exact closed-form Dicke-basis Cholesky factorization $L_\ell L_\ell^T$ in outward-rounded IEEE-754 interval arithmetic.
- For each active block, we define an exact PSD witness $S := G G^T \succeq 0$, enclose $S$ and $S^2$ rigorously, and bound $\|\sqrt{A^{(j)}} - S\|_F^2 \le \|A^{(j)} - S^2\|_1 \le \sqrt{d}\|A^{(j)} - S^2\|_F$ via the Powers–Størmer inequality. Dropping tail spin sectors only lowers $Q_E$ since $\mathrm{Tr}(\sqrt{A} Z \sqrt{A} Z) \ge 0$.
- The script verifies $Q_E^{\mathrm{lo}} > F_B^{\mathrm{up}}$ strictly in ~12 seconds.

## 2. Upper Bound ($p^* \le 146447/1000000$)

`run.py` constructs an explicit $8 \times 8$ rational density matrix $\rho_{ABB'}$ (the $X$–$Z$ symmetric 1-to-2 phase-covariant cloner in the $Y$-eigenbasis with rational off-diagonal parameter $r_2 = 1414212/1000000 < \sqrt{2}$) and verifies in exact `Fraction` arithmetic that $\rho_{ABB'} \succeq 0$ (via exact $LDL^T$), $S_{BB'}\rho_{ABB'}S_{BB'} = \rho_{ABB'}$, and $\mathrm{Tr}_{B'}(\rho_{ABB'})$ is the admissible Bell-diagonal state at $p_u = (2 - r_2)/4 = 146447/1000000$. Mixing with $I_8/8$ yields a symmetric extension for every $p \in [p_u, 1/2]$, proving $r(p) = 0$ for all $p \ge p_u$.
