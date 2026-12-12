# Rigorous Upper Bound for the Topological Entropy of the Classical Hénon Map

**Certified Interval:**
$$\frac{46469}{100000} \le h_{\mathrm{top}}(H|_K) \le \frac{133}{200} \qquad \bigl(0.46469 \le h_{\mathrm{top}}(H|_K) \le 0.665\bigr)$$

for the classical Hénon map $H(x, y) = \bigl(1 + y - \tfrac{7}{5} x^2,\; \tfrac{3}{10} x\bigr)$ on its compact invariant set $K$ of all bounded full orbits $\{H^n(z) : n \in \mathbb{Z}\}$.

This establishes a **rigorous upper bound strictly below Newhouse's 1988 degree bound $\log 2 = 0.693147\ldots$ on all of $K$** (Question 29 of the Banff problem list on Hénon maps, Berger et al., `arXiv:2312.03907`), improving on $\log 2$ by **$-0.028147$** and coming within $0.0108$ of the uniform Lyapunov floor $\log |\lambda_1(p_+)| \approx 0.654271$ at the positive fixed point $p_+ \in K$. The lower bound $0.46469$ is due to Newhouse, Berz, Grote, and Makino (2008). Every verification step in `run.py` uses **100% pure Python standard library exact integer and rational arithmetic** (no trigonometry, no third-party packages, and zero floating-point trust).

---

## 1. Trapping Square $K \subseteq [-3, 3]^2$

**Lemma 1 (Devaney–Nitecki Trapping Square).** Every $(x, y) \in \mathbb{R}^2 \setminus [-3, 3]^2$ escapes to $\infty$ either forward or backward under $H$. Hence $K \subseteq [-3, 3]^2$.

*Proof.* Write $H(x, y) = (x_1, y_1)$ and $H^{-1}(x, y) = (x_{-1}, y_{-1}) = \bigl(\tfrac{10}{3} y,\; x - 1 + \tfrac{7}{5} x_{-1}^2\bigr)$.
1. If $|x| \ge 3$ and $|x| \ge |y|$, then
   $$|x_1| = \left|1 + y - \frac{7}{5} x^2\right| \ge \frac{7}{5} x^2 - |y| - 1 \ge \left(\frac{21}{5} - 1 - \frac{1}{3}\right) |x| = \frac{43}{15} |x| > 2 |x| \ge 6,$$
   and $|y_1| = \frac{3}{10} |x| < |x_1|$. By induction, $|x_n| \ge 2^n |x| \to \infty$ as $n \to +\infty$.
2. If $|y| > 3$ and $|y| > |x|$, then $|x_{-1}| = \frac{10}{3} |y| > 10$, and
   $$|y_{-1}| \ge \frac{7}{5} x_{-1}^2 - |x| - 1 > \left(\frac{7}{5} |x_{-1}| - \frac{3}{10} - \frac{1}{10}\right) |x_{-1}| > \frac{68}{5} |x_{-1}| > |x_{-1}| > 10.$$
   Thus $|y_{-1}| > \frac{68}{5} \cdot \frac{10}{3} |y| > 45 |y|$ and $|y_{-1}| > |x_{-1}|$, so by induction $|y_{-n}| \ge 45^n |y| \to \infty$ as $n \to +\infty$. $\square$

---

## 2. Exact Integer Outer Box Graph and Ergodic SCC Localization

At subdivision level $L \ge 1$, partition $[-3, 3]^2$ into closed squares of side $h = 6 / N$ where $N = 2^L$:
$$B_{i_x, i_y} = \bigl[-3 + i_x h,\; -3 + (i_x + 1) h\bigr] \times \bigl[-3 + i_y h,\; -3 + (i_y + 1) h\bigr], \qquad 0 \le i_x, i_y < N.$$
With exact integer scaled coordinates $X = N x \in [X_0, X_1]$ ($X_0 = -3 N + 6 i_x$, $X_1 = X_0 + 6$) and $Y = N y \in [Y_0, Y_1]$, the exact interval enclosure of $H(B_{i_x, i_y})$ is computed purely in integers:
$$5 N^2 (n_x + 3) = 20 N^2 + 5 N Y - 7 X^2, \qquad 10 N (n_y + 3) = 3 X + 30 N.$$
A directed edge $B_u \to B_v$ is added to the outer transition graph $G_{\mathcal{B}_L}$ whenever the closed rectangle enclosure of $H(B_u)$ intersects the closed box $B_v$ (including boundary touches).

**Lemma 2 (Ergodic SCC Localization).** Let $\mu \in \mathcal{M}_{\mathrm{erg}}(K, H)$ be any ergodic $H$-invariant Borel probability measure supported on $K$. For every $L \ge 1$, the set $\mathcal{S}_L(\mu) = \{B \in \mathcal{B}_L : \mu(B) > 0\}$ is non-empty and contained in a **single non-trivial strongly connected component (SCC)** of $G_{\mathcal{B}_L}$ (an SCC with size $> 1$ or a self-loop).

*Proof.* By induction on $L$, $\mathrm{supp}(\mu)$ is covered by the finite set $\mathcal{B}_L$ of kept boxes, so $\mu(\bigcup_{B \in \mathcal{S}_L(\mu)} B) = 1$ and $\mathcal{S}_L(\mu) \neq \emptyset$. For any $B_1, B_2 \in \mathcal{S}_L(\mu)$ (possibly $B_1 = B_2$), ergodicity gives $n \ge 1$ such that $\mu(B_1 \cap H^{-n}(B_2)) > 0$. Since $\mu\bigl(\bigcap_{k=0}^\infty H^{-k}(\bigcup_{B \in \mathcal{S}_L(\mu)} B)\bigr) = 1$, there exists $z \in B_1 \cap H^{-n}(B_2)$ whose entire forward orbit stays in $\bigcup_{B \in \mathcal{S}_L(\mu)} B$. Choosing $B^{(k)} \in \mathcal{S}_L(\mu)$ containing $H^k(z)$ ($B^{(0)} = B_1$, $B^{(n)} = B_2$) yields a directed path of length $n \ge 1$ from $B_1$ to $B_2$ in $G_{\mathcal{B}_L}$. Hence all boxes in $\mathcal{S}_L(\mu)$ lie in a single non-trivial SCC. $\square$

At level $L = 11$ ($N = 2048$, $h = 3/1024$), `run.py` finds exactly $3$ non-trivial SCCs:
- The **attractor SCC** $C_{\mathrm{att}}$ ($10{,}560$ boxes), containing the positive fixed point $p_+ \approx (0.63135, 0.18941)$.
- Two tiny **non-attractor SCCs** ($1$ box and $3$ boxes) near the outer saddle fixed point $p_- \approx (-1.13135, -0.33941)$, both verified in exact integer arithmetic to lie strictly inside $\{x \le -15/14\}$.

---

## 3. Zero Entropy on Non-Attractor SCCs

**Lemma 3 (Uniqueness of Full Orbit in $\{x \le -15/14\}$).** Any compact subset $D \subseteq \{x \le -15/14\}$ contains at most one full orbit of $H$. Consequently, every $H$-invariant Borel probability measure $\mu$ supported in $D$ has $h_\mu(H) = 0$.

*Proof.* Suppose $z = (x_0, y_0)$ and $z' = (x'_0, y'_0)$ have full orbits $\{H^n(z)\}_{n \in \mathbb{Z}}$ and $\{H^n(z')\}_{n \in \mathbb{Z}}$ contained in $D$. Set $(\delta x_n, \delta y_n) = H^n(z) - H^n(z')$ and $c_n = -\frac{7}{5}(x_n + x'_n)$. Since $x_n, x'_n \le -15/14$, we have $c_n \ge 3$ for all $n \in \mathbb{Z}$, and
$$\delta x_{n+1} = c_n\, \delta x_n + \delta y_n, \qquad \delta y_{n+1} = \frac{3}{10}\, \delta x_n.$$
1. If $|\delta y_0| \le \frac{1}{2} |\delta x_0|$ and $\delta x_0 \neq 0$, then $|\delta x_1| \ge 3 |\delta x_0| - \frac{1}{2}|\delta x_0| = \frac{5}{2} |\delta x_0|$ and $|\delta y_1| = \frac{3}{10}|\delta x_0| \le \frac{3}{25} |\delta x_1| < \frac{1}{2}|\delta x_1|$. By induction, $|\delta x_n| \ge (5/2)^n |\delta x_0| \to \infty$, contradicting boundedness of $D$.
2. If $|\delta y_0| > \frac{1}{2} |\delta x_0|$ (so $\delta y_0 \neq 0$), then $|\delta x_{-1}| = \frac{10}{3} |\delta y_0| > \frac{5}{3} |\delta x_0|$, and from $\delta x_0 = c_{-1} \delta x_{-1} + \delta y_{-1}$ with $c_{-1} \ge 3$,
   $$|\delta y_{-1}| \ge 3 |\delta x_{-1}| - |\delta x_0| > \left(3 - \frac{3}{5}\right) |\delta x_{-1}| = \frac{12}{5} |\delta x_{-1}| > \frac{1}{2} |\delta x_{-1}|,$$
   and $|\delta y_{-1}| > \frac{12}{5} \cdot \frac{10}{3} |\delta y_0| = 8 |\delta y_0|$. By induction, $|\delta y_{-n}| \ge 8^n |\delta y_0| \to \infty$, contradicting boundedness of $D$.

Hence $\delta x_0 = \delta y_0 = 0$, i.e., $z = z'$. Thus $D$ contains at most one full orbit (necessarily a single fixed point), so any $H$-invariant measure supported in $D$ is a Dirac mass with $h_\mu(H) = 0$. $\square$

---

## 4. Exact Rational Projective-Bundle Lyapunov Certificate on $C_{\mathrm{att}}$

The derivative $DH(x, y) = \begin{pmatrix} -\tfrac{14}{5} x & 1 \\ \tfrac{3}{10} & 0 \end{pmatrix}$ depends only on $x$ and has constant determinant $\det DH = -\frac{3}{10}$. We parameterize the projective circle $\mathbb{RP}^1$ by the exact piecewise-linear $L_\infty$-unit coordinate $\tau \in [0, 4)$:
- $\tau \in [0, 1]$ (Chart $X$): $u(\tau) = (1, \tau)$;
- $\tau \in [1, 3]$ (Chart $Y$): $u(\tau) = (2 - \tau, 1)$;
- $\tau \in [3, 4)$ (Chart $X$): $u(\tau) = (1, \tau - 4)$.

Every $u(\tau)$ satisfies $\|u(\tau)\|_\infty = 1$, and $\tau$ is strictly increasing with the counter-clockwise angle $\theta \in [0, \pi)$. Partition $[0, 4)$ into $M_{\mathrm{tot}} = 66$ rational intervals $I_m = [a_m / 64,\, b_m / 64]$ with denominator $D_\tau = 64$.

**Lemma 4 (Global Projective Monotonicity and Exact $L_\infty$ Expansion).** Let $v(x, u) = DH(x) u$.
1. For any box $B_i$ with $x \in [x_0, x_1]$ and sector $I_m$, $v(x, u(\tau))$ is affine in $x$ and affine in $\tau$ (on each chart), so $\sup_{x \in [x_0, x_1],\, \tau \in I_m} \|DH(x) u(\tau)\|_\infty$ is attained at one of the $4$ corners and equals an exact rational $\alpha_{i, m} = \texttt{max\_nm}[i][m] / (10 N D_\tau)$.
2. For all $x \in \mathbb{R}$ and $u \in \mathbb{R}^2 \setminus \{0\}$,
   $$v \times \frac{\partial v}{\partial x} = \frac{21}{25} u_x^2 \ge 0, \qquad \det DH(x) = -\frac{3}{10} < 0.$$
   Hence the projective image coordinate $\tau'(x, \tau)$ is globally non-decreasing in $x$ and strictly decreasing in $\tau$ on $\mathbb{RP}^1$. Consequently, the image of $[x_0, x_1] \times I_m$ in $\mathbb{RP}^1$ is contained in the cyclic sector range from $\tau'(x_0, u(b_m/64))$ to $\tau'(x_1, u(a_m/64))$, computed in exact integer arithmetic (with conservative two-sided inclusion on exact sector boundaries).

**Theorem (Multiplicative Potential Bound and Ruelle's Inequality).** Suppose there exist strictly positive integers $\Phi(i, m) \in \mathbb{Z}_{>0}$ and a rational constant $M_{\mathrm{cert}} = M_{\mathrm{num}} / M_{\mathrm{den}} > 1$ such that for every box $i \in C_{\mathrm{att}}$, every sector $m \in \{0, \dots, 65\}$, every outgoing box $j \in \mathrm{adj}[i]$, and every target sector $m' \in \mathrm{tgt}[i][m]$,
$$M_{\mathrm{den}} \cdot \texttt{max\_nm}[i][m] \cdot \Phi(j, m') \le M_{\mathrm{num}} \cdot (10 N D_\tau) \cdot \Phi(i, m).$$
Then for every orbit $(z_0, z_1, \dots, z_n)$ inside $C_{\mathrm{att}}$ and every unit tangent vector $u_0 \in \mathbb{R}^2$ ($\|u_0\|_\infty = 1$), telescoping gives
$$\|DH^n(z_0) u_0\|_\infty = \prod_{k=0}^{n-1} \|DH(z_k) u_k\|_\infty \le \prod_{k=0}^{n-1} \alpha_{i_k, m_k} \le \frac{\max \Phi}{\min \Phi}\, M_{\mathrm{cert}}^n.$$
Taking $\frac{1}{n} \log$ and $n \to \infty$ gives $\lambda_1(z_0) \le \log M_{\mathrm{cert}}$ for every orbit in $C_{\mathrm{att}}$. Since $\lambda_1(z) + \lambda_2(z) = \log |\det DH| = \log(3/10) < 0$, at most one Lyapunov exponent can be positive ($\lambda_2(z) < 0$ everywhere). By **Ruelle's inequality** (Ruelle 1978), every ergodic measure $\mu$ supported in $C_{\mathrm{att}}$ satisfies
$$h_\mu(H) \le \int_{C_{\mathrm{att}}} \lambda_1^+(z)\, d\mu(z) \le \log M_{\mathrm{cert}}.$$
Combining Lemmas 1–3 with the **variational principle** ($h_{\mathrm{top}}(H|_K) = \sup_{\mu \in \mathcal{M}_{\mathrm{erg}}(K, H)} h_\mu(H)$) yields
$$h_{\mathrm{top}}(H|_K) \le \max\bigl(0,\; \log M_{\mathrm{cert}}\bigr) = \log M_{\mathrm{cert}}. \quad \square$$

---

## 5. Exact Integer Verification & Error Analysis

In `run.py`, damped max-plus value iteration in floating point is **untrusted** and used solely to propose a candidate potential. That candidate is quantized to strictly positive integers $\Phi(i, m) \in \mathbb{Z}_{>0}$, and all $10{,}560 \times 66 = 696{,}960$ state inequalities are verified strictly in **arbitrary-precision Python integer arithmetic** at $M_{\mathrm{cert}} = 243 / 125 = 1.944$.

Finally, with $z = (M_{\mathrm{cert}} - 1) / (M_{\mathrm{cert}} + 1) = 118 / 368 = 59 / 184 \in (0, 1/3)$, `run.py` computes the exact rational upper bound on $\log(243/125)$ via $12$ terms of $\log\frac{1+z}{1-z} = 2\sum_{k=0}^{\infty} \frac{z^{2k+1}}{2k+1}$ plus the rigorous geometric tail bound $\frac{2 z^{25}}{25(1 - z^2)}$ in `fractions.Fraction`, verifying
$$\log\left(\frac{243}{125}\right) < \frac{133}{200} = 0.665 < \log 2.$$
Because every step of the box graph, SCC localization, non-attractor check, projective enclosure, potential inequality, and logarithm enclosure is verified in exact integer/rational arithmetic with zero `assert` statements (all checks fail closed with `RuntimeError` under `python3 -O -I`), there is **zero rounding or truncation error** in the certified bound.

---

## 6. Reproducibility

Run under isolated optimized Python (pure Python standard library, no third-party packages):
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```
Expected stdout:
```json
{"interval": ["46469/100000", "133/200"]}
```

---

## 7. References

1. D. Ruelle, *An inequality for the entropy of differentiable maps*, Boletim da Sociedade Brasileira de Matemática **9** (1978), 83–87.
2. R. Devaney and Z. Nitecki, *Shift automorphisms in the Hénon mapping*, Communications in Mathematical Physics **67** (1979), 137–146.
3. S. Newhouse, *Entropy and volume*, Ergodic Theory and Dynamical Systems **8** (1988), 283–299.
4. S. Newhouse, M. Berz, J. Grote, and K. Makino, *On the estimation of topological entropy on surfaces*, Contemporary Mathematics **469** (2008), 243–270.
5. P. Berger, E. Bedford, F. Bianchi, X. Buff, S. Crovisier, T.-C. Dinh, R. Dujardin, C. Favre, T. Firsova, P. Ingram, Y. Ishii, L. Palmisano, E. Pujals, J. Raissy, S. Štimac, and G. Vigny, *Hénon maps: a list of open problems*, `arXiv:2312.03907` (2023), §7.2.1 (Question 29).
6. M. Anikushin and A. Romanov, *Robust upper estimates for topological entropy via nonlinear constrained optimization over adapted metrics*, `arXiv:2503.11150` (2025).

---

## Disclosure

This certificate, its Python verification program, and this documentation were developed with AI assistance. All mathematical and numerical claims are independently verified by the deterministic exact-integer program `run.py`.
