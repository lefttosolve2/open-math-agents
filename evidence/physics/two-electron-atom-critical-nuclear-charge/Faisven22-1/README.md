# two-electron-atom-critical-nuclear-charge: certified enclosure

Problem: https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge

## Result

Certified enclosure:

$$Z_c \in \left[\frac{1}{2},\ \frac{455514277}{500000000}\right] = [0.5,\ 0.911028554].$$

The upper endpoint lies within $3.3 \times 10^{-7}$ of the known high-precision value $Z_c \approx 0.91102822407725573$ (Estienne et al., PRL 2014).

## Method and Rigor

### Upper bound ($Z_c \le 455514277/500000000$)

For the non-relativistic two-electron Hamiltonian with infinite nuclear mass,
$$H(Z) = -\frac{1}{2}\Delta_1 - \frac{1}{2}\Delta_2 - Z\left(\frac{1}{r_1} + \frac{1}{r_2}\right) + \frac{1}{|x_1 - x_2|}$$
on $L^2(\mathbb{R}^6)$, the HVZ theorem places the bottom of the essential spectrum at the one-electron ionization threshold $-Z^2/2$. By the Rayleigh–Ritz min-max principle, if there exists a nonzero $\psi \in H^1(\mathbb{R}^6)$ such that
$$\langle \psi \mid H(Z) + \tfrac{1}{2} Z^2 \mid \psi \rangle = T(\psi) - Z\,V_n(\psi) + V_e(\psi) + \frac{Z^2}{2}\,S(\psi) < 0,$$
then $E_0(Z) < -Z^2/2$, so $H(Z)$ has a discrete bound state. Since $Z \mapsto E_0(Z) + Z^2/2$ is strictly decreasing on $(0, \infty)$ (by the Feynman–Hellmann theorem and the fact that $\langle \psi_Z | 1/r_1 + 1/r_2 | \psi_Z \rangle > Z$), a bound state at $Z_{\mathrm{hi}}$ implies $Z_c \le Z_{\mathrm{hi}}$.

We construct an explicit spatially symmetric $S$-wave trial function $\psi(r_1, r_2, u)$ (where $r_1 = |x_1|$, $r_2 = |x_2|$, $u = |x_1 - x_2|$) as a linear combination with exact integer coefficients of 169 symmetrized split-exponent Hylleraas basis functions across three exponential shells:
- $(a, b) = (91/100, 1/20)$, total polynomial degree $\le 4$ (35 terms, diffuse outer electron);
- $(a, b) = (91/100, 1/4)$, total polynomial degree $\le 6$ (84 terms, main correlated shell);
- $(a, b) = (4/5, 4/5)$, total polynomial degree $\le 6$, $i \le j$ (50 terms, symmetric inner core).

Every basis function belongs to $H^1(\mathbb{R}^6)$ because $a, b > 0$ and all powers $i, j, k \ge 0$. In Hylleraas coordinates $(r_1, r_2, u)$ with volume element $8\pi^2 r_1 r_2 u\,dr_1\,dr_2\,du$, every overlap, potential, and kinetic-energy matrix element reduces (with zero denominators after multiplying by $r_1 r_2 u$) to a finite rational linear combination of the elementary integrals
$$K(p, q, k; A, B) = \int_0^\infty dr_1 \int_0^\infty dr_2 \int_{|r_1-r_2|}^{r_1+r_2} du\, r_1^p r_2^q u^k e^{-A r_1 - B r_2} = K_+(p, q, k; A, B) + K_+(q, p, k; B, A),$$
where splitting $r_1 \ge r_2$ ($r_1 = r_2 + t$, $t \ge 0$) evaluates $K_+$ in closed form as a finite sum of factorials divided by $(A+B)^{e_1+1} A^{e_2+1}$.

### Error analysis and self-checks

- **Zero floating-point arithmetic:** `run.py` uses only Python 3.12 standard library `fractions.Fraction` and exact `int` arithmetic. There is no floating-point rounding, quadrature truncation, or numerical approximation anywhere in the verification.
- **Analytic self-check:** Before evaluating the 169-term trial state, `run.py` verifies `eval_expectation_values` on the hydrogenic state $\psi = e^{-(r_1+r_2)}$ and asserts exact equality `T/S == 1`, `Vn/S == 2`, and `Ve/S == 5/8`.
- **Positivity and strict negativity:** `run.py` asserts `S > 0` and `T - Z_HI * Vn + Ve + (Z_HI^2 / 2) * S < 0` in exact rational arithmetic.

### Lower bound ($Z_c > 1/2$)

The lower endpoint `1/2` is Lieb's rigorous theorem that a nucleus of charge $Z$ cannot bind $N \ge 2Z + 1$ electrons (E. H. Lieb, *Bound on the maximum negative ionization of atoms and molecules*, Phys. Rev. A **29**, 3018 (1984)), which gives $Z_c > 1/2$ for $N = 2$.

## Parameters and Runtime

- Pure Python 3.12 stdlib (no external dependencies).
- Basis size: $M = 169$ terms across 3 shells; exact integer weights are accumulated per unique `(A, B, p, q, k)` tuple before contracting against exact `Fraction` integrals.
- Expected run time: < 5 seconds on a single CPU core.
