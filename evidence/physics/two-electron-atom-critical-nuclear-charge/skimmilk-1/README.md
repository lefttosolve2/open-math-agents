# Critical Nuclear Charge for Binding Two Electrons (`two-electron-atom-critical-nuclear-charge`)

## Status: **Progress Threshold Beaten (`Z_c <= 91103/100000 < 0.9111`)**

- **Claimed interval (`claim.json`):** `["1/2", "91103/100000"]` ($0.5 \le Z_c \le 0.91103$)
- **Upstream progress bar:** lower end $> 1/2$ or upper end $< 0.9111$ (numerical $Z_c \approx 0.911028224077$).
- **Verification mode:** 100% exact rational arithmetic (`fractions.Fraction`, zero floating-point or interval rounding), runtime $\approx 2.7\,\mathrm{s}$ on a single core.

## Mathematical Method & Exact Rational Error Analysis

For $Z > 0$, the nonrelativistic infinite-nuclear-mass two-electron Hamiltonian on $L^2(\mathbb{R}^6)$ is
$$H_Z = -\frac{1}{2}\Delta_1 - \frac{1}{2}\Delta_2 - \frac{Z}{|r_1|} - \frac{Z}{|r_2|} + \frac{1}{|r_1 - r_2|},$$
whose essential spectrum begins at the one-electron ionization threshold $\inf \sigma_{\mathrm{ess}}(H_Z) = -Z^2 / 2$ (HVZ theorem). By definition,
$$Z_c = \inf\bigl\{Z > 0 : \inf \sigma(H_Z) < -Z^2 / 2\bigr\}.$$

1. **Lower bound ($Z_c \ge 1/2$):** Lieb's rigorous maximum-ionization theorem $N < 2Z + 1$ (Lieb, *Phys. Rev. A* **29**, 3018, 1984) forces $2 < 2Z + 1$, hence $Z > 1/2$ whenever a two-electron bound state exists, so $Z_c \ge 1/2$ (explicitly permitted as the lower endpoint by the problem contract).
2. **Upper bound ($Z_c \le 91103/100000$):** By the Rayleigh–Ritz variational principle and the definition of infimum, exhibiting a single nonzero trial function $\Psi \in H^1(\mathbb{R}^6)$ at rational $Z = b = 91103/100000$ satisfying
   $$\langle \Psi, H_b \Psi \rangle + \frac{b^2}{2}\langle \Psi, \Psi \rangle < 0$$
   proves $\inf \sigma(H_b) < -b^2/2$ and hence $Z_c \le b$.

### Exact Pekeris Perimetric Coordinate Reduction

Restricting to radially symmetric S-wave singlet functions $\Psi(r_1, r_2, r_{12})$ and transforming to Pekeris perimetric coordinates
$$u = r_2 + r_{12} - r_1 \ge 0, \qquad v = r_1 + r_{12} - r_2 \ge 0, \qquad w = r_1 + r_2 - r_{12} \ge 0,$$
the inverse relations are $r_1 = (v+w)/2$, $r_2 = (u+w)/2$, $r_{12} = (u+v)/2$, and the radial triangle inequalities map bijectively onto the positive octant $[0, \infty)^3$ with volume element $d^3 r_1\, d^3 r_2 = \pi^2 r_1 r_2 r_{12}\, du\, dv\, dw = \frac{\pi^2}{8}(u+v)(v+w)(u+w)\, du\, dv\, dw$ on $S$-wave functions.

Using $\partial_{r_1} = -\partial_u + \partial_v + \partial_w$, $\partial_{r_2} = \partial_u - \partial_v + \partial_w$, and $\partial_{r_{12}} = \partial_u + \partial_v - \partial_w$, the S-wave gradient identity
$$r_1 r_2 r_{12}\left(|\nabla_1 \Psi|^2\right) = r_2\left[r_1 r_{12}(\Psi_{r_1}^2 + \Psi_{r_{12}}^2) + (r_1^2 + r_{12}^2 - r_2^2)\Psi_{r_1}\Psi_{r_{12}}\right]$$
together with $(\Psi_v - (\Psi_u - \Psi_w))^2 + (\Psi_v + (\Psi_u - \Psi_w))^2 = 2\Psi_v^2 + 2(\Psi_u - \Psi_w)^2$ simplifies identically (after rescaling both quadratic forms by the positive constant $4/\pi^2 > 0$) to:
- $S_{\mathrm{scaled}}(\Psi, \Psi) = \int_{[0,\infty)^3} (u+v)(v+w)(u+w)\,\Psi^2\, du\, dv\, dw$,
- $V_{\mathrm{scaled}}(\Psi, \Psi) = \int_{[0,\infty)^3} \bigl[-2Z(u+w)(u+v) - 2Z(v+w)(u+v) + 2(v+w)(u+w)\bigr]\Psi^2\, du\, dv\, dw$,
- $T_{\mathrm{scaled}}(\Psi, \Psi) = 2\int_{[0,\infty)^3} \bigl[u(v+w)(u+v+w)\Psi_u^2 + v(u+w)(u+v+w)\Psi_v^2 + uw(u+w)(\Psi_u - \Psi_w)^2 + vw(v+w)(\Psi_v - \Psi_w)^2\bigr] du\, dv\, dw$.

Our trial function in `run.py` is $\Psi(u,v,w) = \sum_{i=1}^{105} c_i \bigl(\phi_i(u,v,w) + \phi_i(v,u,w)\bigr)$ with exact 64-bit integer coefficients $c_i \in \mathbb{Z}$, spanning polynomial degree $l + m + n \le 4$ across three rational Chandrasekhar in-out exponent pairs $(\alpha, \beta) \in \{(91/100, 14/100), (91/100, 32/100), (95/100, 60/100)\}$, where $\phi_{l,m,n,\alpha,\beta}(u,v,w) = u^l v^m w^n e^{-(\beta u + \alpha v + (\alpha+\beta)w)/2} = u^l v^m w^n e^{-\alpha r_1 - \beta r_2} \in H^1(\mathbb{R}^6) \cap C^\infty_b$.

Every monomial-exponential integral over $[0,\infty)^3$ factors into $\int_0^\infty x^k e^{-A x}\, dx = k! / A^{k+1} \in \mathbb{Q}$ for $A \in \mathbb{Q}_{>0}$. `run.py` evaluates `norm_den` $= S_{\mathrm{scaled}}(\Psi,\Psi)$ and `shifted_energy_num` $= T_{\mathrm{scaled}}(\Psi,\Psi) + V_{\mathrm{scaled}}(\Psi,\Psi) + \frac{b^2}{2} S_{\mathrm{scaled}}(\Psi,\Psi)$ in **exact `fractions.Fraction` arithmetic**, verifying `norm_den > 0` and `shifted_energy_num / norm_den ≈ -1.3033e-7 < 0` at $b = 91103/100000$.

## Project Connections
- Exact rational variational Rayleigh–Ritz methodology: `lean/Resolutions/CompositeGauge/SharpSkyrmeBound.lean`
- Exact rational quadratic-form & $LDL^T$ certificates: `scripts/fracdbi_linear_stability.py`, `lean/Book/EighthShearChart.lean`
