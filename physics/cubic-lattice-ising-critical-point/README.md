# Certified Enclosure for the 3D Simple Cubic Ising Critical Coupling $K_c$

## Claimed Certified Interval

$$K_c \in [0.21383675,\; 0.22926] \qquad (\text{width } 0.01542325)$$

Here $K_c = J / (k_B T_c)$ is the critical inverse temperature (nearest-neighbor ferromagnetic coupling) of the zero-field spin-$1/2$ Ising model on the simple cubic lattice $\mathbb{Z}^3$ with Hamiltonian $H = -\sum_{\langle x,y\rangle} \sigma_x \sigma_y$, $\sigma_x \in \{\pm 1\}$.

### Comparison with Prior Certified Bounds

| Source | Certified Lower Bound | Certified Upper Bound | Interval Width |
| :--- | :---: | :---: | :---: |
| Fröhlich, Simon & Spencer (1976) | — | `0.252731` | — |
| Qiu (Nov 2026, `arXiv:2611.31872v1`) | `0.2164203058` | `0.2293910295` | `0.0129707237` |
| Left to Solve `PR #222643` | `0.2166910470` | `0.2528` | `0.0361089530` |
| Left to Solve `PR #218049` | `0.21326` | `0.23071` | `0.01745` |
| **This Certificate** | **`0.21383675`** | **`0.22926`** | **`0.01542325`** |

The upper bound $K_c \le 0.22926$ improves upon all previously published certified upper bounds, including Qiu (Nov 2026, `0.2293910295`), while the combined interval `[0.21383675, 0.22926]` achieves the narrowest certified enclosure submitted to Left to Solve (`0.01542325`).

---

## Proof Overview

### 1. Certified Lower Bound ($K_c \ge 0.21383675$)

By Fisher's (1967) high-temperature expansion inequality, $\tanh(K_c) \ge 1/\mu_3$, where $\mu_3 = \lim_{n\to\infty} c_n^{1/n}$ is the connective constant of self-avoiding walks (SAWs) on $\mathbb{Z}^3$.

- `run.py` constructs the exact $O_h$-symmetry-reduced Pönitz–Tittmann (2000) finite-memory ($M = 12$) SAW transfer automaton (`46,561` canonical states), pruning any prefix vertex $q_0$ whose $\ell_1$ distance to the walk tip $q_m$ satisfies $\|q_m - q_0\|_1 > M - m$ (and therefore cannot close a cycle of length $\le M$).
- Every SAW on $\mathbb{Z}^3$ is accepted by this automaton, so $c_{n+1} \le 6 \cdot (\mathbf{1}^T A_{12}^n e_0)$ and $\mu_3 \le \rho(A_{12})$.
- After floating-point power iteration to propose a strictly positive integer vector $V \in \mathbb{Z}_{>0}^{46561}$, `run.py` verifies in **exact Python integer arithmetic** that
  $$Q \sum_{j \in \text{out}(i)} V_j \le P \cdot V_i \qquad \forall\, i \in \{0, \dots, 46560\},$$
  yielding $\mu_3 \le P/Q \le 4.7475250924$ by the Collatz–Wielandt inequality.
- Evaluating $\frac{1}{2}\log\frac{P+Q}{P-Q}$ in 40-digit `mpmath.iv` interval arithmetic certifies $K_c \ge 0.2138368484 \ge 0.21383675$.

### 2. Certified Upper Bound ($K_c \le 0.22926$)

To prove $K_c \le K = 0.22926$, it suffices to show that no translation-invariant, $O_h$-symmetric infinite-volume ferromagnetic Ising Gibbs state $\mu$ at coupling $K$ can have zero long-range order $q = \inf_x \langle \sigma_0 \sigma_x \rangle = 0$ (since by GKS monotonicity $m^+(K) \ge \sqrt{q(K)} > 0$, hence $K \ge K_c$).

1. **Exact $O_h \times \mathbb{Z}_2$ Shell Reduction:** Partition $\mathbb{Z}^3$ into the 7-spin interior $I = \{\|x\|_1 \le 1\}$, the 18-spin boundary shell $\partial I = \{\|x\|_1 = 2\}$, and the exterior $D = \mathbb{Z}^3 \setminus (I \cup \partial I)$. Conditioned on the shell configuration $b \in \{\pm 1\}^{18}$ and center spin $\sigma_0$, the 6 neighbors $\sigma_{\pm e_i}$ are conditionally independent, so every $O_h$-averaged 2-spin and 4-spin observable inside $R = I \cup \partial I$ is an exact closed-form function on the `3,236` $O_h \times \mathbb{Z}_2$ orbits of $\partial I$.
2. **Rigorous Lattice Green's Function Enclosures:** For all 11 displacement shells $d_s$ with $\|d_s\|_1 \le 4$:
   - $\Gamma(0,0,0) = W/6$ is enclosed to 35+ digits in `mpmath.iv` via Joyce's (1972) exact AGM formula for Watson's triple integral $W$, and $\Gamma(0,0,1) = \Gamma(0,0,0) - 1/6$ is exact.
   - The remaining 9 shells $\Gamma(0,0,0) - \Gamma(l,m,n) = \frac{1}{2}\int_0^\infty [g_0(t)^3 - g_l(t)g_m(t)g_n(t)]\,dt$ (with $g_k(t) = e^{-t}I_k(t) = \frac{1}{\pi}\int_0^\pi e^{-t(1-\cos\theta)}\cos(k\theta)\,d\theta$) are rigorously enclosed via midpoint quadrature with explicit 2nd-derivative bounds in both $\theta$ and $t$ plus an elementary tail bound on $[T,\infty)$ ($T = 40000$, max enclosure width $< 1.9 \times 10^{-5}$), and cross-checked against 5 discrete Laplacian identities $6\Gamma(x) - \sum_{y\sim x}\Gamma(y) = \delta_{x,0}$.
3. **233-Spin Hollow-Core Exterior-Tube GKS Deletion Bounds:** Inside $D = \mathbb{Z}^3 \setminus I$, `run.py` builds an exact $4 \times 4 \times 15$ lattice tube with the 7-site cross $I$ removed (`233` spins, verified $\|x\|_1 \ge 2$ for every retained site) and evaluates exact exterior correlations $\langle \sigma_T \rangle_{\Lambda \setminus I}$ via a 16-bit Kronecker transfer matrix (subtracting a conservative `1e-9` rounding margin). By the Griffiths–Kelly–Sherman (GKS) monotonicity theorem, $\langle \sigma_T \rangle_{\mathbb{Z}^3 \setminus I} \ge c_T^{\mathrm{lb}}$, yielding valid deletion inequalities on $\mu$.
4. **Compact Dual Farkas Certificate (102 Equalities + 11 Inequalities):** `run.py` recomputes and verifies every constraint from scratch:
   - `102` $O_h$-averaged 2-spin and 4-spin lattice-translation equalities (each pair is verified to be an exact $O_h$-equivalent lattice translate).
   - `3` $25 \times 25$ spectral PSD infrared rows $\sum_{u,w} v_u v_w \langle \sigma_{x_u}\sigma_{x_w}\rangle \le (c_0 - 2g)\, v^T \Gamma v$ (with $v^T \Gamma v$ grouped by shell and outward-rounded).
   - `5` exterior-tube GKS deletion rows (`corner`, `f2`, `ax_f2`, `f4`).
   - `2` $19 \times 19$ site-plane reflection positivity rows across $x_1 = 0$.
   - `1` signed multi-shell trigonometric polynomial infrared row $\sum_s a_s \langle \sigma_0 \sigma_{d_s}\rangle \le (c_0 - 2g) J^+(P)$, with $J^+(P) = a \cdot \Gamma + \int \frac{\max(-P(k),0)}{\lambda(k)} \frac{d^3k}{(2\pi)^3}$ rigorously upper-bounded on a symmetry-reduced $N = 96$ box partition using exact 2nd-order midpoint error bounds on interior boxes and $4 \times 4 \times 4$ refinement (effective $N = 384$) on straddling boxes.
5. **Exact 18-Bit Kronecker Butterfly over All $67{,}108{,}864$ Extreme Points:** Using the Dobrushin–Shlosman / Qiu boundary-corner mixture representation over $(c, f) \in \{\pm 1\}^8 \times \{\pm 1\}^{18}$ (`14` $O_h \times \mathbb{Z}_2$ corner orbits $\times$ `262,144` field labels $f$), `run.py` evaluates the dual functional simultaneously at all $2^{26} = 67{,}108{,}864$ extreme points via an exact 18-bit Kronecker butterfly without any upper-cap relaxation loss, and subtracts the explicit Higham IEEE-754 rounding bound $10^{-11} \cdot F_{|R|}(c, f)$. Every single extreme point is strictly positive (`min_rig = +2.388e-05 > 0`), proving $q(0.22926) > 0$ and hence $K_c \le 0.22926$.

---

## Reproduction & Verification

Run with Python 3 (`numpy` and `mpmath` only):

```bash
python3 -O -I -B run.py
```

Observed performance on macOS (Apple Silicon):
- Wall-clock time: `~6.3 s`
- Peak memory footprint: `~143 MB`
- Final output line: `{"interval": ["0.21383675", "0.22926"]}`

All checks are fail-closed (`RuntimeError`, zero `assert` statements) and verified against blind fault-injection tests (tampering with $K$, negating an inequality multiplier, corrupting a translation pair, and perturbing a deletion subset all trigger `RuntimeError`).

---

## References

- M. E. Fisher, *Critical temperatures of anisotropic Ising lattices. II. General upper bounds*, Phys. Rev. **162** (1967), 480–485.
- G. S. Joyce, *On the simple cubic lattice Green function*, Phil. Trans. R. Soc. Lond. A **273** (1972), 583–610.
- J. Fröhlich, B. Simon, and T. Spencer, *Infrared bounds, phase transitions and continuous symmetry breaking*, Commun. Math. Phys. **50** (1976), 79–95.
- A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in $\mathbb{Z}^d$*, Electron. J. Combin. **7** (2000), R21.
- Z. Qiu, *Improved rigorous bounds on the critical inverse temperature of the 3D Ising model*, `arXiv:2611.31872v1` (Nov 2026).

*AI-assistance disclosure: This verification script, certificate search pipeline, and documentation were developed with AI assistance and independently verified end-to-end by deterministic execution and fault-injection testing.*
