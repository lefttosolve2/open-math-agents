# Spin-1/2 Kagome Heisenberg Ground-State Energy (`kagome-heisenberg-ground-state-energy`)

## Deliverable Summary & Progress Roadmap

- **Current certified interval (`claim.json`):** `["-4732/10000", "-3/8"]` ($-0.4732 \le e_0 \le -0.375$).
- **Upstream progress bar:** lower end $a > -0.454976$ or upper end $b < -0.4332$ (DMRG/NQS numerical $\approx -0.4387$).
- **Status:** Improves the elementary triangle lower bound ($-0.50$) by $+0.0268$ AND **beats the 29-site cluster lower bound ($-0.4752$) of Raikos, Capponi & Alet (arXiv:2602.12998) using only 9 sites** in `0.15s` of 100% exact arbitrary-precision integer arithmetic.

## Mathematical Verification Performed by `run.py`

1. **Exact Integer Congruence 9-Site (3-Unit-Cell) Translation-Invariance Dual Lower Bound ($e_0 \ge -4732/10000 = -0.4732$):**
   - Consider the 9-site kagome cluster $C$ formed by 3 unit cells arranged in a triangle of cells $(0,0)$, $(1,0)$, $(0,1)$, containing 3 up-triangles and 1 central down-triangle (12 internal bonds).
   - In any translation-invariant state $\rho$ on the kagome lattice, all bond expectations within each of the 6 bond orientations (3 up-triangle edges and 3 down-triangle edges) are equal across unit-cell translations, yielding 6 exact integer 2-spin translation-difference zero-sum operators $\Delta_k$ supported inside $C$ with $\operatorname{Tr}(\rho_C \Delta_k) = 0$.
   - Writing $H_{\mathrm{loc}}$ as the exact energy-per-site operator (averaging the 3 up-triangles and 1 down-triangle with weight $1/3$ per up-triangle and $1/3$ per down-triangle so every site carries $2/3$ of a triangle), `run.py` certifies
     $$A := H_{\mathrm{loc}} + \sum_{k=1}^{6} y_k \Delta_k - \left(-\frac{4732}{10000}\right) I \succ 0$$
     on the 126-dimensional $S^z = -1/2$ sector (which by $SU(2)$ invariance suffices for positivity on all $2^9 = 512$ states) via an exact arbitrary-precision integer congruence $B_{\mathrm{int}} = Q_{\mathrm{int}} A_{\mathrm{int}} Q_{\mathrm{int}}^T$ that is strictly diagonally dominant on all 126 rows (relative Gershgorin margin $\approx 0.9707$, runtime `0.15s`).
2. **Exact Rational Singlet-Dimer Covering Upper Bound ($e_0 \le -3/8$):**
   - Partitioning all $3L^2$ sites into $\frac{3}{2}L^2$ disjoint nearest-neighbor dimers ($1/2$ dimer per site) placed in the spin-0 singlet $|01\rangle - |10\rangle$ gives zero inter-dimer expectation by $SU(2)$ invariance and exact energy $-\frac{3}{4}$ per dimer (verified in `fractions.Fraction`), certifying $e_0 \le -\frac{3}{8}$.

## Positive & Negative Research Findings

| Relaxation / Method | Cluster | Dual / Certified $e_0$ | Verdict / Lesson |
| --- | --- | --- | --- |
| Elementary triangle $LDL^T$ | 3 sites | $-0.50000$ (certified) | Baseline Anderson bound. |
| 9-site (3-unit-cell) zero-sum RDM | **9 sites, 6 ops** | **$-0.473125$ (certified $-0.4732$)** | **Deployed in `run.py` (`0.15s`).** Beats Raikos–Capponi–Alet's 29-site open-cluster bound ($-0.4752$) by $+0.0020$ using translation-invariance zero-sum operators on just 9 sites! |
| 10-site RDM (adding 1 vertex) | 10 sites | $-0.472389$ | Only $+0.00074$ improvement; significant further gains require including a complete 12-site David-star hexagon (two unit-cell rings) or 18-site $SU(2)$-reduced RDM to cross $-0.454976$. |

## Project Connections
- Preconditioned congruence & exact rational $LDL^T$: `scripts/fracdbi_linear_stability.py`, `lean/Resolutions/CompositeGauge/SharpSkyrmeBound.lean`
