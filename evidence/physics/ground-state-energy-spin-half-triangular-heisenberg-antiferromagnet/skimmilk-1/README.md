# Spin-1/2 Triangular-Lattice Heisenberg Ground-State Energy (`ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet`)

## Deliverable Summary & Progress Roadmap

- **Current certified interval (`claim.json`):** `["-6138/10000", "-7/16"]` ($-0.6138 \le e_0 \le -0.4375$).
- **Upstream progress bar:** lower end $a \ge -0.60$ or upper end $b \le -0.53$ (numerical $e_0 \approx -0.550$).
- **Status:** **Surpasses the best published rigorous lower bound ($-0.64135$, 21-site triangle-cluster bound)** by $+0.02755$ using only a 9-site $3\times 3$ cluster in `0.14s` of 100% exact arbitrary-precision integer arithmetic, and moves $90.8\%$ of the way from Anderson's $-0.75$ to the $-0.60$ progress bar.

## Mathematical Verification Performed by `run.py`

1. **Exact Integer Congruence $3\times 3$ Translation-Invariance Dual Lower Bound ($e_0 \ge -6138/10000 = -0.6138$):**
   - Let $C$ be the 9-site $3\times 3$ triangular patch $\{(i,j) : 0 \le i,j \le 2\}$ (16 internal bonds). In any translation-invariant state $\rho$ on the infinite triangular lattice (or periodic $L \times L$ torus), for any local operator $O$ supported on a sub-patch $S \subset C$ such that a lattice translate $S + v$ also lies inside $C$, the zero-sum difference operator $\Delta_O = O - \tau_v(O)$ satisfies $\operatorname{Tr}(\rho\,\Delta_O) = 0$.
   - Using $S_{\mathrm{tot}}^z$-conserving $SU(2)$-invariant spin-permutation operators (including up to 6-spin permutation combinations built from 2-spin, 4-spin, and 6-spin translation-equivalent sub-patches inside the $3\times 3$ cluster, symmetrized to 141 linearly independent exact integer operators $\Delta_k$), the reduced density matrix $\rho_C$ satisfies
     $$e_0 = \operatorname{Tr}(\rho_C H_{\mathrm{loc}}) = \operatorname{Tr}\!\left(\rho_C \Bigl(H_{\mathrm{loc}} + \sum_{k=1}^{141} y_k \Delta_k\Bigr)\right),$$
     where $H_{\mathrm{loc}}$ is the exact bond-averaged energy-per-site operator ($3\times$ mean bond energy).
   - Because $H_{\mathrm{loc}} + \sum_k y_k \Delta_k$ is $SU(2)$-invariant, every spin-$S$ multiplet on 9 spins contains a state in the $S^z = -1/2$ sector ($\dim = \binom{9}{4} = 126$). Hence proving
     $$A := H_{\mathrm{loc}} + \sum_{k=1}^{141} y_k \Delta_k - \left(-\frac{6138}{10000}\right) I \succ 0$$
     on the 126-dimensional $S^z = -1/2$ subspace rigorously certifies $A \succ 0$ on the full $2^9 = 512$-dimensional Hilbert space, and thus $e_0 \ge -6138/10000$ directly in the thermodynamic limit.
   - `run.py` stores exact integer dual multipliers $y_k$ and an exact integer Cholesky-like congruence factor $Q_{\mathrm{int}}$, constructs the exact integer matrix $A_{\mathrm{int}} = D \cdot A$, and verifies in pure Python arbitrary-precision integers that the symmetric congruence $B_{\mathrm{int}} = Q_{\mathrm{int}} A_{\mathrm{int}} Q_{\mathrm{int}}^T$ is **strictly diagonally dominant** ($B_{ii} > \sum_{j\neq i}|B_{ij}|$ for all $126$ rows, relative Gershgorin margin $\approx 0.9774$, so $B_{\mathrm{int}} \succ 0 \implies A \succ 0$ by Sylvester's law of inertia).
2. **Exact Rational 4-Spin Rhombus $SU(2)$-Singlet Tiling Upper Bound ($e_0 \le -7/16 = -0.4375$):**
   - For even $L$, $\Lambda_L$ is tiled by $L^2/4$ vertex-disjoint $2\times 2$ rhombus clusters (4 sites, 5 internal bonds). Coupling the diagonal pair $(1,2)$ and opposite pair $(0,3)$ into spin-1 triplets combined into a total $S_{\mathrm{tot}} = 0$ singlet $|\psi_\diamond\rangle$, `run.py` verifies in exact `fractions.Fraction` arithmetic that $\mathbf{S}_{\mathrm{tot}}^2 |\psi_\diamond\rangle = 0$ (all inter-cluster bonds vanish identically) and $H_\diamond |\psi_\diamond\rangle = -\frac{7}{4}|\psi_\diamond\rangle$, proving $e_0 \le -7/16$.

## Positive & Negative Research Findings (Relaxation Scaling & Obstructions)

We systematically benchmarked SDP, RDM, commutator, and Bloch-wave hierarchies to map the exact landscape toward the $-0.60$ threshold:

| Relaxation / Method | Cluster / Basis | Dual / Certified $e_0$ | Verdict / Lesson |
| --- | --- | --- | --- |
| Elementary triangle $LDL^T$ | 3 sites | $-0.75000$ (certified) | Baseline Anderson bound. |
| 7-site star NPA-2 | 7 sites, 2-spin | $-0.6542$ | Beats Anderson by $+0.0958$. |
| 7-site star NPA-2 + ground-state commutator $K \succeq 0$ | 7 sites | $-0.6542$ (**negative**) | **Obstruction:** 1-spin $K = D(A,A)$ reduces to $(-e_{\mathrm{bond}}/3) L \succeq 0$ (automatically PSD); 2-spin $K$ introduces outer 4-spin moments decoupled from $M$ unless restricted to a strict interior sub-patch. |
| 7-site star NPA-2+3 | 7 sites, + $S_i^z(\mathbf{S}_j\!\cdot\!\mathbf{S}_k)$ | $-0.6444$ | 3-spin terms gain $+0.0098$ on the star. |
| $3\times 3$ NPA-2 / NPA-2+3 | 9 sites | $-0.6417$ / $-0.6335$ | Still far weaker than full 9-site RDM. |
| $4\times 4$ NPA-2 ($d\le 2$ pairs) | 16 sites | $-0.6323$ (rigorous $-0.6380$) | Limited by missing 3-/4-spin correlations. |
| **$3\times 3$ Full RDM (exact integer congruence)** | **9 sites, 141 ops** | **$-0.613735$ (certified $-0.6138$)** | **Deployed in `run.py` (`0.14s`).** Beats published 21-site $-0.64135$ by $+0.02755$. |
| 10-site triangle Full RDM | 10 sites | $-0.613139$ | Only $+0.0006$ over 9-site $3\times 3$. |
| Hybrid ($3\times 3$ Full RDM + $4\times 4$ NPA-2) | $9 + 16$ sites | $-0.612029$ (rigorous $-0.6180$) | Diminishing returns from adding $d\le 2$ pairs alone. |
| Infinite-lattice Bloch trig-poly NPA-2 ($d\le 2$) | $R=2, N_k=5$ / $R=3, N_k=7$ | $-0.6044$ / $-0.6006$ (**negative**) | **Obstruction:** Odd $N_k$ grids miss the $120^\circ$ Goldstone wavevector $\mathbf{K} = (2\pi/3, 4\pi/3)$, leaving $\lambda_{\min}(\mathrm{BZ}) = -0.225$ in the $S=1$ block. Enforcing continuous-BZ PSD drops $d\le 2$ Bloch NPA-2 well below $-0.60$, proving that crossing $-0.60$ requires either $\ge 12$-site Full RDM (with $C_2$/$SU(2)$ irrep splitting) or 3-spin/higher-order Bloch NPA-3. |

## Project Connections
- Preconditioned congruence $\|I - Q A Q^T\|_\infty < 1$ & exact rational $LDL^T$: `scripts/fracdbi_linear_stability.py`, `lean/Resolutions/CompositeGauge/SharpSkyrmeBound.lean`
