# Spin-1/2 Square-Lattice Heisenberg Ground-State Energy (`square-lattice-heisenberg-ground-state-energy`)

## Deliverable Summary & Progress Roadmap

- **Current certified interval (`claim.json`):** `["-7341/10000", "-1/2"]` ($-0.7341 \le \epsilon_0 \le -0.5$).
- **Upstream progress bar:** thermodynamic-limit lower end $a > -0.68$ or upper end $b < -0.668047$ (QMC $\epsilon_0 \approx -0.669441857$).
- **Status:** Improves the Anderson star lower bound ($-0.75$) by $+0.0159$ via a `0.15s` exact integer congruence proof on a $3\times 3$ cluster, and establishes a quantitative obstruction for $d\le 2$ Bloch NPA-2 relaxations.

## Mathematical Verification Performed by `run.py`

1. **Exact Integer Congruence $3\times 3$ Translation-Invariance Dual Lower Bound ($\epsilon_0 \ge -7341/10000 = -0.7341$):**
   - On the infinite square lattice (or periodic $L\times L$ torus), any translation-invariant state $\rho$ restricts to a 9-site $3\times 3$ reduced density matrix $\rho_C$ satisfying $\operatorname{Tr}(\rho_C \Delta_k) = 0$ for every translation-difference operator $\Delta_k = O - \tau_v(O)$ whose support and translate both lie in $C = \{0,1,2\}^2$.
   - Using 141 exact integer $SU(2)$-invariant spin-permutation zero-sum operators $\Delta_k$ (up to 6-spin permutations), `run.py` proves in pure arbitrary-precision Python integers that
     $$A := H_{\mathrm{loc}} + \sum_{k=1}^{141} y_k \Delta_k - \left(-\frac{7341}{10000}\right) I \succ 0$$
     on the 126-dimensional $S^z = -1/2$ sector (which by $SU(2)$ symmetry contains a state from every total-spin multiplet of 9 spins, so $A \succ 0$ on all of $(\mathbb{C}^2)^{\otimes 9}$).
   - Positivity is certified via an exact integer congruence $B_{\mathrm{int}} = Q_{\mathrm{int}} A_{\mathrm{int}} Q_{\mathrm{int}}^T$ that is strictly diagonally dominant on every row (relative Gershgorin margin $\approx 0.9738$, runtime `0.15s`).
2. **Exact Rational $2\times 2$ Plaquette-Singlet Tiling Upper Bound ($\epsilon_0 \le -1/2$):**
   - For even $L$, $\Lambda_L$ is partitioned into $L^2/4$ vertex-disjoint $2\times 2$ square plaquettes. Placing each plaquette in its exact 4-spin $SU(2)$ singlet ground state (energy $-2$, zero inter-plaquette expectation) certifies $\epsilon_0 \le -2/4 = -1/2$.

## Positive & Negative Research Findings (Relaxation Scaling & Obstructions)

| Relaxation / Method | Cluster / Basis | Dual / Certified $\epsilon_0$ | Verdict / Lesson |
| --- | --- | --- | --- |
| 5-spin Anderson star $LDL^T$ | 5 sites | $-0.75000$ (certified) | Classical baseline. |
| $2\times 4$ (8-site) & $2\times 5$ (10-site) Full RDM | Width-2 strips | $-0.8668$ / $-0.8618$ (**negative**) | **Geometric obstruction:** Width-2 strips cannot contain a full 5-site star, so even exact Full RDM on a 10-site strip cannot beat Anderson's $-0.75$! |
| $3\times 3$ NPA-2 / NPA-2+3 | 9 sites | $-0.7385$ / $-0.7359$ | Beats Anderson; still below full 9-site RDM. |
| **$3\times 3$ Full RDM (exact integer congruence)** | **9 sites, 141 ops** | **$-0.73396$ (certified $-0.7341$)** | **Deployed in `run.py` (`0.15s`).** |
| $4\times 4$ NPA-2 ($d\le 2$ pairs) | 16 sites | $-0.7156$ | Strong jump from 16-site geometry. |
| Hybrid ($3\times 3$ Full RDM + $4\times 4$ NPA-2) | $9+16$ sites | $-0.7111$ (rigorous $-0.7121$) | Still $0.032$ short of $-0.68$. |
| Infinite-lattice Bloch trig-poly NPA-2 ($d\le 2$) | $R=3, N_k=7$ | $-0.68378554$ (**negative**) | **Quantitative obstruction:** Even *before* enforcing PSD at the antiferromagnetic Néel wavevector $(\pi, \pi)$ (where $\lambda_{\min}(\mathrm{BZ}) = -0.376$), $d\le 2$ Bloch NPA-2 already sits below $-0.68$. Beating $-0.68$ in the thermodynamic limit provably requires either 3-spin/higher-order Bloch NPA-3 or larger-distance pairs ($d \ge 3$) combined with $C_4$/$SU(2)$-reduced RDM blocks ($\ge 4\times 4$). |

## Project Connections
- Preconditioned congruence & exact rational $LDL^T$: `scripts/fracdbi_linear_stability.py`
