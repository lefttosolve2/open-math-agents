# A two-sided energy enclosure for the pyrochlore Heisenberg antiferromagnet

The certified interval per site is [-0.537327660338, -0.486266905].
The lower certificate retains the four-crown calculation from [PR #251743 by hamehrabi](https://github.com/lefttosolve2/open-math-agents/pull/251743) at a7ce3ccf65f2096c74802a51179b7fc78a56d8d7.
The upper certificate adapts [PR #237283 by laurilehtinen](https://github.com/lefttosolve2/open-math-agents/pull/237283) at 1b488dbce775dd2dd10ca68d7402d5dc96e3ffec under Apache-2.0. It reduces the spin-sector basis sizes from (90,145,65) to (76,120,54) so both bounds can be verified in one official replay. The larger independent upper-only calculation gives -0.486373141.

## What is new, and what is reused

The program is the exact verifier of PR #248227, unchanged except for its `main()`: **8 tier levels** in place of
its three, and the nominal overlap cutoffs chosen for them. The local operator, its orbit coefficients, the four-crown
geometry, the whole-crown positivity check, the pair-overlap certificate and all exact arithmetic are those of #248227,
reused under the repository's Apache-2.0 license, as is its chain of sources:
[PR #243980](https://github.com/lefttosolve2/open-math-agents/pull/243980) (the two-threshold four-crown verifier),
[PR #227989](https://github.com/lefttosolve2/open-math-agents/pull/227989) (the two-crown proof, the pair-overlap
construction and the exact residual machinery) and
[PR #224349](https://github.com/lefttosolve2/open-math-agents/pull/224349) (the orbit coefficients). The published
crown context is [Kránitz and Penc, arXiv:2601.07800](https://arxiv.org/abs/2601.07800);
[Kull et al., Phys. Rev. X 14, 021008](https://doi.org/10.1103/PhysRevX.14.021008) give context for compatibility
constraints between overlapping clusters.

The levels were found by a swarm search in the Emergence Lab app (Claude Opus 5.5 lead agents with CMA-ES scouts and a
JAX fine-tuner), on a float model of this verifier's checks: the crown's low spectrum and the overlap norm of every
possible tier were computed once with #248227's own functions, and each candidate set of levels was scored by the
resulting bound (float model value -0.53732766034). Nothing found that way is trusted: the run below re-proves everything in
exact arithmetic.

## The inequality

Choose levels \(a=b_0<b_1<\dots<b_K\) with \(\Delta_j=b_j-b_{j-1}>0\), K = 8. The local checker proves

\[
h\succeq b_K I-\sum_{j=1}^K\Delta_j P_j,
\]

where \(P_j\) is the orthogonal projection onto an exact SU(2)- and spatially invariant subspace spanned by the crown
states selected below \(b_j\) (in each of the 12 symmetry blocks, the numerically lowest 14 states with energy below
\(b_j+5\cdot10^{-7}\), as in #248227). The inequality is checked on the **whole** crown; no spectral gap or count of low
modes is assumed, and the tiers need neither commute nor be nested. For tier j the pair checker proves
\(\|\widehat P_{i,j}\widehat P_{k,j}\|\le c_j<1\) for every two of the four crowns, which share ten spins. With
\(T(v_1,\dots,v_4)=\sum_i v_i\), \(\|T\|^2\le(1+3c_j)\sum_i\|v_i\|^2\), and averaging the four local inequalities gives

\[
e_0\ge b_K-\frac14\sum_j\Delta_j(1+3c_j)=a+\frac34\sum_j\Delta_j(1-c_j).
\]

The levels, exactly (each on the verifier's grid of steps \(1/(12\cdot2^{24})\)):
-108190475/201326592, -3380941/6291456, -108189577/201326592, -108188317/201326592, -54092947/100663296, -36051397/67108864, -18024745/33554432, -13517189/25165824, -54064193/100663296 (about -0.5373879025, -0.5373860995, -0.5373834421, -0.5373771836, -0.5373651485, -0.5372076780, -0.5371792614, -0.5371248325, -0.5370795031).

| tier | level b_j | states | port order | nominal cutoff | overlap bound c_j (float model) |
|---|---|---|---|---|---|
| 1 | -0.5373860995 | 3 | 189 | 0.370701 | 0.370889 |
| 2 | -0.5373834421 | 5 | 315 | 0.691237 | 0.691537 |
| 3 | -0.5373771836 | 13 | 1155 | 0.721065 | 0.721556 |
| 4 | -0.5373651485 | 30 | 2678 | 0.727645 | 0.728394 |
| 5 | -0.5372076780 | 44 | 4049 | 0.736326 | 0.737238 |
| 6 | -0.5371792614 | 50 | 4707 | 0.739100 | 0.740074 |
| 7 | -0.5371248325 | 54 | 4931 | 0.749208 | 0.750226 |
| 8 | -0.5370795031 | 58 | 5183 | 0.756292 | 0.757352 |

The nominal cutoffs (0.370701, 0.691237, 0.721065, 0.727645, 0.736326, 0.739100, 0.749208, 0.756292) are checked as dyadic cutoffs \(c_Q\) and corrected exactly for column rounding
and Gram discrepancy, \(c=(c_Q+3\eta)/(1-\gamma-3\eta)\), as in #248227; the run prints the exact c of every tier
and the exact endpoint.

## Why the bound is rigorous (as in #248227)

- **Lattice identity.** The crown operator h is a combination of swap words with integral \(Dh\), \(D=12\cdot2^{24}\);
  the checker builds all 48 signed axis permutations, reduces every word modulo FCC translations and verifies that the
  average of the 48 placements is the physical Hamiltonian per site.
- **Whole-crown positivity.** Integer dihedral and spin-flip row bases cover all \(\binom{18}{9}=48620\) middle-sector
  dimensions. Candidate vectors are rounded to integers and projected onto exact total-spin sectors by integer
  interpolation. With \(U_j^*U_j\preceq gI\), \(g=1001/1000\), each tier adds a conservative dyadic rank update whose
  coefficient is rounded down and whose rounding is charged; all K updates are added to one integer residual, their
  errors summed. Positivity of that integer residual proves the displayed inequality.
- **Pair overlaps.** The selected bases are lifted by the identity on the eight private spins and contracted over the
  ten shared ones; the cross matrix's two global spin-flip blocks are certified by \(c_QI\pm K_Q\succeq0\).
- **Exact acceptance.** Every positivity claim is accepted only through an integer Cholesky witness whose exact
  residual is strictly diagonally dominant, with every floating-point product bounded below \(2^{53}\) so it is exact.
  Dense diagonalisation and Cholesky only propose candidates; no spectral count, Ritz residual or factorisation
  success is used as proof.
- **Thermodynamic limit.** All supports embed in large periodic cells; the boundary layer of a van Hove sequence
  changes the energy by a bounded amount per boundary site, which vanishes per site in the limit.

## Exact 48-Site Periodic 2-Ring Pyrochlore Tiling

In integer coordinates where the pyrochlore sites are $p = (x,y,z) \in \mathbb{Z}^3$ with parity vector $b = (x \bmod 2, y \bmod 2, z \bmod 2) \in \{(0,0,0),(0,1,1),(1,0,1),(1,1,0)\}$ and $((x-b_0)+(y-b_1)+(z-b_2))/2 \equiv 0 \pmod 2$, nearest neighbors satisfy $\|p - q\|_2^2 = 2$.

We tile $\mathbb{R}^3$ periodically by the lattice generated by $T_0 = (4, 6, 2)$, $T_1 = (4, 0, 4)$, $T_2 = (12, 12, 0)$ ($\det T = 192$, corresponding to $12$ primitive FCC cells $= 48$ pyrochlore sites per unit cell). Each unit cell is partitioned into **two isomorphic 24-spin four-hexagon rings** (`RINGS_48[0]` and `RINGS_48[1]`), each composed of two 12-spin hexagon dimers joined by two `(2,2)` inter-dimer tetrahedron contacts (`40` internal bonds per ring).

`verify_tiling_and_extract_links()` verifies in pure exact integer arithmetic that:
1. All $48$ sites are valid pyrochlore sites with distinct residues modulo $T$ (`adj(T^T) T^T = (\det T) I` is verified explicitly), so periodic translates partition the pyrochlore lattice without overlap or gaps.
2. Both rings have internal bond graph identically equal to the canonical 40-bond ring `CANON_BONDS`.
3. Searching the exact provably sufficient shift box `[-shift_box, shift_box]^3` finds **12 undirected inter-ring links per 48-site unit cell**, partitioning the $16$ external `(2,2)` contacts of every ring into **12 distinct neighbor rings** (`4` single-UP links with $1$ contact, `4` double-DN links with $2$ contacts, and `4` single-DN links with $1$ contact).
4. Every ring has $12$ distinct neighbor rings (no self-loops and **no parallel edges**, making the ring graph $G$ strictly **simple** and $12$-regular), and every spin has total pyrochlore coordination $6$ (all $40 \times 2 + 16 \times 4 = 144$ bonds per 48-site cell accounted for).

## Exact `SU(2)`-Pure Subspaces and Zero-Float-Trust Certification

Every 24-spin ring is decomposed as $A \otimes B$ (two 12-spin dimers).
1. **Exact 12-spin dimer bases (`S = 0, 1, 2`):** `build_certified_dimer_operators()` generates complete `{-1, 0, +1}` integer non-crossing valence-bond bases $B_S$ for $\ker(S^+_{12})$ in dimensions `132` ($S=0$), `297` ($S=1$), and `275` ($S=2$), verifies $S^+_{12} B_S = 0$ identically in exact `int64` arithmetic, selects a low-energy `n_keep = (90, 145, 65)` integer linear combination $V_S = B_S C_S$ (each cutoff sits inside a spectral gap $\ge 0.016$), re-verifies $S^+_{12} V_S = 0$ identically in exact `int64` arithmetic, and orthonormalizes $G_S = V_S^T V_S$ by 30-digit `mpmath.iv` Cholesky (`L_S^{-1}`).
2. **Certified dyadic matrices (`DMat`) and exact integer limb matmul:** All 12-spin dimer operators (`H_hat`, `T_hat` for all 11 needed spin pairs) are computed as certified dyadic matrices `(M_int, exp2, rad)` where every true matrix entry lies in `[M_int * 2^exp2 - rad, M_int * 2^exp2 + rad]`. Every integer matrix product uses exact centered 13-bit limb splitting (`exact_int_matmul_to_obj`, `exact_int_matmul_i64`) with provable exactness $k_{\text{chunk}} \cdot 2^{26} < 2^{52}$ and runtime `P == rint(P)` checks, and all radius bounds use conservative upward padding (`UP_PAD = 1 + 1e-10`).
3. **Exact Wigner 6j coupling (`S_tot = 0, 1, 2`):** `build_exact_cg_iv()` constructs the exact Clebsch-Gordan and reduced spin-1 tensor coupling tables (`coef_hab_iv`, `coef_t_iv`) in 30-digit `mpmath.iv`, algebraically enforcing exact `SU(2)` multiplet purity for all 24-spin coupled states.
4. **Untrusted discovery + certified verification of 377 local ring states:** Step 4 uses floating-point Lanczos, CG resolvents on UP contacts, and damped polar orthogonalization (`eta = 0.08`) to propose quantized integer trial vectors `W_int` (`1 + 120` singlets for $S_{\text{tot}}=0$, `16 + 120` triplets for $S_{\text{tot}}=1$, `120` quintets for $S_{\text{tot}}=2$). Step 5 discards all floating-point intermediate data and rigorously verifies:
   - Exact integer Gram matrices $G_{S_{\text{tot}}} = W_{S_{\text{tot}}}^T W_{S_{\text{tot}}}$ followed by 30-digit `mpmath.iv` Cholesky orthonormalization (`Linv_24_dm`), certifying exact mutual orthonormality of the vacuum $|0\rangle$, the 16 single-end triplet tags $|a; \mu\rangle$, and all 120 pair multiplets ($J \in \{0, 1, 2\}$, forming $9$ orthonormal Cartesian states $|(a, b); \mu, \nu\rangle$ per unordered pair).
   - Exact integer evaluation of $W^T H_{24} W$ and all 64 reduced spin-transition blocks $W_{S'}^T T_e W_S$, combining exact integer limb products with rigorous Cauchy-Schwarz/Frobenius operator-truncation bounds (`|c_q| (\|dA\|_F \|B\|_F + \|A\|_F \|dB\|_F + \|dA\|_F \|dB\|_F) + |dc| \|A\|_F \|B\|_F` and `\|W_o\|_2 \|W_i\|_2`), then transforming by `Linv_24_dm` into certified `DMat` operators.

## Exact 2-Capacity (`b = 2`) Simple-Graph Variational Bound

On any finite open $L \times L \times L$ periodic supercell $G_L = (V_L, E_L)$ of $N_L = 48 L^3$ spins ($2 L^3$ rings), we define the variational trial state as a coherent superposition over all **2-capacity subgraphs** $M \subseteq E_L$ (subgraphs with $\deg_M(u) \le 2$ for every ring $u \in V_L$):

$$|\Psi_L\rangle = \sum_{\substack{M \subseteq E_L \\ \Delta(M) \le 2}} \left(\prod_{e \in M} t_e\right) |\Phi_M\rangle.$$

Each active link $e = (u, v) \in M$ is assigned a normalized spin-singlet bond state between the corresponding canonical contact tags on rings $u$ and $v$:
- For single-contact links (single-UP, single-DN): $|\phi_{a,b}\rangle = \frac{1}{\sqrt{3}}\sum_{\mu \in \{x,y,z\}} |a; \mu\rangle_u |b; \mu\rangle_v$.
- For two-contact links (double-DN): $|\Phi_e\rangle = \frac{1}{\sqrt{2}}(|\phi_{a_1, b_1}\rangle + |\phi_{a_2, b_2}\rangle)$, merging both contacts into a single link of the simple ring graph $G$.

At every ring $u$, degree-0 rings occupy $|0\rangle_u$, degree-1 rings occupy the corresponding triplet tag $|a; \mu\rangle_u$, and degree-2 rings occupy the corresponding orthonormal 9-state Cartesian pair state $|(a, b); \mu, \nu\rangle_u$ built by exact Clebsch-Gordan coupling of the $J = 0, 1, 2$ pair multiplets.

Because the 16 tags and 120 pair multiplets on each ring are strictly orthonormal and $G_L$ is a **simple** graph:
1. **Exact norm:** $\langle \Phi_M | \Phi_{M'} \rangle = \delta_{M, M'}$, so $\langle \Psi_L | \Psi_L \rangle = Z_{G_L} = \sum_{\Delta(M) \le 2} \prod_{e \in M} w_e$ with $w_e = t_e^2$.
2. **Exact $D_2$ parity vanishing:** Every 0-, 1-, and 2-link Cartesian state is a simultaneous eigenstate of the spin-$\pi$ rotations $R_x(\pi), R_y(\pi), R_z(\pi)$, whereas each contact spin operator $T_c^\mu$ changes parity under the two orthogonal axes. Hence every diagonal one-point expectation $\langle u; \cdot | T_c^\mu | u; \cdot \rangle = 0$ identically, so inactive links contribute zero diagonal energy.
3. **Exact local energy decomposition:** Writing $H_{\text{open}}(G_L) = \sum_{u \in V_L} H_{\text{ring}}(u) + \sum_{e \in E_L} H_{\text{link}}(e)$:
   - Each ring $u$ contributes $E_0 + \sum_{k \in M(u)} \Delta E_1(k) + \sum_{\{k_1, k_2\} \subseteq M(u)} \text{exc}_u(k_1, k_2)$, where $\text{exc}_u(k_1, k_2) = \Delta E_2(k_1, k_2) - \Delta E_1(k_1) - \Delta E_1(k_2)$.
   - Each link $e = (u, v)$ couples only configurations $M$ and $M \cup \{e\}$ (with $\deg_{M \setminus \{e\}}(u), \deg_{M \setminus \{e\}}(v) \le 1$), contributing $C_{K_u, J_v}(e) = 2 t_e V_{K_u, J_v}(e) + w_e (D_{K_u, J_v}(e) + \Delta E_1(u, e) + \Delta E_1(v, e))$ where $K_u \in \{\emptyset\} \cup (N(u) \setminus \{e\})$ and $J_v \in \{\emptyset\} \cup (N(v) \setminus \{e\})$ index any single spectator link at $u$ or $v$, and all intra-link cross-contact and cross-channel terms of double-DN links are included exactly in $V_{K_u, J_v}$ and $D_{K_u, J_v}$.
4. **Unconditional capacity-2 Gibbs vacancy bounds (valid on every finite graph $H$ with arbitrary vertex capacities $b(y) \le 2$):** Let $S_{1,\max} = \max_u \sum_{e \ni u} w_e$ and $S_{2,\max} = \max_u \sum_{\{e_1, e_2\} \ni u} w_{e_1} w_{e_2}$. Partitioning $Z_H = Z_0 + Z_1 + Z_2$ by $\deg_M(x) \in \{0, 1, 2\}$, dropping capacity reductions on neighbors gives $Z_1 \le S_{1,\max} Z_0$ and $Z_2 \le S_{2,\max} Z_0 \le S_{2,\max}(Z_0 + Z_1)$. Therefore:
   $$q_H(x) := \Pr_H[\deg_M(x) \le 1] \ge \frac{1}{1 + S_{2,\max}} =: q_{\text{lo}}, \qquad p_H(x) := \Pr_H[\deg_M(x) = 0 \mid \deg_M(x) \le 1] \ge \frac{1}{1 + S_{1,\max}} =: p_{\text{lo}}.$$
   With $p_{\text{lo}} \le q_{\text{lo}}$ explicitly certified, for every interior link $e = (u, v)$ the spectator weight ratios in $G_L - e$ relative to $Z_{G_L - u - v}$ satisfy $r_{K,0} \in [w_K q_{\text{lo}}, w_K]$, $r_{0,J} \in [w_J q_{\text{lo}}, w_J]$, $r_{K,J} \in [w_K w_J q_{\text{lo}} p_{\text{lo}}, w_K w_J]$ (covering both triangles where $K, J$ share a common neighbor $z$ and non-triangles where they do not), and $r_{\text{blk}} \le S_{2u}(1 + S_{1v} + S_{2v}) + (1 + S_{1u}) S_{2v} =: B_{\text{hi}}$. Every interior ring's pair marginal satisfies $P_u(k_1, k_2) \in [w_{k_1} w_{k_2} q_{\text{lo}}^2 / (1 + S_{1u} + S_{2u}), \; w_{k_1} w_{k_2} / (1 + q_{\text{lo}} S_{1u})]$.
5. **Thermodynamic limit:** For the $O(L^2)$ boundary rings and links of the finite open $L \times L \times L$ box, local contributions are bounded by an $L$-independent constant, yielding
   $$e_0 = \lim_{L \to \infty} \frac{E_0(G_L)}{48 L^3} \le \lim_{L \to \infty} \left(\frac{2 E_0 + E_{\text{ed}}^{\text{hi}} + E_{\text{ex}}^{\text{hi}}}{48} + O\!\left(\frac{1}{L}\right)\right) = \frac{2 E_0 + E_{\text{ed}}^{\text{hi}} + E_{\text{ex}}^{\text{hi}}}{48} \le -0.486373061 < -0.48637.$$

## Reproduction

Run with Python 3.12, NumPy, and mpmath. Neither side reads external data. The lower certificate uses exact integral and rational comparisons after its numerical proposals. The upper certificate selects trial vectors numerically, then verifies their Gram matrices, Hamiltonian and spin-transition matrices by exact integer arithmetic and outward interval error bounds. It verifies all capacity, vacancy, and variational comparisons for the smaller bases before printing both endpoints.

Codex assisted with combining the two verifiers, choosing the smaller bases, and checking the resulting enclosure.

Official sandbox job 895 reproduced both endpoints in 484 seconds on compute-01.
