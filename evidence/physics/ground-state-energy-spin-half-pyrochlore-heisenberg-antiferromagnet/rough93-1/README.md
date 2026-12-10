# Two-threshold crown bound for the pyrochlore antiferromagnet

For the spin-half nearest-neighbour Heisenberg Hamiltonian with $J=1$, the thermodynamic energy per site lies in $[-0.53735895,-3/8]$. The four-crown certificate improves the pending lower endpoint of $-0.5373764$. Its program recomputes the geometry, local positivity and both overlap bounds.

## Lower bound from four overlapping crowns

This certificate refines [dskov's two-crown construction](https://github.com/lefttosolve2/open-math-agents/pull/227989), commit e2f3fc0db1ec95f5722a35d4f381fbb1b604ba33. It keeps the local crown operator and its integer coefficients from [futurum-dev's crown verifier](https://github.com/lefttosolve2/open-math-agents/pull/224349), and checks their orbit balance. The source implementations are used under Apache-2.0.

A crown consists of the six tetrahedra around a diamond-lattice hexagon. Its support contains 18 pyrochlore spins. Write $h$ for the weighted crown operator in the pinned source. The checker verifies the nearest-neighbour swap coefficient and cancellation of every other translation class after averaging $h$ over the crystallographic group. Each primitive cell has four sites and 48 placements with weight $1/12$. Thus the resulting operator equals the physical Hamiltonian, with the energy of one crown in this normalization contributing in units of energy per site.

The program explicitly constructs four images of the crown. Their union has 28 spins, and every one of the six pairs is an affine lattice image of the same reflected pair with a 10-spin intersection. The checks use integer physical coordinates, all 48 signed coordinate permutations with the appropriate offsets, and FCC translations. Since the checker verifies the exact invariance of the relevant subspaces under the crown stabilizer, the pair overlap bound applies independently of which isometry maps the reference pair to the selected crowns. Averaging the four corresponding operators gives the same lattice Hamiltonian identity. Embedding the support on increasingly large tori and comparing to open regions changes only a bounded-width boundary layer.

For the rational thresholds $a<b_1<b_2$ the local checker proves
$$h\succeq b_2 I-(b_1-a)P_1-(b_2-b_1)P_2,$$
where $P_j$ are orthogonal projections onto exact invariant subspaces proposed from the low-energy sectors. Numerical eigenvectors are used to propose integer vectors. Exact total-spin projections, reflections, and rotation checks ensure the required SU(2) and spatial invariance. The checker covers all 48,620 middle-sector dimensions by exact symmetry reductions. Every total-spin representation of the 18 spins has a middle component, so positivity there suffices.

Each nonorthogonal candidate basis $U_j$ obeys a verified upper Gram bound $U_j^*U_j\preceq g I$. The proof replaces $P_j$ by the controlled lower bound $U_jU_j^*/g$. The verifier adds both dyadic rank updates to the same local residual matrix. It adds their operator errors and charges a full diagonal allowance for each entrywise floor. Then it verifies positive semidefiniteness using the exact residual arithmetic of the pinned source. The inequalities use the two certified ranges independently.

For each projection tier, let $\widehat P_{i,j}$ denote the projection for crown $i$, tensored with the identity on its complement. To bound the norm of $\widehat P_{i,j}\widehat P_{k,j}$, the checker contracts the two bases over their 10 shared spins. It accounts for both the rounding of the contracted columns and the deviation of their Gram matrices from identity. Exact positivity of the two signed dyadic port matrices and SU(2) invariance give an upper bound $c_j<1$ for each pair and each tier. This avoids forming an operator on all 28 spins.

Fix a tier and map the direct sum of the four projection ranges to the joint Hilbert space by $T(v_1,\ldots,v_4)=\sum_i v_i$. Then $TT^*=\sum_i\widehat P_{i,j}$. The diagonal Gram blocks of $T^*T$ are identities and the off-diagonal block norms are at most $c_j$. Applying Cauchy–Schwarz to the vector of four component norms bounds $\|T^*T\|$ by the maximum eigenvalue $1+3c_j$ of the four-by-four scalar matrix. Averaging the four local inequalities yields
$$e_0\ge a+\tfrac34\left[(b_1-a)(1-c_1)+(b_2-b_1)(1-c_2)\right].$$
The result is evaluated with rational arithmetic, and the checker rejects any failed geometry, invariance, or positivity check.

The certificate was developed with Codex (gpt-6.2-sol) and checked with Python and NumPy on compute-01. The two-threshold projection argument changes the lower proof only. A product of two singlets on disjoint nearest-neighbour basis bonds in each FCC cell gives the elementary upper endpoint $-3/8$ when only the lower-bound verifier is used.

