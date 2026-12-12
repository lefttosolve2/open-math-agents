# Two-sided enclosure for the triangular spin-1/2 Heisenberg antiferromagnet

For nearest-neighbor exchange J = 1, the checker verifies the thermodynamic energy per site in [-0.572951988283721, -0.543324010455329]. The lower two-hexagon checker and its analytic reduction are from [PR #223676 by futurum-dev](https://github.com/lefttosolve2/open-math-agents/pull/223676) at 4ceeb46f8f8325d186f042be7a62981c05feee3c. The upper Householder and plaquette-seam checker and its analytic reduction are from [PR #252269 by dguera](https://github.com/lefttosolve2/open-math-agents/pull/252269) at a7b35dbeb4f3522348345c0d35491fa8d12b6d52. The combined program verifies the same two certificates with a smaller Gram cap of 0.05789 and twelve-place outward rounding. Official sandbox job 617 reproduced both endpoints in 427 seconds.

## Operator and normalization

Use axial coordinates on the triangular lattice, with positive bond directions $(1,0),(0,1),(1,-1)$. The 19 sites of $A$ satisfy $\max(|x|,|y|,|x+y|)\le2$ and are numbered in lexicographic order. For the swap $U_{ij}$ of two spins, $B_{ij}=\mathbf S_i\cdot\mathbf S_j=U_{ij}/2-I/4$. This follows from the singlet and triplet eigenvalues. A single edge in the embedded operator data denotes $B_{ij}$. Two or three disjoint edges denote the product of their swaps. Each integer numerator divided by $2^{26}$ multiplies the mean over the distinct images of the word under the twelve patch symmetries. The 20 single-edge, 176 two-edge and 43 three-edge orbits specify $h$ completely.

The rotations $r(x,y)=(-y,x+y)$ and reflection $f(x,y)=(y,x)$ generate the group. `exact_geometry` checks its site permutations and multiplication table. `operator` checks disjointness, expands every orbit, converts the bonds to swaps plus an identity coefficient, and checks the coefficient dictionary against every patch symmetry. All swap words are real Hermitian involutions, so the resulting operator is Hermitian. Every site permutation commutes with applying the same spin rotation to every site and with collective spin raising and lowering.

Let $B=A+(1,0)$, let $R(x,y)=(1-x,-y)$, and set $g=(h_A+Rh_AR)/2$ on the 24-site union, with identity on the unused sites. Local inversion belongs to the patch group. The verifier checks that reflecting the dictionary gives exactly the translated dictionary on $B$. Expanding swaps as $2B_{ij}+I/2$ and subtracting the lexicographically least endpoint of each monomial gives its exact translation class, including orientation. The empty monomial retains its own class. The coefficient sums for the mean are 1 for each of the three nearest-neighbour classes and zero for every other class, including the empty class.

Consequently on all sufficiently large periodic $L\times L$ tori, $\sum_t g_t=H_L$. Translation merely permutes the terms in the sum of a given monomial. If $g\ge aI$, then $E_0(L)\ge L^2a$. This proves the lower bound on the thermodynamic limit and on the liminf. Removing or adding the bonds on a boundary changes the energy by at most the sum of their norms, which is $O(L)$ for these boxes. Tiling a large open square by squares of side $L$ changes the energy per site by $O(1/L)$ from seams and a vanishing fraction from the uncovered strip. Taking the large-box limit first gives existence of the common thermodynamic energy density.

For the upper bound use $L$ divisible by three. Color a site by $(x-y)\bmod 3$ and assign the colors coplanar unit Bloch vectors separated by $120^\circ$. Each of the $3L^2$ nearest-neighbour bonds has expectation $\cos(120^\circ)/4=-1/8$ in the product state. The variational principle gives $e_0\le-3/8$.

## Spin and spatial reductions

For $n$ spins let $V_k$ be the orthonormal bit-mask space with $k$ down spins. Let $E=S^+$ remove a down spin in all possible ways and let $F=E^*=S^-$. On $V_k$, $[E,F]=(n-2k)I$, so $F$ is injective below the middle level and $E:V_k\to V_{k-1}$ is onto through the middle. The primary spaces $K_k=\ker E$ there have dimension $d_k=\binom nk-\binom n{k-1}$ (second binomial zero at $k=0$). For $v\in K_k$ the commutator gives

$$
 E F^t v=t(n-2k-t+1)F^{t-1}v .
$$

Thus $F^t/(t!\sqrt{\binom{n-2k}{t}})$ is an isometry on $K_k$ for $0\le t\le n-2k$. Different primary spaces have orthogonal images at any fixed level, by moving the longer lowering string across the inner product. Counting $\sum_k d_k(n-2k+1)=2^n$ gives the full space. An operator commuting with the ladders has the same action on isometric descendants. Alternatively, bit complementation transfers an inequality from $V_j$ to $V_{n-j}$ for a swap Hamiltonian. We use this latter choice of frame in negative magnetizations.

For $n=19$, `johnson` constructs the orthogonal projector $P$ onto $K_k$. For $d=|A_1\setminus A_2|$ between two $k$-masks its entry is $\alpha f_d$, where

$$
 \ell=\mathop{\rm lcm}_{0\le d\le k}\binom{19-k}{d},\quad
 f_d=(-1)^d\ell/\binom{19-k}{d},\quad
 \alpha=(20-2k)/((20-k)\ell).
$$

The program checks $(d+1)f_d+(19-k-d)f_{d+1}=0$, which sums the extensions of a $(k-1)$-mask and proves $EP=0$. It counts the intermediate masks in $P^2$ by their occupancies in the four Venn regions of the two masks, checks idempotence at each distance, and verifies the trace $d_k$. Symmetry and distance dependence give self-adjointness and commutation with all permutations.

For each primary spatial row, $Q=q/12$ is a group-ring projector. The coefficients of $q$ at $r^j f^t$ in the four real one-dimensional representations are the appropriate rotation and reflection signs. For the two remaining rows they are the integers $2\cos(2\pi m j/6)$ with $m=1,2$. `group_algebra` checks all products in the finite integer group ring. For the latter rows $T=(r-r^{-1})q$ satisfies $T^*T=36q$. The second projector has numerator $TT^*/36$, so $(r-r^{-1})/\sqrt3$ is an isometry from the primary row onto its partner. All eight projectors are checked self-adjoint, mutually orthogonal, idempotent after normalization, and summing to the identity. The isometries commute with $h$ and $P$.

`fixed_counts` counts invariant $k$-subsets from the cycles of each permutation. Equivariance and surjectivity of $E$ give the character on $K_k$ as the difference of its two consecutive subset characters. `ranks` contracts this character with $q/12$ and checks integrality, the sum over all spatial rows, and ultimately all $2^{19}$ states. For $n=24$ every spin ladder has a twelve-down descendant. Since $g$ commutes with the ladders, bounding its restriction to $V_{12}$ suffices. The multiplicities there sum to $\binom{24}{12}=2{,}704{,}156$.

## Local certificate and the exact frame

Write $D=24\cdot2^{26}$. The internal cutoff $b$ is the input cutoff rounded upwards to the $1/D$ grid. The coefficients of $D(h-bI)$ are integers. For the selected masks $s_i$ put $v_i=QP|s_i\rangle$, $K=qP/\alpha$ and $S=12D/\alpha$. The uncorrected congruence assembled by `assemble` is

$$
 J_{ij}=S\langle v_i,(h-bI)v_j\rangle .
$$

The folded action uses the orbit representatives of the masks. For each $g$ the program checks $qg=u q+v qr$ in the group ring with signed coefficients in $\{-1,0,1\}$. This reduces a projected mask to at most two representative columns. `folded_rows` applies the disjoint swaps of the integer operator to each seed and accumulates their weights in that pool. `kernel_tile` evaluates $K$ there by summing the twelve translated distance kernels. Their product gives $J$. Integer symmetry and the number of selected masks are checked.

A primary wave is defined by the rounded integer coefficients $c_i$ and a power $p$. Its exact physical vector is

$$
 w=\frac{1}{2^p\sqrt S}\,K\sum_i c_i |s_i\rangle .
$$

It belongs exactly to the range of $QP$. No orthogonality or eigenvector equation for the proposed waves enters the proof. `unfold` recovers the integer amplitudes of the numerator on any mask by the group-ring relations. For a wave with integer samples $z_i$ at the seeds, $\langle v_i,w\rangle=z_i/(2^p\sqrt S)$. Its contribution to the scaled congruence is $2^{-2p}zz^T$. Thus the corrected matrix represents $h-bI+\sum_w ww^*$ on the selected vectors.

`corrected` scales the congruence by $2^e$, floors each scaled wave outer product entrywise, and subtracts $rmI$ for a block of order $r$ with $m$ waves. The difference from the true scaled congruence, before that diagonal subtraction, has absolute row sums at most $rm$. After the subtraction the computed matrix is a Loewner lower bound. Its strictly positive certificate also proves independence of the $v_i$, since any dependence would give a null vector in the true congruence. `independent_waves` also checks full column rank of each integer coefficient array by elimination modulo the verified prime 65521. Full modular rank implies full rational rank. The Gram upper bound itself allows dependencies. There are exactly as many selected vectors as the trace rank, so the inequality holds on the whole row.

Transfer the **entire corrected inequality** by the equivalent-row isometry, then by the normalized lowering isometries. Take their orthogonal direct sum at each magnetization and complement bits on the opposite levels. This defines the full local correction $WW^*$ and proves $h\ge bI-WW^*$ on all 19 spins. The numerators of descended waves are computed by the divided powers $F^t/t!$ in `ladders` with exact divisibility checks. Their squared normalization gains $\binom{19-2k}{t}$, and the other row gains a factor of 3 when its numerator is $r-r^{-1}$. Construction by isometric copies supplies all off-primary rows and descendant corrections. It avoids any assumption of symmetry for an independently rounded physical eigenvector.

The small list of approximate root values guides `generate_coefficients`. It factors a floating shifted matrix below the proposed roots, builds a block inverse Krylov space and uses Rayleigh–Ritz there. Approximate vectors are scaled and rounded to integer coefficients. Numerical convergence is only a condition on generating a proposal. Every accepted integer frame has to pass all local and overlap tests again.

## Integer positivity test

`positive` scales an integer symmetric matrix $J$ to $A=2^{-s}J$. `cholesky_proposal` computes a floating Cholesky factor with a small diagonal safety shift and rounds it at $p=40$ or $46$ bits to $Z$. To prove positivity, `verify_factor` forms a symmetric approximation $H$ to $2^{58}(A-2^{-2p}ZZ^T)$ using floors of exact integer terms. At 40 bits it splits $Z$ into balanced radix-$2^{20}$ limbs, uses their low and high products, and gets the cross product by subtracting these two from the product of their sums. At 46 bits it uses the nine ordered products of three radix-$2^{16}$ limbs. With $m=3$ or 9 terms the entrywise error is bounded by $m+1$ grid units. The acceptance test is

$$
 \min_i\left(2H_{ii}-\sum_j |H_{ij}|-r(m+1)\right)>0 .
$$

Each Gershgorin interval of the true residual then lies strictly above zero. Adding the positive Gram $2^{-2p}ZZ^T$ proves $A>0$ and $J>0$. This same witness test certifies the overlap inequalities. The comparison uses integer residuals even when different BLAS implementations propose different factors.

## From two local frames to a global bound

On the twelve-down space, let $X$ embed $W$ with an identity on the five outside spins. Label a column by the exterior mask $u$ and a local column at $k=12-|u|$. Only $7\le k\le12$ occurs. The exterior summands are orthogonal and the dimensions of their mask spaces sum to $\binom{24}{12}$. The second inequality uses $RX$. Consequently

$$
 g\ge bI-\tfrac12 [X,RX][X,RX]^* .
$$

We need an upper bound on the singular norm of this concatenation. `round_wave` constructs a nearby dyadic frame $Y$ on grid $2^{-28}$. A scalar amplitude before rounding has the form $z/(2^p\sqrt L)$ with $L$ a positive rational. For $h=1+\mathrm{bitlength}(\max|z|)$ the integer multiplier is the exact floor of $2^{28-p+h}/\sqrt L$, found by integer square root of a rational floor. Rounding the magnitude of the product to the nearest grid point introduces at most half a unit. The multiplier floor loses less than $\max|z|/2^h<1/2$ unit. Thus the error per entry is strictly less than one grid unit, and the verifier checks that adding the half-unit rounding bias is safe in signed 64-bit arithmetic. Here $Y$ also denotes the embedding with the exterior identity. For $n_k$ masks and $m_k$ columns the Frobenius bound and the direct sum over the exterior give

$$
 \|[X,RX]-[Y,RY]\|^2\le\epsilon^2=2\max_k(n_k m_k)\,2^{-56}.
$$

For the integer amplitudes of $Y$, let $D_0$ be their direct-sum Gram over the exterior masks and $C$ their cross Gram with the reflected columns. Both are symmetric and the concatenated Gram, in integer grid units, has equal diagonal blocks $D_0$ and off-diagonal blocks $C$. Its even and odd exchange subspaces give $D_0\pm C$. This is an orthogonal change of basis on the entire column domain, including any kernel.

`overlap` forms a cross block between outside masks $u,v$ using the 14 shared spins. In local $A$ coordinates the internal wing holds $v$, and the shared mask has $12-|u|-|v|$ down spins. On the other copy the internal wing holds $u$ and the shared spins are permuted by $R$. Each compatible full mask occurs exactly once in this dot product. The opposite-magnetization local arrays are exact bit complements in identical column order. Global bit reversal therefore exchanges $u$ and $31-u$ with no sign. It commutes with $R$. Every column in the first half is paired with one in the other half. On reversal parity $t=\pm1$ the cross block is $C_{00}+t C_{01}$, where the columns of $C_{01}$ are in partner order. The four choices of reversal and copy-exchange signs exhaust the concatenated column space.

The final split exploits reflection in the axis through the two centers, $L(x,y)=(x+y,-y)$. Before forming the physical frames we rotate both carrier rows by the same local $r$. This conjugates the already proved inequality by a symmetry of $h$. The rotation commutes with the partner map and the spin ladders. Rounding by magnitude and restoring the sign preserves reflection parity. The verifier also checks that parity directly on every local dyadic column.

`reflection_action` checks the site involution and its commutation with $R$, maps each exterior mask under the reflection, and transfers its sign through the paired reversal coordinates. It checks the resulting permutation $p$ and signs $s_i$ define an involution. For **each complete integer cap-minus-Gram matrix** $G$, `split_positive` explicitly checks $G_{p(i),p(j)}=s_i s_j G_{ij}$ for all indices. Thus the last split remains certified independently of the parity derivation.

In parity $l=\pm1$, take $e_i$ for each fixed point of sign $l$ and $e_i+l s_i e_{p(i)}$ once for each two-cycle. These vectors have disjoint supports in each parity. Together both parities cover every column, and the verifier checks the sum of their dimensions. If $v_i$ denotes one such vector, commutation gives $\langle v_i,Gv_j\rangle=\|v_i\|^2\langle e_i,Gv_j\rangle$. The program computes this integer congruence, checks its symmetry and proves it positive. No part of the upper bound discards an untested column direction.

Let $c$ be the certified cap for the dyadic Gram after dividing by $2^{56}$. The checker proves strict positivity of the integer cap minus the Gram on every column block and checks all dimensions. `ceiling_sqrt` rounds square roots upwards to 40 binary places using only integers. If $u,v$ are these upper square roots of $c,\epsilon^2$, respectively, the singular-norm triangle inequality gives $\|[X,RX]\|^2\le\mu=(u+v)^2$. Finally `finish` checks the submitted endpoint $a\le b-\mu/2$ with fractions.

## Arithmetic and resource bounds

Geometry, group products, characters, projector identities, orbit coefficients, cutoffs and the last inequalities use Python integers or `Fraction`. The verifier checks the binary64 and signed-integer formats. The following bounds are evaluated from the actual inputs.

- Site masks and swap indices fit the checked widths. Twice the sum of absolute integer operator weights is below $2^{53}$, bounding each bin accumulation including both folded slots. For a kernel tile, $K_{\max}=\sum_g |q_g|\max_d|f_d|<2^{31}$ bounds every partial group sum. Multiplying it by the largest absolute folded row sum gives a bound below $2^{53}$ on every assembly dot. For wave assembly the checked bound is $r K_{\max}\max|c_i|<2^{53}$ across all tiles.
- Signed-integer operations that form local Gram products, shift powers of two, subtract diagonal reserves, unfold orbit rows, subtract partner rows and accumulate a lowering step are checked against $2^{63}$ before use. In a lowering step a target mask has exactly $j+1$ contributions. The coefficients of the divided powers are integral by the checked divisions. The quantization multiplier and its largest product are checked before casting or shifting, and the dyadic output fits a signed 32-bit array.
- A local dyadic column squared norm is accumulated in signed 64-bit integers after checking the number of entries times the largest squared amplitude. Every squared norm is then checked below $2^{53}$. Cauchy–Schwarz bounds the sum of absolute products in each overlap dot by the product of these column norms, also for restricted or permuted masks. The exact mask checks ensure that a restricted dot uses distinct masks. Thus the binary64 integer dots for both diagonal and cross Grams are exact for any accumulation order.
- In `verify_factor`, each limb dot has a checked bound equal to its length times the two largest limb magnitudes, strictly below $2^{53}$. This covers the limb sums used for the three-product formula. An omitted trailing strip is checked zero. Cross-term integer subtractions are bounded by $3\cdot2^{53}<2^{63}$. `scaled_floor` bounds left shifts and uses arithmetic right shifts for floors. Each residual subtraction and each tile's absolute row or column sum is range checked. Totals across tiles use Python integers.
- The Gram panels have entries bounded by the checked absolute dot bound. The program bounds their sums, shifts and reflection congruences before forming them in signed 64-bit arrays. Modular elimination reduces after each multiplication or subtraction with a checked bound of $65521^2+65521$.
- These binary64 products and partial sums are exactly representable integers under the stated bounds. Floating eigenvectors, inverse solves, normalization and Cholesky only generate proposals. A different proposal can certify the same claim or trigger an exception. It cannot cause the program to accept a false inequality.

## Part 2: Exact Householder Strip MPS + 2-Layer $SO(16)$ Plaquette Seam Upper Bound ($e_0 \le -0.54332$)

### 2.1 $120^\circ$ Coplanar Frame and Exact Rational Householder Right-Isometric Strip Tiling

On every periodic torus $\Lambda_M$ of side $M = 3 p W L$ ($p = 1, 2, \dots$; $W = 6$, $L = 6000$), the single-valued site-wise unitary spin rotation

$$U_{\mathrm{tw}} = \prod_{(x, y) \in \Lambda_M} \exp\!\left(-i \frac{2\pi}{3}(x - y) S^y_{(x, y)}\right)$$

maps $H_M$ to the real translation-invariant Hamiltonian $\tilde{H}_M = U_{\mathrm{tw}}^\dagger H_M U_{\mathrm{tw}}$ with two-site bond operators (ordered first tensor factor $\to$ second tensor factor):

$$h_s = -\frac{1}{2}(S^x \otimes S^x + S^z \otimes S^z) - (i S^y)\otimes(i S^y) + s \frac{\sqrt{3}}{2}(S^x \otimes S^z - S^z \otimes S^x), \qquad \|h_s\|_2 = \frac{3}{4},$$

where $s = +1$ on horizontal bonds $(c, r) \to (c+1, r)$ and $s = -1$ on vertical bonds $(c, r) \to (c, r+1)$ and diagonal bonds $(c, r+1) \to (c+1, r)$.

Partition $\Lambda_M$ into $(M/L) \times (M/W) = 3p \times 500p$ congruent $W \times L$ parallelogram tiles ($W = 6, L = 6000$, $36{,}000$ spins and $108{,}000$ bonds per tile). On each tile, spins are ordered column-by-column $k = c W + r$ ($c \in \{0,\dots,L-1\}$, $r \in \{0,\dots,W-1\}$) and carry an **exact rational right-isometric MPS** $|\psi\rangle$ of bulk bond dimension $\chi = 128$:

- Each site tensor $W_k = [A_{k,0}\ \ A_{k,1}] \in \mathbb{Q}^{\chi_{\mathrm{in}} \times 2\chi_{\mathrm{out}}}$ ($\chi_{\mathrm{in}} \le 2\chi_{\mathrm{out}}$) is defined mathematically as the exact rational product of integer Householder reflections:
  $$W_k = D_k [I_{\chi_{\mathrm{in}}}\ \ 0] H(v_{\chi_{\mathrm{in}}-1}) \cdots H(v_0), \qquad H(v) = I - \frac{2}{v^T v} v v^T \in O(2\chi_{\mathrm{out}}, \mathbb{Q}), \quad D_k = \operatorname{diag}(\pm 1),$$
  where `run.py` verifies $v_j^T v_j > 0$ in exact Python `int`. Because every $H(v)$ is symmetric orthogonal over $\mathbb{Q}$, **$W_k W_k^T = A_{k,0} A_{k,0}^T + A_{k,1} A_{k,1}^T = I_{\chi_{\mathrm{in}}}$ holds identically over $\mathbb{Q}$ at every site** without any numerical Kraus-norm assumption.
- Bond dimensions start at $\chi_0 = 1$ entering $(0,0)$ ($1 \to 128$ at $(0,0)$, bulk $\chi = 128$ across columns $1 \dots L-3$, and exact dyadic right taper $128 \to 64$ at $(L-2, 5)$ followed by $64 \to 32 \to 16 \to 8 \to 4 \to 2 \to 1$ across column $L-1$). Consequently:
  1. **Exact unit normalisation:** $\langle \psi | \psi \rangle = 1$ identically over $\mathbb{Q}$.
  2. **Exact identity right environments:** Tracing from site $W L - 1$ leftward yields $R_k = I_{\chi_k}$ identically at every site (zero backward environment sweep needed).
  3. **Exact CPTP trace-norm contractivity:** Every site's left-to-right transfer channel $\Phi_k(X) = A_{k,0}^T X A_{k,0} + A_{k,1}^T X A_{k,1}$ is completely positive and trace-preserving ($A_{k,0} A_{k,0}^T + A_{k,1} A_{k,1}^T = I$), so decomposing any symmetric matrix $X = X_+ - X_-$ ($X_\pm \succeq 0$) gives $\|\Phi_k(X)\|_1 \le \operatorname{Tr}(\Phi_k(X_+)) + \operatorname{Tr}(\Phi_k(X_-)) = \operatorname{Tr}(X_+) + \operatorname{Tr}(X_-) = \|X\|_1$ identically.

### 2.2 2-Layer Exact Rational $SO(16)$ Plaquette Seam Circuit

Across every horizontal inter-tile seam between $a_c = (c, W-1)$ of a lower tile and $b_c = (c, 0)$ of the tile above it, we apply a two-layer period-2 brickwall circuit $U_{\mathrm{seam}} = U_{\mathrm{odd}} U_{\mathrm{even}}$ of exact rational $4$-qubit gates on $2\times 2$ seam plaquettes $P_c = (a_c, a_{c+1}, b_c, b_{c+1})$ restricted to interior columns $c \in [2, L-4]$ (`c_lo = 2, c_hi = L - 3`, leaving columns $0, 1, L-2, L-1$ untouched so vertical inter-tile boundaries factor strictly as product states and taper columns sit outside every gate):

- Layer 0 (`P0`): $U_1 = (I_{16} + S_1)^{-1}(I_{16} - S_1) \in SO(16, \mathbb{Q})$ on even plaquettes $P_{2m}$ ($2 \le 2m \le L-4$).
- Layer 1 (`P1`): $U_2 = (I_{16} + S_2)^{-1}(I_{16} - S_2) \in SO(16, \mathbb{Q})$ on odd plaquettes $P_{2m+1}$ ($3 \le 2m+1 \le L-4$).

`cayley_exact` solves $(I_{16} + S_k) U_k = I_{16} - S_k$ via exact integer Bareiss elimination + `Fraction` back-substitution and explicitly checks $U_k U_k^T = I_{16}$ in exact `Fraction` arithmetic. Because $W = 6 \ge 3$, top and bottom seams of each strip are separated by 4 interior rows, so every bond's backward causal cone touches at most one seam ($\le 6$ sites on the lower strip and $\le 6$ sites on the upper strip, $\le 12$ qubits total). By the Rayleigh–Ritz variational principle on $|\Psi_M\rangle = U_{\mathrm{tw}} U_{\mathrm{seam}} |\psi\rangle^{\otimes (M^2 / WL)}$ (which has exact norm $1$ for every $p \ge 1$):

$$\frac{E_0(M)}{M^2} \le \frac{\langle \Psi_M | H_M | \Psi_M \rangle}{M^2} = \frac{E_{\mathrm{tile}}}{W L} \qquad (\forall M = 3 p W L,\ p \ge 1) \implies e_0 \le \frac{E_{\mathrm{tile}}}{W L}.$$

### 2.3 Rigorous Floating-Point Error Accounting and Period-2 Bulk Envelope

- **Exact 60-bit fixed-point Householder reconstruction (`householder_decode_exact_fixed`):** Reconstructs $\hat{W}_k$ in `int64` three-limb fixed-point arithmetic ($2^{-60}$ units) with proved Frobenius bound $\|\hat{W}_k - W_k\|_F \le \varepsilon_k \approx 6.84 \times 10^{-15}$, giving CPTP diamond-norm perturbation $\|\Phi_{W_k} - \Phi_{\hat{W}_k}\|_\diamond \le (2 + \varepsilon_k)\varepsilon_k$.
- **Meet-in-the-middle RDMs & Higham Theorem 3.5 bounds:** Forward and backward open-site objects carry explicit trace-norm / diamond-norm error bounds using Higham Theorem 3.5 ($\gamma_n = nu/(1-nu)$), splitting $\le 6$-site single-strip windows at the midpoint ($\le 3$ sites forward, $\le 3$ sites backward).
- **Period-2 bulk anchor (`K = 80`):** Sweeping columns $0 \dots 80$ yields anchor $\bar{\rho} = \hat{\rho}_{80}$ ($\varepsilon_{80} \approx 1.95 \times 10^{-9}$) with one-column exact-tensor fixed-point residual $\|\Phi_{\mathrm{col}}(\bar{\rho}) - \bar{\rho}\|_1 \le \delta \approx 4.18 \times 10^{-13}$. By exact CPTP contractivity $\|\Phi_{\mathrm{col}}\|_{1\to 1} \le 1$, $\|\rho_c - \bar{\rho}\|_1 \le \varepsilon_{80} + (c - 80)\delta$ holds unconditionally for all $c > 80$ without any spectral-gap assumption. Explicit boundary columns, bilinearly-linearised transient columns, and even/odd bulk reference columns ($N_B = 5909$ columns) are summed in exact `Fraction` arithmetic (`sqrt(3)/2` bracketed to $10^{-39}$), certifying $e_0 \le -0.5433240104 < -0.54332$ (total error budget $1.53 \times 10^{-8}$).

---

## Reproducing the combined check

Run `python3.12 -I -B run.py` with the pinned project dependencies. The output encloses the energy with exact rational endpoints.

The exact two-hexagon Gram cap is 0.05789. The trial cap 0.05785 failed the positive-definiteness check. The existing Householder strip was reused, with outward rounding at fifteen decimal places.

Official compute-01 job 990 produced these exact outward-rounded endpoints in 333 seconds.
