# A two-hexagon certificate for the triangular Heisenberg antiferromagnet

For spin $1/2$, nearest-neighbour coupling $J=1$, and each bond counted once, the thermodynamic ground-state energy per site satisfies

$$
\boxed{-0.57298\ \le e_0\ \le -3/8}.
$$

The lower endpoint improves our earlier 19-site bound by **0.001391 per site**. The local operator now acts on two overlapping 19-site hexagons with a 24-site union. The proof keeps the full Hamiltonian on each hexagon for the first positivity test and uses only its verified low-rank correction for the overlap test.

## Reproduction and certified numbers

Run `python -I -B run.py` with Python 3.12 and NumPy 2.2.6. The verifier sets numerical thread counts before importing NumPy. All coefficients, proposed basis selections and numerical spectral guides are embedded. It opens no data files, uses no temporary storage and writes only progress to stderr and the final JSON to stdout. It raises on a failed check. The complete stdout is

```json
{"interval": ["-0.57298", "-3/8"]}
```

| Verified quantity | Result |
|---|---:|
| Local blocks / largest order | 54 / 4,209 |
| Local spin-space dimension covered | 524,288 |
| Primary wave columns / occupied primary blocks | 219 / 25 |
| Local columns at 7, 8, 9 down spins | 86, 215, 329 |
| Middle-sector dimension of the union | 2,704,156 |
| Concatenated Gram columns | 17,804 |
| Final Gram blocks | Four of order 2,242 and four of order 2,209 |
| Minimum exact local residual margin | 1,231,315 grid units |
| Minimum exact overlap residual margin | 218,701,956 grid units |

The cutoff is $b=-18253611/33554432$. The dyadic Gram cap is $c=1043303889676649/18014398509481984$. The squared frame-error allowance is $\epsilon^2=15196181/4503599627370496$. The verified upper bound on the true overlap Gram maximum is

$$
 \mu=70048742597231484425329/1208925819614629174706176
       \simeq 0.05794296181015.
$$

Thus $b-\mu/2=-1385360033761487274202225/2417851639229258349412352\simeq-0.572971480667$, above the submitted decimal by more than $0.0000085$. Acceptance compares the exact fractions.

An isolated, read-only directory contained just the submitted `run.py`. Running it there with the supplied single-thread wrapper, Python 3.12.8, NumPy 2.5.5 and Apple Accelerate on macOS/arm64 took **100.53 seconds wall time**, with **1,342.6 MiB peak RSS**. The verifier reported 100.43 seconds, exited zero, and stdout matched `claim.json` byte for byte. A separate replay took 96.40 seconds wall time and 1,379.3 MiB. In the Docker sandbox of `tools/physics_run.sh` (python:3.12-slim on linux/aarch64, NumPy 2.2.6 with OpenBLAS, one CPU, 2 GB, no network, only `run.py` present) the same file exited with status zero after **146 seconds**, and the claim comparison reported `certified`. A second container run with identical limits, with stderr kept, reported 151.34 seconds and **759.6 MiB peak RSS**; its smallest exact local and overlap margins were 1,230,966 and 218,701,956 grid units, so the outcome does not hinge on the BLAS.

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

We need an upper bound on the singular norm of this concatenation. `round_wave` constructs a nearby dyadic frame $Y$ on grid $2^{-28}$. A scalar amplitude before rounding has the form $z/(2^p\sqrt L)$ with $L$ a positive rational. For $h=1+\mathrm{bitlength}(\max|z|)$ the integer multiplier is the exact floor of $2^{28-p+h}/\sqrt L$, found by integer square root of a rational floor. Discarding the low $h$ product bits loses less than one unit, and replacing the multiplier loses at most $\max|z|/2^h$. The error is strictly less than two grid units per entry. Here $Y$ also denotes the embedding with the exterior identity. For $n_k$ masks and $m_k$ columns the Frobenius bound and the direct sum over the exterior give

$$
 \|[X,RX]-[Y,RY]\|^2\le\epsilon^2=8\max_k(n_k m_k)\,2^{-56}.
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

## Independent audits

**Direct 24-site overlap.** An offline matrix-vector implementation numbered the 24 sites explicitly and listed all 2,704,156 twelve-down masks. It applied each embedded local frame, permuted whole masks by the central half-turn, and applied the transpose frame. It used the two copy-exchange signs with 8,902 columns each, with neither axis-reflection nor bit-reversal reduction. Lanczos gave the following top eigenvalues and Euclidean residuals for unit vectors.

| Frame | Exchange sign | Top eigenvalue | Residual |
|---|---:|---:|---:|
| Unrounded physical frame, from integer numerators and their square-root normalizers | + | 0.057889829197715 | 4.19e-12 |
| Same | − | 0.057867674944419 | 2.14e-12 |
| Dyadic frame used in the Gram checks | + | 0.057889647919049 | 4.19e-12 |
| Same | − | 0.057867496232124 | 2.14e-12 |

The numerical bound for the actual unrounded frame is $b-0.057889829197715/2\simeq-0.5729449143604$. The independently indexed dyadic maximum agrees to $7\times10^{-17}$ with diagonalization by Lanczos of the largest sector of the verifier's four order-4,451 matrices. Their four tops, in order $(t,\mathrm{exchange})=(+,+),(+,-),(-,+),(-,-)$, were 0.05788964791904844, 0.05676118730628214, 0.05698420048890962 and 0.05786749623212432. Each is below the dyadic cap.

For comparison, generalized local diagonalization with unpadded, ideal spectral clipping at the same coefficients and cutoff gave a numerical maximum of 0.057845536056719 and a lower estimate of −0.5729227680284. The difference includes the deliberate padding in the constructed waves. These finite-operator estimates quantify the safety gap. The program's integer witnesses give the theorem.

**Direct local entries.** On the 3,876-dimensional $k=7$, $m=1$ primary row, a separate implementation evaluated the projector sum over all selected seeds and all 12 explicitly transformed images. It enumerated all seven-subsets of three chosen nine-down masks, used the rotated wave and its partner, and compared the exact squared amplitudes with the grid entries. This checks rotation direction, both partner signs, and divided-power normalization in the actual saved audit frames.

```text
direct projector, rotation, divided-power and partner entries 6 of 6 within two grid units
maximum observed error 0.9238656694360543 grid units
```

**Small-torus check.** A separate code constructed the 12 spatial frames from adjacent lattice directions, enumerated both placements in all 25 translates of a 5×5 torus, and compared the integer permutation dictionary with the direct 75 bonds. It also computed the explicit matrices on the two-down masks using the independent diagonal and spin-flip formula for each bond.

```text
5x5 torus, 50 half-weight placements, 75 bonds, 76 surviving words, (300, 300) matrix, max integer residual 0
```

**Rejection and robustness tests.** Three separate changes to the submitted verifier each exited nonzero and produced empty stdout.

| Mutation | Last exception |
|---|---|
| Increase the first orbit numerator by one | `ValueError: translate identity` |
| Multiply the first proposed wave-coefficient column by 0.99 and round again | `ArithmeticError: Cholesky failed` |
| Raise the claimed endpoint from −0.57298 to −0.572965 | `ValueError: claimed endpoint exceeds verified bound` |

Changing the proposal RNG seed from 591203 to 811447 gave another complete successful verification, with byte-identical stdout and minimum exact local and Gram margins of 1,227,986 and 218,640,762 respectively.

**Supervisor's independent checks.** Three further programs were written separately from the verifier, with their own lattice indexing and their own expansion of the embedded orbit data. They are floating-point consistency checks and are not part of the proof.

- *Translate identity and operator.* A separate expansion of the 239 orbits gave 2,535 words for $h$, confirmed that the half-turn image of $h_A$ equals its $(1,0)$ translate, and confirmed with fractions that the class sums of $g$ are 1 for the three nearest-neighbour classes and 0 for the other 793 classes.
- *Local inequality.* With the dyadic frames $Y$ produced by `local`, Lanczos (200 steps) on the full 19-spin sectors with 9, 8 and 7 down spins gave lowest Ritz values of $h-bI+YY^T$ equal to $+1.995\times10^{-5}$, $+1.952\times10^{-5}$ and $+1.989\times10^{-5}$ (the padding), against $-3.177\times10^{-2}$, $-3.178\times10^{-2}$ and $-3.146\times10^{-2}$ for $h-bI$ alone.
- *Overlap maximum.* With $X=Y\otimes I$ built directly on all 2,704,156 twelve-down masks of an independently numbered 24-site union, with no symmetry reduction, Lanczos on $XX^T+RXX^TR$ gave the top value 0.0578896477 after 80 steps, below the cap 0.057915 and in agreement with the table above. The corresponding estimate is $b-0.0578896477/2\simeq-0.5729448$.
- *Direct 24-site operator.* Lanczos on $g$ itself (4,136 swap words, twelve-down sector) gave the Ritz value $-0.571856$ after 110 steps, still decreasing by about $4\times10^{-5}$ per ten steps. It is an upper estimate of $\lambda_{\min}(g)$ and is consistent with the certified bound.

## Prior work and scope

The supplied published baseline is −0.64135. This result supersedes our own earlier bound −0.574371 in `futurum-dev-1`, a 19-site certificate under the same author handle. The exact gain is $-0.57298-(-0.574371)=0.001391$.

Other open pull requests on this problem (claim values only) list -0.610419, -0.59587, -0.58987, -0.584397, -0.58176, -0.579761, -0.574742.

The certificate exhibits one feasible choice of local coefficients and proves a bound in the thermodynamic limit. The exact energy, optimality within this operator family, and the existence of magnetic order remain open.

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
