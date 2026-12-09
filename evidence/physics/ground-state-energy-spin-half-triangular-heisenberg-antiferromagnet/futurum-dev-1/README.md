# A lower bound for the triangular-lattice Heisenberg antiferromagnet

For spin $1/2$, $J=1$, and each unoriented nearest-neighbour bond counted once, the thermodynamic ground-state energy per site satisfies

$$
-0.574371 \ \leq\ e_0\ \leq\ -3/8 .
$$

The lower endpoint improves on the supplied comparison value of −0.574742 by exactly **0.000371 per site**. The proof uses one 19-site Hermitian operator with two-, four- and six-spin terms. The standalone verifier prints the interval only after checking 54 positive-definite integer matrices. The largest has order 4,209.

## Reproduce

Run `python -B run.py` with Python 3.12 and NumPy 2.2.6. NumPy is the sole third-party dependency. The verifier sets the numerical thread counts before importing NumPy. It reads no auxiliary data, makes no temporary files, and writes progress, elapsed time and peak RSS to stderr. Its stdout is the contents of `claim.json`. A failed check raises an exception. The compressed literal in `run.py` holds the entire operator and the proposed basis selections. Decompression and JSON decoding use the standard library. The basis selections need no independent trust.

The submitted file ran by itself in an otherwise empty, read-only directory, with Python 3.12.8 in isolated mode, NumPy 2.5.5, and Apple Accelerate on macOS/arm64. A single-threaded replay exited with status zero in **56.61 seconds wall time**, with **1151.9 MiB peak RSS**. Its stdout agreed byte for byte with `claim.json`. In the Docker sandbox of `tools/physics_run.sh` (python:3.12-slim on linux/aarch64, NumPy 2.2.6 with OpenBLAS, one CPU, 2 GB, no network, only `run.py` present) the same file exited with status zero after **82 seconds** with **503 MiB peak RSS**, and the claim comparison reported `certified`. The smallest exact block margin there was 1,904,943 grid units (1,905,959 with Accelerate), so the outcome does not hinge on the BLAS.

```text
verified 54 blocks, 524288 dimensions, 56.55s, peak RSS 1151.9 MiB
{"interval": ["-0.574371", "-3/8"]}
```

The smallest exact block margin was 1,905,959 grid units. The verifier used the 46-bit witness for one block and the 40-bit witness for the other 53. The internal rational shift was −925089247/1610612736.

## Operator and lattice normalization

The triangular lattice has axial coordinates and positive bond directions $(1,0),(0,1),(1,-1)$. The patch consists of the 19 points with $\max(|x|,|y|,|x+y|)\le2$, numbered from zero in lexicographic order. Let $U_{ij}$ exchange two tensor factors. The bond operator is $B_{ij}=\mathbf S_i\cdot\mathbf S_j=U_{ij}/2-I/4$, since the swap has eigenvalues $+1,-1$ on the triplet and singlet, where the bond has eigenvalues $1/4,-3/4$.

Each `[edges, numerator]` entry in the decoded `PAYLOAD` gives a coefficient equal to its numerator divided by $2^{26}$, multiplying the **mean of the distinct images** under the 12 patch symmetries. One edge denotes $B_{ij}$. Two or three edges denote the product of the indicated disjoint swaps. There are 20 one-edge orbits, 176 two-edge orbits and 43 three-edge orbits. This convention, the site order, and the embedded integers specify $h$.

`exact_geometry` constructs $R(x,y)=(-y,x+y)$ and $F(x,y)=(y,x)$. It checks the 12 distinct permutations and their multiplication table in the order $R^jF^b$. `operator` checks the sites and disjointness of each word, expands each orbit, and checks invariance of the coefficient dictionary under all 12 permutations. Each word is an involution since its transpositions are disjoint. The real coefficients therefore give a Hermitian operator. Site permutations commute with applying the same spin rotation to every site, and hence with the collective raising and lowering operators.

For the translate check, `operator` converts each $B_{ij}$ to $U_{ij}/2-I/4$, retaining the identity coefficient. It then expands every swap in every resulting word as $2B_{ij}+I/2$. `key_of` subtracts the lexicographically smallest endpoint and canonically orders the endpoints and the edges. This key identifies exactly the translates of a nonempty pattern, preserving its orientation. The program verifies with rational arithmetic that only the three one-edge nearest-neighbour classes survive, each with coefficient 1. The empty pattern has coefficient zero. This coefficient-wise identity holds regardless of linear dependence among spin monomials.

On every sufficiently large periodic $L\times L$ torus (for example $L\ge9$), the patch embeds. Summing a monomial over all torus translations gives the same operator for every representative of its translation class, by relabelling the summation index. The empty monomial contributes $L^2 I$ times its coefficient. Consequently $\sum_t h_{C+t}=H_L$ exactly. If $h\ge aI$, embedding each translate with identities on the remaining sites gives $H_L\ge L^2aI$. Dividing by $L^2$ and passing to the limit gives the lower bound, also valid for the liminf.

For the upper bound, take $L$ divisible by three, color each site by $(x-y)\bmod 3$, and assign the colors coplanar unit Bloch vectors separated by $120^\circ$. In the tensor product of the corresponding single-spin states, each nearest-neighbour bond has expectation $(1/4)\cos(120^\circ)=-1/8$. There are $3L^2$ bonds, so the variational principle gives $E_0(L)/L^2\le-3/8$ on this subsequence. The thermodynamic limit obeys the same inequality.

## Covering the spin space

Let $n=19$ and let $V_k$ be the span of the masks of $k$ down spins in the usual orthonormal basis. Write $E=S^+$, which removes one down spin in every possible way, and $F_s=E^*=S^-$. On $V_k$, $[E,F_s]=(n-2k)I$, so $\|F_s v\|^2=\|Ev\|^2+(n-2k)\|v\|^2$. For $1\le k\le9$ this makes $F_s$ on $V_{k-1}$ injective, and hence $E:V_k\to V_{k-1}$ is onto. With $V_{-1}=0$, the highest-weight space $K_k=\ker(E|_{V_k})$ has dimension $\binom nk-\binom n{k-1}$, taking the second binomial coefficient to be zero at $k=0$.

For $v\in K_k$, commuting $E$ through the lowering operators gives

$$
E F_s^t v=t(n-2k-t+1)F_s^{t-1}v .
$$

This recurrence follows by induction using the commutator on $V_{k+t-1}$. Taking inner products gives $n-2k+1$ nonzero levels for nonzero $v$. Orthogonal highest vectors in the same $K_k$ have orthogonal descendants at each level by adjointness and the recurrence. Descendants from different highest weights are also orthogonal. At equal magnetization, move the longer string of lowering operators across the inner product, where one raising operator annihilates the other highest vector. Different magnetizations are already orthogonal. The program sums dimensions with the ladder lengths, obtaining $2^{19}$. Since $h$ commutes with $E,F_s$, eigenbases on the $K_k$ generate eigenvectors with the same eigenvalues on the full space.

### Exact spin projector

For $0\le k\le9$, `johnson` constructs a distance kernel. For $k$-subsets $A,B$, let $d=|A\setminus B|$ and put

$$
\ell=\operatorname{lcm}_{0\le d\le k}\binom{n-k}{d},\qquad
f_d=(-1)^d\ell/\binom{n-k}{d},\qquad
\alpha=\frac{n-2k+1}{(n-k+1)\ell},\qquad P_{AB}=\alpha f_d .
$$

Symmetry of the distance makes $P$ self-adjoint. For a $(k-1)$-mask $T$ and a $k$-mask $B$, put $j=|T\setminus B|$. Extending $T$ gives $j+1$ masks at distance $j$ from $B$ and $n-k-j$ at distance $j+1$. The program checks $(j+1)f_j+(n-k-j)f_{j+1}=0$ for all relevant $j$, proving $EP=0$.

For each $d$, the checker also evaluates $(P^2)_{AB}$ by counting intermediate masks with prescribed occupancies of $A\cap B,A\setminus B,B\setminus A,(A\cup B)^c$. Their sizes are $k-d,d,d,n-k-d$, so the count is a product of four binomial coefficients. It checks $P^2=P$ at every distance and checks $\mathrm{tr}(P)=\dim K_k$. Thus $P$ is the orthogonal projector onto $K_k$. Its distance kernel commutes with all site permutations, including the words of $h$.

### Exact spatial projectors and block dimensions

`group_algebra` computes in the integral group ring of the 12 permutations, with involution $g^*=g^{-1}$. Its six primary elements $q$ have projector $Q=q/12$. For the four one-dimensional rows the coefficient of $R^jF^b$ is either $1$ or $(-1)^j$, multiplied by the chosen reflection sign raised to $b$. For each of the other two primary rows it is $2\cos(2\pi m j/6)$, $m=1,2$, independent of $b$. These are small integers listed in the code. For each such row it forms $T=(R-R^{-1})q$ and $q'=TT^*/36$. It checks the coefficients of $q'$ are integers and $T^*T=36q$. Thus $T/\sqrt{432}$ is an isometry from the range of $q/12$ onto the range of $q'/12$. It commutes with $h$ and $P$, transferring positivity to the second row. The checker verifies for **all eight** elements $e$ that $e=e^*$ and $e^2=12e$, that they are pairwise orthogonal, and that their sum is $12I$. These group identities hold in the mask representation.

The trace of a permutation $g$ on $V_k$ counts invariant $k$-subsets. `fixed_counts` takes the coefficient of $z^k$ in $\prod_c(1+z^{|c|})$ over the disjoint cycles of $g$. Since $E$ is equivariant and onto, the character on $K_k$ is the difference of the characters on $V_k$ and $V_{k-1}$. `ranks` evaluates $\mathrm{tr}(q|_{K_k})/12$ this way and checks integrality and the sum of dimensions. The two middle columns in the table each have a second equivalent row.

| Total spin | (0,+) | (0,-) | (m=1) | (m=2) | (3,+) | (3,-) |
|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 1424 | 1382 | 2796 | 2796 | 1396 | 1410 |
| 3/2 | 2135 | 2065 | 4194 | 4209 | 2080 | 2108 |
| 5/2 | 1980 | 1896 | 3876 | 3876 | 1924 | 1952 |
| 7/2 | 1337 | 1261 | 2574 | 2589 | 1276 | 1304 |
| 9/2 | 675 | 615 | 1293 | 1293 | 635 | 655 |
| 11/2 | 264 | 225 | 480 | 489 | 234 | 246 |
| 13/2 | 78 | 57 | 132 | 132 | 64 | 71 |
| 15/2 | 18 | 8 | 24 | 27 | 11 | 13 |
| 17/2 | 3 | 0 | 3 | 3 | 1 | 2 |
| 19/2 | 1 | 0 | 0 | 0 | 0 | 0 |

## What matrix is proved positive?

For the claimed decimal $a$, take $D=24\cdot2^{26}$ and $a'=\lceil Da\rceil/D$. `operator` checks that $A_0=D(h-a'I)$ has integer permutation coefficients and $a'\ge a$. For each block put $B=QP$. Commuting orthogonal projectors make $B$ an orthogonal projector. Let $s_i$ be the computational masks chosen by the supplied bits and $b_i=B|s_i\rangle$. Since $h$ commutes with $B$,

$$
J_{ij}=\langle s_i|A_0\,q\,(P/\alpha)|s_j\rangle
=\frac{12D}{\alpha}\langle b_i|(h-a'I)|b_j\rangle .
$$

The scalar is positive. If a nonzero coefficient vector gave $\sum_i c_i b_i=0$, its quadratic form with $J$ would be zero. Proving $J>0$ therefore proves independence. `assemble` checks that the number of selected masks equals the exact trace rank. Hence the selected vectors span the entire range of $QP$, on which $h-a'I$ is positive definite. This argument establishes the basis and positivity without assuming the pivot search was correct.

`orbit_data` finds the least mask in each spatial orbit. For $z=gr$, with $r$ the representative, `group_algebra` checks $qg=u q+v qR$ in the group ring, with $u,v$ signed units or zero. Thus $q|z\rangle=u q|r\rangle+v q|Rr\rangle$ for the stored choice of $g$, even if $r$ has a stabilizer. To evaluate a row of $J$, apply the disjoint-swap words of $A_0$ to its seed. They equal their own inverses. `folded_rows` accumulates their coefficients on the representative pool using this relation and $q=q^*$. `assemble` multiplies the folded row by the tabulated kernel $\sum_g q_g f_{|p\setminus g s_j|}$ at pool mask $p$. This is the matrix of $q(P/\alpha)$ because the distance kernel commutes with every permutation. It verifies integer symmetry of $J$.

## Exact verification of the witness

For each block choose $s=\mathrm{bitlength}(\max|J_{ij}|)+3$ and put $A=2^{-s}J$. `cholesky_proposal` forms a tiled approximate Cholesky factor of $A-\delta I$. `positive` multiplies the proposal by $2^p$ and rounds to an integer matrix $Z$, checking finiteness and range. The default is $p=40$, $\delta=2^{-30}$, with two smaller-shift alternatives at $p=46$. Acceptance depends solely on the following exact inequality.

Set $G=58$ and $R_*=2^G(A-2^{-2p}ZZ^T)$. For a pair of row tiles, `verify_factor` computes

$$
H_{ij}=\lfloor 2^{G-s}J_{ij}\rfloor-
\sum_{\nu=1}^m\lfloor t_{\nu,ij}\rfloor ,
$$

where $\sum_\nu t_{\nu,ij}=2^{G-2p}(ZZ^T)_{ij}$. Each term is the corresponding integer limb product multiplied by a dyadic power. For two radix-$2^{20}$ limbs the three terms use the low product, the high product and the cross product obtained by subtracting both from the product of the limb sums. For three radix-$2^{16}$ limbs it uses all nine ordered products. Transposition preserves the sum of floors, so $H$ is symmetric. Entrywise, $|R_*-H|<m+1$ by the floor inequalities. For block order $r$ the program checks

$$
\min_i\big(2H_{ii}-\sum_j|H_{ij}|-r(m+1)\big)>0 .
$$

Consequently every Gershgorin lower endpoint of $R_*$ is positive. Thus $A-2^{-2p}ZZ^T>0$. Adding a positive semidefinite Gram matrix proves $A>0$ and $J>0$. Combining the checked blocks, their equivalent partners and all spin descendants proves $h\ge a'I\ge aI$.

### Arithmetic and storage

- Geometry, group-ring identities, characters, projector recurrences, trace, rational coefficients, shifts of scalar bounds, and final comparisons use unbounded Python integers or `Fraction`. The checker verifies the floating format has binary64 significand width and that signed 64-bit arrays have eight-byte entries.
- The mask code checks $n=19<30$. All site bits are below $2^{19}$. Products bounding the bin indices are checked below $2^{31}$. Before conversion to binary64, `operator` checks twice the total absolute integer weight is strictly below $2^{53}$. This bounds the absolute sum of all folded contributions for a seed, including both output slots. Bin additions and the absolute row sums are exact.
- Kernel entries and partial sums have absolute bound $\sum_g |q_g|\max_d |f_d|<2^{31}$, checked in `assemble`. This bound times the maximum absolute row sum of the folded operator is checked strictly below $2^{53}$. It bounds every product and partial sum of the binary64 integer dots that assemble $J$, regardless of accumulation order or fusion of multiply and add. Casting the results to signed 64-bit integers is exact.
- `witness_limbs` splits the rounded integer $Z$ by masks and arithmetic shifts, checking carry and limb-sum ranges. For each tile pair, `verify_factor` checks $d\max|u|\max|v|<2^{53}$ for the dot length $d$ over all limbs involved, including the sums used in the three-product formula. It omits a trailing strip of products only after checking that the left-hand factor is zero there. Ordinary binary64 dot products then have exact integer products and exact partial sums in every accumulation order. The two integer subtractions forming the cross product are bounded by $3\cdot2^{53}<2^{63}$. This uses binary64 arithmetic for binary64 matrix products as provided by the specified NumPy/OpenBLAS environment.
- `scaled_floor` checks shift counts and shifted magnitudes before left shifts. Signed right shifts implement floor division. `verify_factor` checks absolute operand bounds before each signed residual subtraction. Before taking absolute values and accumulating each tile into int64 row or column sums, it checks that the tile width times the largest absolute entry is below $2^{63}$. Cross-tile totals and final margins use Python integers. All checks use the actual matrices. The only inexact linear algebra is the proposal, which can be replaced by any integer $Z$ satisfying the same checks.
- The checker builds one congruence at a time. It folds word actions before applying the projector, proposes the factor in one additional dense buffer, and regenerates limbs by tiles. It stores neither full spin projectors nor a dense full-sector Hamiltonian. Peak RSS is reported with `resource.getrusage`.

## Independent audits

The following offline audits used the submitted orbit numerators. Only the positive proof above is needed to reproduce the headline result.

**Translation on a finite torus.** An independent implementation enumerated the 12 isometries from the possible images of two adjacent unit directions. For each word it enumerated all 25 translates on the 5×5 torus. It compared the resulting integer permutation dictionary, including its scalar, with the dictionary of the 75 direct bonds. It also compared the explicit two-down matrices with the direct diagonal and spin-flip action of the bonds. The dictionary test applies to the whole torus Hilbert space.

```text
L=5, translations=25, bonds=75, surviving permutation words=76, two-down matrix=(300, 300), max integer residual=0
```

**Independent eigenvalue estimate.** An independently assembled real matrix on all 92,378 nine-down masks used the same geometric frame enumeration and direct swap actions, with no spin or spatial projection. Random-start Lanczos in SciPy gave the following output. The residual is the Euclidean norm of $Hv-\lambda v$ for a unit vector. This numerical estimate lies about $2.33\times10^{-7}$ above the certified endpoint.

```text
shape (92378, 92378) nnz 50604128 assembly seconds 29.15920687498874
unreduced random-start Lanczos -0.5743707665770146 residual 7.33367387065252e-11 seconds 112.76992674999929
```

**Integer assembly and residual.** For each of three different blocks we sampled 20 matrix entries and summed the uncompressed permutation action and all 12 group images directly with Python integers. Every entry agreed with the folded assembly. On the 71-dimensional block we also formed the entire exact residual over the common denominator $2^{80}$ using Python integer dot products and compared its Gershgorin margin with the tiled lower estimate. Both margins below are in units of $2^{-58}$ for the scaled matrix.

```text
unfolded entries 3 (3, -1) 71 20/20 exactly equal
pure Python dyadic Gershgorin floor, verifier lower margin 267609733 267609451
unfolded entries 7 (1, 0) 3876 20/20 exactly equal
unfolded entries 9 (0, 1) 1424 20/20 exactly equal
```

**Rejection tests.** We changed the first orbit numerator by one, raised the claimed endpoint, and perturbed the first diagonal of every proposed integer witness by $2^{p-17}$. These were three separate runs.

```text
coefficient numerator +1 REJECTED ValueError translate identity
endpoint -0.574370 REJECTED ArithmeticError Cholesky failed
corrupt witness first diagonal REJECTED ArithmeticError nonpositive exact residual margin -7002107548793
```

To distinguish failure of a witness search from an actual negative direction, a separate audit formed the order-1,337 congruence at the internal shift $\lfloor D(-0.574370)\rfloor/D$. It rounded the lowest numerical eigenvector times $2^{26}$ to an integer vector and evaluated the quadratic form entirely with Python integers.

```text
rank 1337 shift -154181273/268435456 max |z| 9476044 exact z.T J z -6512490497976582708668
```

The negative sign shows that this particular $h$ has a cluster eigenvalue below −0.574370. Further improvement past that value requires changing the operator. This diagnostic concerns the cluster minimum; the thermodynamic upper endpoint comes from the product state.

## Comparison and scope

The following benchmarks and their status are as supplied for this problem. The comparison is in the same $J=1$ energy-per-site convention. The checker establishes only the new lower bound in the final row.

| Source or status | Lower endpoint |
|---|---:|
| Published 21-site triangle, uniform NN weights | −0.64135 |
| Other unreviewed site claim | −0.610419 |
| Other unreviewed site claim | −0.59587 |
| Other unreviewed site claim | −0.593674 |
| Other unreviewed site claim | −0.58987 |
| Other unreviewed site claim | −0.584397 |
| Other unreviewed site claim | −0.58176 |
| Other unreviewed site claim (six placements of a 16-site multi-spin operator inside the same 19-site hexagon) | −0.574742 |
| This certificate, 19 sites | -0.574371 |

The interval leaves the exact ground-state energy and the existence of magnetic order open. The calculation proves an attained lower bound for one choice of coefficients. Optimality over this operator family, over all operators on 19 sites, or over larger patches remains open.

## Robustness of the floating-point proposal

The tightest block is total spin 7/2, row (0,+), order 1,337: it contains the lowest eigenvector of $h$. For it the scaled matrix $A$ has smallest eigenvalue about $4.9\times10^{-11}=2^{-34.3}$ (binary64 `eigvalsh`, a diagnostic only). The first proposal (shift $2^{-30}$) therefore fails and the second (shift $2^{-37}$, 46-bit witness) succeeds; the factorization keeps succeeding for every shift down to $2^{-35}$, while the rounding error of a Cholesky factorization of this order is near $10^{-14}$. The exact margin left after the integer residual check is 90% of the inserted shift on both platforms tried. If a different BLAS ever produced an unusable proposal the program would raise an exception; it cannot print a wrong interval.

## Reviewer's independent audit (Claude Code)

A second program, written separately from `run.py` and from the audits above (own D6 action, own translation-class canonical form, mean over the 12 group elements instead of over distinct images, direct bit-swap action without any spin or spatial projection), read only the 239 embedded orbit numerators. It re-verified the translate identity in `Fraction` arithmetic at the level of swap-product patterns (three nearest-neighbour classes with sum 1, every other class with sum 0), and ran a plain Lanczos iteration on all 92,378 masks with nine up spins.

```text
distinct term images: 2535
translate identity OK; classes: 747
9 1480 -0.5743707665770171
9 1500 -0.5743707665770174
lambda_min (Sz sector with 9 up) ~ -0.5743707665770174  claim a = -0.574371  gap = 2.3342298260953243e-07
```

The Lanczos value is an upper estimate of $\lambda_{\min}(h)$ that decreases monotonically to it; it stays above the certified endpoint and agrees with the SciPy value quoted above.

## Prior work

- P. W. Anderson, Phys. Rev. 83, 1260 (1951): the cluster-decomposition lower bound.
- C. K. Majumdar and B. S. Shastry (1976) and P. M. van den Broek, Phys. Lett. A 81, 185 (1981): early lower bounds for the triangular lattice from hexagon and triangle decompositions with optimized bond weights.
- The problem statement's own value −0.64135 (21-site triangle, uniform nearest-neighbour weights) is the best bound listed there.
- I. Kull, N. Schuch, B. Dive and M. Navascués, arXiv:2212.03014: relaxations over locally translation-invariant reduced states. The present certificate is a feasible point of the dual of that relaxation for the 19-site hexagon, restricted to the SU(2)-invariant, D6-symmetric operators spanned by products of at most three disjoint swaps; no code or data from that work or from other submissions was used.
- The open, unreviewed claims on the site listed in the table above. The idea of adding multi-spin terms that cancel under translation is shared with the last of them; coefficients, basis construction and the positivity certificate here were produced independently.

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
