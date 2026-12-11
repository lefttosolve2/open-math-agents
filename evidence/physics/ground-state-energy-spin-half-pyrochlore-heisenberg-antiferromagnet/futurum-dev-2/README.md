# A certified crown bound for the pyrochlore antiferromagnet

For the nearest-neighbour spin-½ Heisenberg antiferromagnet on the pyrochlore lattice, with coupling one and each bond counted once, the thermodynamic ground-state energy per site obeys

$$
\boxed{-0.537390\ \le e_0\le -3/8}
$$

The lower endpoint improves the best lower end among the other open pull requests on this problem (claim values only), -0.539443, by **0.002053 per site**. An intermediate certificate from the same verifier with a smaller six-spin family gave −0.5380; the present operator improves it by 0.000610 per site. It also improves the published proved bound -0.549832 and the checker-accepted bound -0.5415476 quoted in the problem brief. The upper endpoint follows from an explicit product of singlets. The exact value of the energy and the optimal choice of crown coefficients are open.

Run `python -I -B run.py` with Python 3.12 and NumPy. All operator data are literal integers in the script. It writes progress to stderr and one JSON line to stdout. It opens no data files. `claim.json` contains that same line.

## The local operator and the infinite lattice

Use cubic integer coordinates. The translation lattice is $F=\{(2x,2y,2z): x+y+z\text{ even}\}$. The pyrochlore sites are its four cosets with representatives $(0,0,0),(0,1,1),(1,0,1),(1,1,0)$. Squared distance two defines nearest neighbours. The six offsets which are permutations of $(1,0,-1)$ give the hexagon about $(0,0,2)$. For each hexagon edge, add its two common neighbours. The script checks that they complete a tetrahedron and that the union consists of 18 lattice sites.

Let $P_{ij}$ swap two spin factors. The singlet and triplet eigenvalues give $\mathbf S_i\cdot\mathbf S_j=P_{ij}/2-I/4$. The data specify the following Hermitian operator, already normalized in energy-per-site units,

$$
 h=-\tfrac34 I+\sum_{(w,n)\in\mathrm{DATA}}
 \frac{n}{2^{24}|O(w)|}\sum_{v\in O(w)}P_v .
$$

Here $O(w)$ is the set of distinct images under the 12 crown symmetries and $P_v$ is the product of the swaps in $v$. The script checks that the endpoints in each word are disjoint and each orbit is listed once. It also compares the coefficients of the expanded operator with their images under every crown symmetry. Every swap commutes with uniform spin rotations and with the global bit flip. The swap tables explicitly check preservation of the number of set bits and compatibility with complementation. Spatial site permutations commute with the bit flip as well.

The verifier takes each of the 48 signed permutations of three cubic coordinates and chooses a basis offset that preserves the four site cosets. The signed permutation preserves $F$, and an invertible signed permutation takes distinct cosets to distinct cosets. Thus these affine maps are lattice isometries. A word is reduced modulo $F$ by taking its lexicographically first endpoint to the unique equivalent basis site, translating every endpoint by the same vector, and sorting the edges and their endpoints. The empty word is counted once per placement. Nearest-neighbour classes are generated independently by enumerating squared-distance-two offsets from all four basis sites.

There are four sites per primitive cell and 48 placements per primitive cell. Consequently the lattice identity needed for this normalization is

$$
  H=\frac1{12}\sum_{t\in F}\sum_{g=1}^{48}h_{t+gC}.
$$

The notation on the right means the transported operator, with repeated images counted at their stated weights. The identity holds coefficient by coefficient in the finite-range interaction, including the constant per cell. Specifically, set $D=12\cdot2^{24}$. For the sum of the 48 copies of $Dh$ the dictionary must have coefficient $6D$ on each of the 12 nearest-neighbour swap classes and $-36D$ on the empty word. All other entries must vanish. These are exactly the coefficients of $12D H$ per primitive cell. The verifier requires equality of the complete dictionaries. In particular it checks the cancellation of each higher-order word after actual affine placements and FCC translations.

## From a finite matrix inequality to the endpoint

The verifier sets $a=\lceil D(-0.537390)\rceil / D=-108190897/201326592$ using rational arithmetic. Below it proves $D(h-aI)>0$. On a sufficiently large periodic union of primitive cells the finite-range words descend without identifying distinct spins in a support. The dictionary identity is then exact, including the scalar. Summing the local inequality with weight $1/12$ gives $H\ge 4aI$ per primitive cell, hence $E_0/|\Lambda|\ge a$ on those tori.

For an open finite region use all crown placements contained in the region. Outside a boundary layer of fixed width, chosen larger than the crown diameter and a primitive cell diameter, the coefficient matching is exactly the infinite-volume matching. There are $12|\Lambda|+O(|\partial_R\Lambda|)$ contained placements, since each complete primitive cell has 48 possible anchors and four sites. Only a bounded number of terms per boundary-layer site can be omitted or acquire a different coefficient. Swap words have norm one, and the sum of the absolute local coefficients is a fixed finite number. Thus the difference between the open Hamiltonian and the weighted sum of contained operators, including its scalar part, has norm $O(|\partial_R\Lambda|)$. Writing $R$ for the boundary remainder and $N$ for the number of contained placements gives $H_\Lambda \ge (1/12)\sum_{\rm contained}h-\|R\|I \ge (Na/12-\|R\|)I$, since $R\ge-\|R\|I$ and each placed $h\ge aI$, so $E_0(\Lambda)\ge Na/12-\|R\|$ without any superadditivity assumption on $E_0$. Dividing the lower estimate by $|\Lambda|$ along a van Hove sequence makes both boundary corrections vanish. Periodic boundary bonds also change the energy by at most their total norm, of this same boundary order for periodic boxes.

For the other endpoint, take the singlets joining basis sites 0 to 1 and 2 to 3 in every primitive cell. These nearest-neighbour pairs partition the sites. Each contributes $-3/4$, and spins in different singlets have zero bond expectation by factorization and the zero one-spin expectation. The energy expectation per site is $-3/8$. The pairing works on complete-cell tori and boxes. On arbitrary van Hove regions, separated partners occur only in a fixed boundary layer, giving the same limit by the variational principle. The script checks the partition of the basis, both bond lengths and the rational energy.

## Covering every spin state

An 18-spin basis mask has nine set bits in the zero-magnetization space. There are $\binom{18}{9}=48{,}620$ such masks. Each term commutes with the collective spin representation since it permutes tensor factors. In the orthogonal decomposition into integer-spin irreducibles, a commuting operator acts on each multiplicity space tensored with the identity on its spin factor. Every such spin factor has one zero-magnetization vector. Therefore positivity on the entire middle sector suffices even when an energy is degenerate between different total spins.

For spin $9-k$, the multiplicity is $m_k=\binom{18}{k}-\binom{18}{k-1}$, with the binomial at $-1$ taken as zero. This follows by subtracting consecutive magnetization dimensions, since each spin contributes one vector at every allowed magnetization. The script checks $\sum m_k=48{,}620$ and $\sum(19-2k)m_k=262{,}144=2^{18}$.

For a smaller matrix proof in the middle sector, take $G=D_6\times C_2$, generated by the spatial sixfold element $r$, a reflection $f$ and spin bit complementation. The script discovers the spatial permutations from the coordinates and checks all 144 spatial products against the stated multiplication law. Complementation is an involution commuting with every site permutation. These actions give the 24-element group table used by the verifier.

The function `row_weights` gives integer group-algebra elements $Q$. Direct multiplication checks $Q^*=Q$ and $Q^2=24Q$, so $Q/24$ is an orthogonal projector in the mask representation. For each two-dimensional spatial representation the program sets $T=(r-r^{-1})Q$ and checks $T^*T=72Q$. It forms $Q'=TT^*/72$ with exact divisibility. The check that all projectors including the partners are orthogonal and sum to the identity is in the group algebra. On the range of $Q/24$, $T/\sqrt{72\cdot24}$ is an isometry onto the partner row. It commutes with $h$ since $h$ commutes with every group action. Positivity on either row therefore transfers to its partner.

The script enumerates mask orbits and the entire small integer matrix $Q$ on each orbit. On an orbit it selects mutually orthogonal nonzero columns $v_i=Q\ell_i$ by integer Gram–Schmidt, where $\ell_i$ has at most two nonzero coordinates. It checks orthogonality and matches the number of columns to $\mathrm{tr}(Q)/24$. Mask coordinates and their identifications are checked for every orbit sharing a construction. Orbits have disjoint support. The 12 tested row orders are

```
2102 2058 1997 1953 2023 2067 1988 2032 4008 4092 4092 4008
```

The last four each have an isometric partner. The verifier checks the dimension sum with these multiplicities.

Write $A=D(h-aI)$. The integer matrix to test has entries $J_{ij}=\langle v_i,A v_j\rangle=24\langle \ell_i,A v_j\rangle$, using $Qv_j=24v_j$ and commutation. For each seed of $\ell_i$, two 9-bit lookup tables compute the image of its 18-bit mask under every disjoint swap word. The program accumulates the target amplitudes of $v_j$, including signed weights, and checks $J=J^T$ entry by entry. Strict positive definiteness of this congruence proves positivity on the full row.

## The exact positivity test

For each block divide $J$ by $2^s$, where $s$ is three plus the bit length of its largest absolute entry. A floating shifted Cholesky factor is rounded to an integer matrix $Z$ on a $2^{-p}$ grid. This step only proposes a witness. The program verifies a lower bound on the residual of the proposed positive Gram matrix,

$$
 B=2^{58}\big(2^{-s}J-2^{-2p}ZZ^T\big).
$$

At $p=40$ the witness is split in balanced radix $2^{20}$. Three integer dot products recover the high-high, low-low and cross terms, the last by subtracting the first two from the product of the limb sums. At $p=46$ the verifier uses nine products in radix $2^{16}$. Shifts and arithmetic right shifts compute the grid value or its exact floor for each term. If $K$ is the resulting integer approximation to $B$, every entry error is bounded by $m+1$ grid units for $m=3$ or $9$. On each block of order $d$ the acceptance test is

$$
 \min_i\left(2K_{ii}-\sum_j|K_{ij}|-d(m+1)\right)>0 .
$$

This places every Gershgorin lower endpoint of the true symmetric residual strictly above zero. Adding the positive semidefinite Gram proves $J>0$. Rejection raises an exception. The script uses no Python assertions.

**Arithmetic bounds.** Lattice coordinates, dictionary coefficients, rational endpoint conversion and final comparisons use Python integers or fractions. Mask manipulations stay in 18 bits. On a physical mask orbit the order is at most 24 and entries of $Q$ are bounded by 48. Its square, the first column inner products, and the initial two-seed orthogonalization therefore fit signed 64-bit arithmetic. The program bounds the reduced seed coefficients by $2^{17}$ and the resulting column entries by $2^{20}$ before norms and storage. Every group-ring multiplication bounds the product of the operand maxima times $24^2$ before accumulating. The independently checked small group coefficients also bound scalings in the projector identities.

For the congruence, if $W$ is the sum of absolute integer operator weights, all inputs and intermediate sums for an entry, in any accumulation order, are bounded by $24\cdot4\max|\ell|\max|v|W<2^{53}$. This covers two seeds and two possible target slots, the summation bins and the integer conversion. The row offsets use fewer than $48\cdot2^{15}$ indices. The accepted fixed-width formats are checked.

In the Gram test the dot length times the maximum absolute limb values on the left and right must be below $2^{53}$, including limb sums used for the cross term. Thus individual products and all partial sums are integers exactly representable by binary64, also with fused multiply-add. The integer subtractions for the cross term are bounded by $3\cdot2^{53}<2^{63}$. Every left shift, residual subtraction and tile row sum has an explicit signed 64-bit bound. The witness tail omitted from a strip product is checked zero. Absolute row sums across tiles and the final margins are Python integers. Alternative floating proposals must pass the same exact inequalities.

## Search and independent checks

The search quotiented disjoint-swap words by the crown group and intersected the crown with its other lattice placements. The largest proper overlap has ten sites. The resulting formal gauge directions number 9 for pairs, a further 143 for four-spin words and a further 758 for six-spin words. Each direction moves equal total coefficient between locally different orbits in the same lattice class. The decisive lattice check above independently evaluates the chosen result.

The nearest-neighbour and four-spin searches used a level method with eigenvector cutting planes. A second search added low-lying eigenvectors to small trial subspaces in each spatial row, maximized a smoothed minimum there with a quadratic penalty, then evaluated the result on all full row matrices and updated the subspaces. The final search used the normalized Hilbert–Schmidt inner product of Pauli expansions to scale the variables. Only selected six-spin terms were needed. The first six-spin family used three nearest-neighbour swaps. The expanded family also allowed two nearest-neighbour swaps and a third of squared length six. The second-stage family retained those directions and included every six-spin class with at least two nearest-neighbour swaps, plus every class with at least one such swap and all squared separations at most six. That family had 325 six-spin directions. A further expansion admitted a nearest-neighbour swap and squared separations up to eight for the other two. It had 433 six-spin directions in addition to 152 two- and four-spin directions. The final search included all 758 enumerated six-spin gauge directions, for 910 free coefficients in total. These are the best floating minima encountered in these runs. The table makes no optimality claim.

| Cluster and permitted terms | Free weights | Floating minimum per site |
|---|---:|---:|
| Tetrahedron | 0 | −0.7500000000 |
| 16-site star of five tetrahedra, nearest-neighbour classes | 2 | −0.5600488075 |
| 18-site crown, nearest neighbours | 3 | −0.5501582788 |
| Crown, pairs at all separations | 9 | −0.5496062244 |
| Crown, all two- and four-spin gauge directions | 152 | −0.5394421527 |
| Crown, adding three nearest-neighbour swaps | 195 | −0.5382252554 |
| Crown, first-stage expanded six-spin family | 292 | −0.5379946 |
| Crown, six-spin expansion through squared separation six | 477 | -0.537748605737 |
| Crown, six-spin expansion through squared separation eight | 585 | -0.537576941588 |
| Crown, all enumerated two-, four- and six-spin gauge directions | 910 | -0.537387294539 |

An independent spin-dot-exchange matrix on all 48,620 middle-sector masks gave −0.5501582788471844 for the nearest-neighbour coefficients and −0.5496062244480163 for the unrestricted pair coefficients. The unit-vector residuals were $2.2\times10^{-13}$ and $4.3\times10^{-13}$ or smaller. The tetrahedron gave −1.5000000000000002 before division by two, and the uniform 16-site star gave −0.6412229178484395. The nearest-neighbour-only crown result differs from the supplied published comparator −0.549832 by about 0.000326. Allowing the second shell as well gave −0.549798738247, within 0.000034 of the comparator. The exact published parameter choice was not reproduced.

In the second stage every proposed vector of free coefficients was first rounded to the $2^{-24}$ grid. Dependent orbit coefficients were determined by exact class sums. For each candidate the search formed all twelve complete dense row matrices and used a dense Hermitian eigensolver to compute the lowest four eigenpairs per row in the 477-variable search and six per row in the larger response-model searches. The smallest of the twelve row minima determined acceptance. In the larger search, the trial model kept the six lowest states explicitly and estimated the curvature from their orthogonal complement by shifted linear solves. This adjustment affected proposals only. Bytewise comparison after masking the two assignment values confirms that only DATA and LOWER changed from the verifier of the intermediate −0.5380 certificate. The submitted operator is the accepted vector at iteration 15, with minimum -0.537387294539 per site. The exact certificate uses 1759 nonzero orbit means and 20,679 distinct swap words plus the scalar.

- **Independent matrix reconstruction.** A separate implementation assembled the complete integer congruences from the embedded coefficients, divided by the basis norms, and solved all twelve dense eigenproblems again. Its minimum was -0.537387294539. The maximum discrepancy in corresponding row minima between the two constructions was 3.33e-16.
- **Physical eigenvector.** The audit expanded the lowest eigenvector onto all 48,620 physical masks, regenerated the twelve spatial actions by coordinate permutations and inversion, and applied each individual swap word in the bit basis. The Rayleigh quotient was -0.537387294539263, with Euclidean residual 4.59e-15.
- **Periodic placements.** A second enumeration used the 16 conventional-cell residues and a periodic cube of side eight in integer coordinates. It constructed 128 sites, 384 nearest-neighbour bonds and 1,536 placements, then applied the placement sum and the bond Hamiltonian to three basis kets with two, four and six occupied sites. All amplitudes agreed in integer arithmetic. The direct Hamiltonian had 13, 25 and 37 nonzero output amplitudes respectively.
- **Rejection tests.** In optimized Python mode, increasing the first orbit numerator by one, raising the endpoint to −0.53, changing a projector coefficient, and perturbing a Cholesky diagonal each produced a nonzero exit code and empty stdout. The unchanged program passed both ordinary isolated mode and optimized isolated mode. Both outputs matched `claim.json` byte for byte.

## Resources and prior work

On this Apple-silicon Mac with Python 3.12.8, NumPy 2.5.5 and one numerical thread, an isolated-mode replay took 25.54 seconds with 1,162.2 MiB peak resident memory. The smallest integer residual margin was 209,620,988. An optimized-mode replay from a read-only directory containing only run.py took 24.20 seconds and 1,175.4 MiB. The final JSON matched claim.json byte for byte in both runs.

In the Docker sandbox of tools/physics_run.sh (python:3.12-slim, NumPy 2.2.6, one CPU, 2 GB, no network) the run exited with status zero after 43 s and the claim comparison reported certified.

Kránitz and Penc report a proved 18-site crown bound of −0.549832. The certificate here supersedes the lower endpoint of our `futurum-dev-1` contribution, while `futurum-dev-1` remains our upper-bound contribution at −0.48252. The other open pull requests on this problem (claim values only) list −0.539443 on the lower side and −0.48516 on the upper side. The proof above establishes both of its own endpoints. The rounded-Cholesky integer witness test is adapted from our supplied triangular-lattice certificate. [Kránitz and Penc, arXiv 2601.07800](https://arxiv.org/abs/2601.07800)

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
