# Bounds on the Shastry–Sutherland dimer phase

For the spin-1/2 model with the dimer coupling set to one, this self-contained certificate encloses the thermodynamic phase boundary:

    65137/100000 ≤ g_d ≤ 2136/3125.

The endpoints are 0.6513700000 and 0.6835200000. At the lower endpoint, the usual product of dimer singlets is a ground state. At the upper endpoint, the infinite strip trial state has strictly lower energy per site. [Problem and verification contract](https://lefttosolve.com/physics/p/shastry-sutherland-dimer-phase-boundary)

## Lower bound from two overlapping spin clusters

The dimer-singlet product has ground-state energy per site −3/8 throughout $0\le g\le 65137/100000=0.65137$. The certificate uses two overlapping clusters, each containing 18 spins. It verifies a positive spectral gap for their **sum** above the common dimer vacuum. This permits individual cluster operators to have negative eigenvalues.

Lauri Lehtinen introduced the nine-dimer STAR_9 cluster, its first 113 local operator directions, and its symmetry-block certificate. Ajghergich added 29 directions, then a rational spin-invariant operator on a 12-spin overlap. Rough93's subsequent individual-cluster calculation gave $4161/6400$. We reuse the patch and its operator algebra, refit the spin-zero overlap basis and rational weights, and certify compatibility of the two rotated patches. [Lehtinen, PR 228728](https://github.com/lefttosolve2/open-math-agents/pull/228728), [ajghergich, PR 232306](https://github.com/lefttosolve2/open-math-agents/pull/232306), [ajghergich, PR 240507](https://github.com/lefttosolve2/open-math-agents/pull/240507), [rough93, PR 250607](https://github.com/lefttosolve2/open-math-agents/pull/250607).

### From patch energy to a bulk bound

Write the shifted physical Hamiltonian as $B(g)=D+gS$, where $D=\sum_d P_t(d)$ is the sum of the disjoint-dimer triplet projectors and $S$ is the sum of square-bond spin-dot products. The common dimer vacuum has energy zero for $B(g)$. On a compatible $2L\times2L$ torus take the eight point actions and the $L^2$ translations by two lattice spacings. For the rational local operator $K$, the code reconstructs each term and checks that its orbit sum is $4(aD+bS)$, with
$$
a=229343747/229376000,\qquad b=2133847/3276800 .
$$
This includes subtraction of $32253/229376000$ times the average of the nine triplet projectors from a patch of original dimer weight one. The signed placements of the 12-spin operator cancel in the lattice sum.

Let $R(x,y)=(1-y,x)$. The pair $C,R(C)$ has twelve shared spins, six exterior spins on each side, and twelve complete dimers in the union. Its coordinate spans are six in both directions, so it embeds at every period $2L\ge8$. Right multiplication by $R$ permutes the finite group. The orbit sum of $K+RKR^{-1}$ is consequently $8(aD+bS)$.

### The local low-energy frame

Let $Q$ be the local vacuum projector. Use $h=163/65536$ and $\beta=341/131072$. In the eight symmetry sectors at magnetization zero the verifier proposes $15,13,11,13,13,15,16,9$ columns, respectively. Within each proposed spin group, it diagonalizes the local energy on the proposed frame and rescales each column by a clipped square root of its energy deficit below $h+0.00004$, divided inside the square root by $\beta$. It quantizes these weighted orbit amplitudes and removes the local vacuum exactly. Call the combined 105-column dyadic matrix $W$. Subspace iteration supplies candidate columns; every bound below is checked after quantization.

The integer cluster matrix represents $D_s(K+Q)D_s$ on the orbit basis, where $D_s^2$ is diagonal with the orbit sizes. Its denominator is 66,060,288,000. The checker adds the congruence of $\beta WW^T$ and subtracts $(h+2^{-22})D_s^2$. Each scaled rank-update entry is rounded to a nearest integer. Dot lengths are at most 18, their dyadic inputs have absolute value at most one, and the integer scale is less than $2^{28}$. The binary64 dot and scaling error is below 0.01 integer units. Including rounding, the discrepancy is less than one integer unit per entry. The row-sum norm of that discrepancy is covered by the checked $2^{-22}D_s^2$ allowance.

The local positivity test uses a single enclosed Gram product per tile. Let $M$ be the symmetric integer matrix, $q$ its denominator, $n_b\le6300$ the block size, and $s_i$ the orbit sizes. A binary64 Cholesky decomposition of $M/q-\mu\operatorname{diag}(s_i)$, with $\mu=2^{-20}$, merely proposes a dyadic factor $L$. Entries of absolute value below $2^{-400}$ are set to zero, and all upper-triangular entries are verified zero. The retained entries belong to $2^{-452}\mathbb Z$, so dot products and their partial sums cannot underflow. Positive row-norm sums, with their rounding allowance, prove that every exact squared row norm is below 64.

The checker recomputes each tile of $LL^T$ and compares it with the corresponding entries of $M/q-\mu\operatorname{diag}(s_i)$. With $u=2^{-53}$ and $\gamma_k=ku/(1-ku)$, Cauchy–Schwarz bounds each dot-product error by $64\gamma_{2n_b+2}$. Conversion of the exact matrix entry, the diagonal shift and the final subtraction together cost less than $2^{-43}$ in absolute units. The observed comparison must be smaller than $2^{-35}$ for every entry. The verifier checks in exact rational arithmetic that the true residual is below $2^{-32}$ per entry and that $n_b2^{-32}<\mu\min_i s_i$. The residual plus $\mu\operatorname{diag}(s_i)$ is strictly diagonally dominant and positive. Adding $LL^T$ proves $M/q>0$. Since $W$ is orthogonal to the verified vacuum, removing its regularizing projector yields $K\ge h(I-Q)-\beta WW^T$ on magnetization zero.

### Spin projection and the cross Gram matrix

Each column $w_j$ has a proposed total spin $s_j$. The program applies the exact integer operator $S^-S^+$, which equals total spin squared at magnetization zero, and checks that the Frobenius norm of the columns $(S^-S^+-s_j(s_j+1))w_j$ is below $2\times10^{-5}$. Distinct integer-spin Casimir eigenvalues differ by at least two. The exact columns $x_j=P_{s_j}w_j$ therefore satisfy $\|W-X\|_2\le e_0=10^{-5}$. The checked Gram matrix gives $\|W\|_2<n=1.00001$. The same bound holds for $X$, since each spin group's orthogonal projection is a contraction and different spin groups have orthogonal images. Set
$$
h'=h-\beta(2n+e_0)e_0 .
$$
Extend each exact spin-projected column across its normalized spin multiplet and add the local vacuum column to obtain a frame $F$. Its outer-product sum is SU(2) invariant and $\|F\|_2\le n$. The magnetization-zero inequality, $\beta>h'$, and integer total spins now give $K\ge h'I-\beta FF^T$ on the complete cluster.

The pair also has only integer total spins. Its magnetization-zero sector therefore meets every spin multiplicity. A local column of magnetization $m$ pairs with exterior magnetization $-m$; the six exterior spins give $|m|\le3$. The two embedded frames, $A$ and $B$, each have 5,158 columns in that sector. For their common normalized vacuum $v$, the cross Gram block on $v^\perp$ is $A^TB-(A^Tv)(v^TB)$. Each exterior vacuum has eight coefficients of magnitude $1/\sqrt8$; the program counts reversals of the ordered dimer singlets and removes the resulting signed $8\times8$ block of entries of magnitude $1/8$.

The approximate magnetic columns are generated by integer ladder actions on $W$, then normalized. For $0\le m\le3$, the ratio of the product of ladder norms to the normalizing divisor is bounded by $10^m/\sqrt{(2m)!}<38$. Negative magnetic numbers are obtained by global spin reversal. Including the square root and the division in binary64, the error in either embedded frame is at most $d=38e_0+10^{-10}=0.0003800001$ in operator norm. Exterior-ket sectors are orthogonal direct sums. The shared-region computation uses at most 49 matrix products, with dot lengths at most 924 and input Frobenius norms below 11. The standard dot-product error bound and the checked positive sums bound the combined spectral error, including the vacuum subtraction, by $2\times10^{-9}$. The additional error from the two frame approximations is at most $d(2n+d)$.

To enclose the stored cross norm, the program rounds a power-of-two rescaling of each matrix $M$ to an integer matrix $J$. For an $r\times s$ matrix this gives $\|M-tJ\|_F\le t\sqrt{rs}/2$. Column squared norms are strictly less than $2^{52}$, making $J^TJ$ exact in binary64. Applying this step repeatedly, then working backwards with $\|J\|_2=\sqrt{\|J^TJ\|_2}$, gives a rational upper bound after outward square-root rounding. The two preceding error allowances are added to obtain $c$ for the **true** vacuum-complement cross block. The diagonal Gram blocks have norm at most $n^2$. Hence the pair has the certified lower bound
$$
K+RKR^{-1}\ \ge\ \Delta(I-P_{12}),\qquad
\Delta=2h'-\beta(n^2+c)>0 ,
$$
where $P_{12}$ projects onto the vacuum of all twelve dimers. The reference run certified $c<0.810$ and $\Delta>0.00026729400$. Its lifted endpoint was $0.651377071268656$ to the displayed precision.

### Twelve-dimer normalization and the endpoint

The average $T_{12}$ of the twelve triplet projectors on the pair satisfies $T_{12}\le I-P_{12}$. There are $8L^2$ group elements and $2L^2$ physical dimers, all in one orbit. The verifier enumerates both dimer orientations modulo translations by two. Each physical dimer occurs 48 times and the orbit sum of $T_{12}$ is $4D$. Summing the pair inequality now gives $8(aD+bS)\ge4\Delta D$, or $(a-\Delta/2)D+bS\ge0$. The checker requires $b/(a-\Delta/2)\ge65137/100000$ in exact rational arithmetic.

Convex interpolation with $B(0)=D$ gives the asserted range and the thermodynamic energy per site −3/8 there. On the same periodic tori the excitation gap at any $0\le g<65137/100000$ is at least $1-g/(65137/100000)$, since $D$ has gap one above its unique dimer vacuum. At $g=4161/6400$ this lower bound is $971/521096$. At the direct pair coupling $b/a$ the pair estimate also gives the finite-volume gap $\Delta/(2a)$.

## Upper bound from a stationary infinite strip

At the reported upper endpoint 2136/3125 = 0.68352, the infinite strip state has strictly lower energy per site than the dimer product. The open-strip DMRG proposer, the four-spin Cayley gates and the rational Haar-moment contractions follow [Hrishikesh Huilgolkar, PR #245869](https://github.com/lefttosolve2/open-math-agents/pull/245869). [PR #250607](https://github.com/lefttosolve2/open-math-agents/pull/250607) used the same finite 96-by-6 state to reach 0.685424753098. This witness uses strips of height 6 extending to infinity in the horizontal direction. It repeats a four-column tensor cell and certifies local expectations by testing convergence of the transferred observable in operator norm. There are no short strip boundaries.

**The periodic strip state.** The proposer computes a real charge-conserving 24-by-6 open MPS using the 39 effective two-site couplings listed in the proposer. Three complete DMRG sweeps use maximum ranks 64, 160 and 320. The fourth sweep raises the maximum rank to 544 on the middle 10 columns, using QR to move the canonical center across the frozen left tail and the preceding sweep’s boundary environment on the right. The Lanczos caps are 6, 7, 8 and 9. For two cuts at columns 10 and 14 it contracts the left bases against their four-column translates and aligns them using the polar factor of the overlap in each charge sector; a rectangular factor acts as a partial isometry. It extracts the intervening 24 tensors and proposes a near-isometry at each site via thin SVD. Alignment and optimization affect the energy attained; the checker verifies the resulting tensors independently.

Regard the binary64 entries of each proposed matrix \(M_j\) as exact and define the mathematical tensor
\[
V_j=M_j(M_j^TM_j)^{-1/2}.
\]
The checked Gram bounds below guarantee existence; the charge blocks and period close and every \(V_j\) is an isometry. Define \(\Phi_j^P(X)=V_j^T(P\otimes X)V_j\). The identity transfer along a complete cell is a unital completely positive map on a finite-dimensional matrix algebra. Its dual preserves the compact convex set of densities. Cesàro averaging starting at a normalized identity and taking a convergent subsequence gives a real-symmetric, charge-diagonal fixed density, and pulling it back over partial cells gives a periodic family \(\sigma_j=(\Phi_j^I)^*(\sigma_{j+1})\). The partial dual transfers preserve reality, symmetry and charge diagonality. For a finite physical interval, put its operator between the composed isometry and its transpose, with identity on the left virtual port, and trace against the right density. These functionals are positive, normalized and compatible on both ends by isometry and the recurrence. They define a state on the infinite strip. The observable test below works for every such real, charge-diagonal stationary choice.

**Feedback in the variational objective.** The energy of the tiled state, for fixed gates, is a polynomial in the two- and four-spin moments of a single strip. The bare open-strip Hamiltonian omits the response to the gates and to the neighbor. To choose a better trial state, differentiate the full per-cell energy at the earlier stationary strip and at physical coupling 0.68485. Write the moment variables as \(q_{ab}=\langle Q_{ab}\rangle\) and \(m_{ab,cd}=\langle Q_{ab}Q_{cd}\rangle\). For the proposal only, approximate the response of a four-spin moment by \(q_{ab}\, d q_{cd}+q_{cd}\, d q_{ab}\). Convert the resulting two-spin derivative to couplings on \(\mathbf S_i\cdot\mathbf S_j\) using \(Q_{ij}=4\mathbf S_i\cdot\mathbf S_j\), average the two equivalent two-column positions, and round the couplings to six decimals. This gives the 39 proposal bonds per two columns. For example, the vertical edge coupling in the first column becomes 0.751160 and the horizontal coupling between the bottom-row spins in consecutive columns becomes 0.669950. Refit the two Cayley gates with the resulting strip state. The energy calculation below always uses the original Hamiltonian and the full, independently certified four-spin moments. Its validity is independent of the derivative approximation and the DMRG optimizer.

**Certified local moments.** For each required two- or four-site invariant observable expand \(Q_{ab}=Z_aZ_b+X_aX_b-J_aJ_b\), where \(J=iY\). Start the virtual transfer for each real Pauli word at the identity and propagate across its support of at most 16 sites. Pinch to the charge-diagonal blocks. This preserves the expectation against every selected stationary density and has operator norm one. Average the signed words on the same support, then continue with identity transfers. A rigorous operator-norm enclosure of the resulting matrix about a scalar identity bounds the expectation of the normalized observable against any of these densities. The checker certifies all 102 translation-inequivalent normalized moments; the reference replay used at most 105 physical-site transfers per moment.

For the arithmetic proof let \(u=2^{-53}\), \(\gamma_k=ku/(1-ku)\), \(d=288\) an enforced charge-sector dimension cap, and \(D=768\) the total bond-dimension cap. Observed binary64 Gram error per entry is at most \(e=2^{-46}\). A column has exact squared norm at most \(h=(1+e+10^{-260})/(1-\gamma_{4d})\). Cauchy–Schwarz and the dot-product bound then give
\[
\|M_j^TM_j-I\|_2\le d(e+\gamma_{4d}h+10^{-260})<\delta=9\times10^{-11}.
\]
Different right-charge sectors have disjoint row supports. The singular values give \(\|V_j-M_j\|_2\le\delta\), so the operator-norm cost of replacing an exact transfer by that using \(M_j\) is at most \(3\delta\|X\|_2\).

At most two physical paths enter a single output charge-block entry. Its two matrix multiplications have inner dimensions at most \(d\), and their results are added once. With \(\eta=(1+\gamma_{2d})^2(1+u)-1\), their absolute error is bounded entrywise by \(\eta |M_j|^T(|P|\otimes|X|)|M_j|\), plus absolute underflow slack. Every real physical Pauli used here is a signed permutation, \(\||M_j|\|_2^2\le D(1+\delta)\), and \(\||X|\|_2\le\sqrt D\,\|X\|_2\). Monotonicity of the spectral norm under nonnegative entrywise domination gives a uniform one-step error at most \(\kappa\max(1,\|X\|_2)\), with \(\kappa=3\delta+\eta D\cdot 28(1+\delta)+10^{-260}\). Here 28 is an integer upper bound on \(\sqrt D\). The last allowance also covers flushed subnormals: a scalar output of these two products expands into fewer than \(2^{21}\) elementary operations, a first-product underflow propagates by at most \(2D\) in the second, and converting entrywise to spectral norms costs at most \(D\). Individual flushed quantities have absolute value at most \(2^{-1022}\). All intermediate environment norm majorants used by this test are below two. The dot-product estimate assumes binary64, round-to-nearest operations and allows fused multiply-add or ordinary summation in any order.

For a two-spin moment, let the three signed Pauli words in \(Q_{ab}\) be \(\epsilon_i P_i\); for a four-spin moment take the nine terms in \(Q_{ab}Q_{cd}\) on disjoint pairs. Write \(m=3\) or \(9\). The exact contraction for the normalized observable \(O=m^{-1}\sum_i \epsilon_i P_i\) has norm at most one, since each physical word has norm one. Separately transfer each word across the same support of \(t\le16\) sites and pinch to the charge-diagonal virtual blocks. This gives a computed matrix \(B_i\) with the word’s exact error at most \((1+\kappa)^t-1\) and \(\|B_i\|_2\le M=(1+\kappa)^t\). By linearity the averaged exact word errors have the same bound. The program forms the signed sums block by block in binary64 and divides by the integer \(m\).

Each stored entry has absolute value at most \(M\). The roundoff in an averaged entry is bounded by \(\gamma_{20} M\) plus the absolute underflow allowance, covering at most nine additions and the final division. The norm of an error matrix in a charge block of size \(d'\) is at most \(d'\) times its maximum entry magnitude. Different charge blocks form a direct sum. The program checks \(d'\gamma_{20}+10^{-250}<\kappa\) for the largest actual block. The stated absolute allowance, with \(M\ge1\), covers all subnormal contributions even after conversion to matrix norm. Thus the average incurs at most one further \(\kappa M\) error and its computed norm is bounded by \((1+\kappa)^{t+1}\).

From there a single succession of identity transfers acts on this normalized invariant observable, with no change in its stationary expectation. After \(s\) physical transfers in total (including the original support) the numerical error bound is consequently \((s+1)\kappa/[1-(s+1)\kappa]\). The code combines it with the measured row-and-column-sum distance from \(cI\) exactly as in the individual-word test and requires the combined bound to be less than \(10^{-6}\). It then returns \(m c\) and assigns radius \(m\,10^{-6}\) to the original unnormalized moment. The 102 distinct normalized moments generate every two- and four-spin Haar moment used for the bond energy.

For each computed block the program takes the maximum absolute row and column sums of \(B-cI\). Twice their maximum, plus \(10^{-250}\), bounds the exact norm of the stored matrix minus the exactly interpreted float \(cI\): at most 288 positive terms enter each floating sum, and the subtraction and subnormal allowances are covered. The exact rational code adds the transfer error and compares to \(10^{-6}\). Bounds for \(\langle Q\rangle\) and \(\langle QQ\rangle\) are then \(3\times10^{-6}\) and \(9\times10^{-6}\).

**Tiling and energy.** Place independently spin-rotation-averaged copies of the strip on rows \(6b+1,\ldots,6b+6\). The rotation average is defined on each finite marginal and is consistent along each strip. It preserves reality because complex conjugation maps SU(2) to itself and leaves Haar measure invariant. Thus the twirled four-site marginals belong to the ten-dimensional real-symmetric invariant space in the inherited checker. Apply pairwise-disjoint four-spin gates across adjacent strips, at every column on rows \(6b+5,6b+6,6b+7,6b+8\). For the same four antisymmetric permutation generators as PR #245869, the Cayley parameter numerators on a \(10^5\) grid are \((547,-3476,824,137)\) at even columns and \((4290,268,824,-1781)\) at odd columns. A rectangular cell of four columns and six rows represents 48 square bonds and 12 diagonal bonds. Horizontal coordinates are unwrapped when assembling local observables so each crossing of the period remains in the same strip. The geometry uses the involution \(p(x,y)=(x+(-1)^y,y+(-1)^x)\).

The program contracts rational Haar two- and four-spin moment intervals for the first layer of gates. Restriction to growing boxes changes the energy per site by a boundary contribution tending to zero.

### Certified six-spin densities for the three-spin gate

Each strip uses the same real symmetric, charge-diagonal stationary virtual density and its compatible translates described above. Independently Haar-averaging each real strip gives a real marginal, since complex conjugation preserves both SU(2) and its Haar measure. The singlet, triplet, spin-2 and spin-3 multiplicities on six spins are 5, 9, 5 and 1, by successive addition of spin one-half. Clebsch–Gordan coefficients can be chosen real in the computational basis. On each spin sector a real symmetric invariant operator acts as identity on the spin representation times a real symmetric matrix on its multiplicity space. Thus the dimension of the real symmetric invariant operator space is 15+45+15+1=76.

For each subset of zero, two, four or six of the physical sites, use all perfect matchings of that subset. The operator for a matching is the product of its disjoint factors \(Q_{ij}=4\mathbf S_i\cdot\mathbf S_j=2P_{ij}-I\); the empty matching gives the identity. These are real symmetric invariant matrices. There are 1, 15, 45 and 15 matrices at the respective support sizes. The checker forms the exact integer matrices \(B_i\), checks that the normalized Gram matrix \(G_{ij}=\mathrm{Tr}(B_iB_j)/64\) vanishes between distinct supports, and performs exact rational inversion on each diagonal block. This proves linear independence and completeness. The computations of \(B_i\) and the Gram matrix fit in signed 64-bit integers. The factors have absolute row sums at most 3, hence partial products have entries bounded by 27, as is checked on the final matrices; Gram entries before normalization have magnitude at most \(4096\cdot27^2\).

For each of the eight six-site supports listed in the following section we compute the intervals for \(m_i=\langle B_i\rangle\), shared between translation-equivalent subsets. The identity moment is exactly one. Each nonconstant normalized operator \(B_i/h\), with \(h=3,9,27\), is the average of its signed real Pauli words from \(Q=ZZ+XX-JJ\), \(J=iY\). It has norm at most one. The eight supports together require 528 distinct nonconstant matching expectations. The reference check used at most 110 one-site transfers. Prefix sharing between words only reuses a transfer already computed. The implementation may omit an intermediate charge block \((q_b,q_k)\) when \(|q_b-q_k|\) exceeds twice the number of remaining occupied sites. An identity or a diagonal Pauli preserves that difference and a flip can change it by at most two. Consequently no omitted block can feed a retained final diagonal block. Every retained value coincides with the same computation on all blocks, followed by projection onto the charge diagonal. This projection preserves the expectation against the chosen stationary virtual density.

The verified isometries and support-transfer arithmetic are as in the preceding strip proof. Here \(D=576\), \(d=216\), \(\delta=5\times10^{-11}\), and the code rechecks the Gram bound for each column block. With \(u=2^{-53}\), \(\gamma_j=ju/(1-ju)\) and \(\eta=(1+\gamma_{2d})^2(1+u)-1\), put
\[
 k_c=3\delta+\eta D\lceil\sqrt D\rceil(1+\delta)+10^{-260},\qquad
 k_t=3\delta+\eta d\lceil\sqrt d\rceil(1+\delta)+10^{-260}.
\]
The first bounds one support transfer as in the preceding proof. For an identity transfer of an already charge-diagonal environment, the second suffices. For each output charge \(r\), its two terms use a unique input charge \(q\) for each physical spin \(s\). In this sector \(\||X_q|\|_2\le\sqrt d\|X\|_2\). The sum of \(\||M_{q,s,r}|\|_F^2\) over those terms is at most \(d_r(1+\delta)\): it is exactly the sum of squared column lengths of the stacked right-sector matrix. The entrywise GEMM majorant in sector \(r\) therefore costs at most \(\eta\sqrt d\,d_r(1+\delta)\|X\|_2\). Taking the largest sector bound covers the direct sum. The polar and underflow contributions are the same as for a full transfer. The ceilings used for the two square roots are 24 and 15.

Average the signed words and divide by \(h\) in binary64. If their individual norm majorants are \(M\ge1\), roundoff costs at most \((d\gamma_{64}+10^{-250})M<k_t M\); each entry is a sum of at most 27 signed contributions followed by one division. For \(t\) transfers across the support and \(s-t\) subsequent identity transfers (the program checks \(t\le20\)), the product of the resulting norm growth factors is at most \(1/(1-C)\), with
\[
 C=t k_c+(s-t+1)k_t<1 .
\]
This follows by multiplying the positive factors and using \(\prod(1+x_i)\le1/(1-\sum x_i)\); the same bound minus one covers the accumulated arithmetic error, because each exact transfer of a word has operator norm at most one. For each computed charge block the checker bounds the distance from the scalar \(cI\) by twice the larger maximum absolute row or column sum plus \(10^{-250}\). Adding \(C/(1-C)\) gives a uniform error radius certified against any compatible stationary boundary. The returned centers are the exact binary64 centers multiplied by \(h\); the normalized radii are rounded upward on a rational \(10^{-12}\) grid and multiplied by \(h\).

In this basis the exact Haar density is
\[
 \rho=\tfrac1{64}\sum_i(G^{-1}m)_i B_i .
\]
Form its center using the rational moment centers. If their individual radii are \(e_i\), then the error before rounding the density satisfies
\[
 \|\rho-\rho_c\|_1^2\le64\,\mathrm{Tr}((\rho-\rho_c)^2)
 =\Delta m^T G^{-1}\Delta m
 \le\sum_{i,j}|(G^{-1})_{ij}|e_i e_j.
\]
All calculations in this reconstruction use exact integers and fractions. The square root bound is rounded upward using integer square root. The final matrix entries are rounded exactly to the nearest multiple of \(2^{-50}\), adding at most \(\sqrt{64}\cdot64/(2\cdot2^{50})\) in trace norm. The checker returns an individual trace-norm radius for each of the eight marginal centers.

### A second layer of gates across the strip seams

The first layer uses the four-spin gates described above. After it, consider one family of disjoint identical three-spin rotations on the ordered triangles
\[
 T_{a,b}=((4a,6b+7),(4a+1,6b+6),(4a+1,6b+7)),\qquad a,b\in\mathbb Z.
\]
Let \(P_{ij}\) interchange the spins in slots \(i,j\), numbered from zero, and set \(K=P_{01}P_{12}-P_{12}P_{01}\). Then \(K^T=-K\) and \(K^3=-3K\). At \(t=1/105\) the Cayley transform is the rational, real orthogonal matrix
\[
 U=(I-tK)^{-1}(I+tK)
   =I+(210K+2K^2)/11028.
\]
It commutes with the joint spin rotation because every permutation does. The integer checker verifies the cubic and orthogonality directly. Distinct horizontal translates have at least three columns between their closest site coordinates. Distinct vertical translates have at least five rows between theirs. Within this family no square or dimer bond meets two triangles. It has one triangle per 24 sites. Counting the bonds incident to its vertices gives ten distinct square bonds and three distinct dimer bonds. The checker enumerates these bonds and checks the neighboring translates. A bond outside this list has zero change from this family alone.

For one affected bond \(e=(p,q)\), let \(H_e=P_{pq}/2-I/4\), and put \(B_e=U^TH_eU-H_e\) on the union of the bond and triangle. This union has three or four sites. Each belongs to an old vertical four-spin gate in a touched column. Each such old gate acts on two spins in the lower strip and two in the upper. At most three old gates occur for one bond. Before the old gates, the two strips have independent Haar-averaged densities. With zero-based site number \(6x+y-1\) in a strip and period 24, every local density for the first family is a marginal of one of the following four six-site densities.

| Strip site numbers |
|---|
| 0, 1, 6, 7, 12, 13 |
| 4, 5, 10, 11, 16, 17 |
| 18, 19, 24, 25, 30, 31 |
| 22, 23, 28, 29, 34, 35 |

The other triangle family is translated by two columns. Add 12 to every listed site number, then subtract the same multiple of 24 from all six entries to put the first site in the reference cell. The four resulting sets start at 12, 16, 6 and 10, respectively. Translation by two columns preserves the even and odd four-spin gate types. The eight densities are computed for the same four-column periodic MPS and stationary boundary.

For a touched old gate with matrix \(V\), let \(a,b\) index the output spins retained on the bond and triangle, let \(t'\) index its discarded outputs, and let \(i,j\) index all four inputs. The tensor used for this gate has entries
\[
 C_{ij,ab}=\sum_{t'} V_{at',i}V_{bt',j}.
\]
The implementation permutes the four gate slots into this order and evaluates these quantities with rational arithmetic. Contract one such tensor for each old gate with the two strip densities, and contract its retained outputs against \(B_e\). The resulting scalar is the change in the expectation of this bond. Sum the ten square-bond scalars and the three dimer-bond scalars separately, dividing each sum by 24. This gives the two linear bond corrections for one triangle family. Add the analogous contributions for its translate, as well as the two bridge corrections derived below.

### Enclosing the energy of a triangle

Let each six-site density be given by its symmetric integer center divided by \(2^{50}\), with trace-norm radius \(r\). A four-site marginal of a center is obtained by an exact integer partial trace, which contracts trace distances. If the two input radii for a bond are \(r,s\), the product-density error in trace norm is at most \(r+s+rs\). Indeed the exact strip densities are positive with trace one, and the expansion of the product about the exact densities contains the two linear terms and their product. The old unitary gates preserve this bound. Since \(\|P_{pq}/2\|_2=1/2\), \(\|K\|_2\le\sqrt3\) and \(\|(I-tK)^{-1}\|_2\le1\), the observable obeys
\[
 \|B_e\|_2\le\|U-I\|_2\le 2t\sqrt3<7t/2.
\]
The contribution to the absolute bond-energy error is therefore at most \((7t/2)(r+s+rs)\).

The remaining bound concerns contraction of the dyadic centers. The exact rational channel entries and exact entries of \(B_e\) have magnitude below two and are converted to binary64, then rounded to the \(2^{-45}\) grid. The checker allocates \(2^{-45}\lceil\sqrt{N}\rceil\) Frobenius error to an input tensor of \(N\) entries. The dyadic density centers are exactly representable, including the integer marginal before division. For a gate with \(k\) retained output spins, the exact Frobenius norm of its channel is \(\sqrt{2^{4+k}}\). Unitary conjugation is an isometry on the operator space, and the partial trace maps each of the \(4^k\) orthogonal output matrix units under its adjoint to a matrix of squared Frobenius norm \(2^{4-k}\). A strip center of radius \(r\) has Frobenius norm at most \(1+r\). The Frobenius norm of \(B_e\) is below one by the spectral bound and its matrix dimension, at most 16.

Every contraction label joins two tensors. Contracting a pair is a matrix product after permutations and reshapes. Suppose its dot length is \(d\), the two exact input Frobenius norm bounds are \(n,m\), and their current error bounds are \(e,f\). The exact output has Frobenius norm at most \(nm\). With \(u=2^{-53}\) and \(\gamma_k=ku/(1-ku)\), the new Frobenius error is at most
\[
 (n+e)(m+f)(1+\gamma_{2d+2})-nm .
\]
This follows from the ordinary dot-product error bound and \(\||A|\,|B|\|_F\le\|A\|_F\|B\|_F\). The checker obtains the dot lengths from the actual pairwise contraction order. Each network contains at most three gate tensors, two centers and one bond tensor. All input binary64 values lie on the \(2^{-50}\) grid, hence every nonzero product and every partial sum throughout a contraction is a multiple of \(2^{-300}\) or a coarser power of two. Rounding a grid point to binary64 preserves membership in that grid. The norm bounds also keep intermediates far below overflow. All bounds after the floating contractions are combined as rational numbers.

### Two offset families of triangles

Apply a triangle in each pair of columns. Family A has vertices \(((4a,6b+7),(4a+1,6b+6),(4a+1,6b+7))\). Family B is its translate by two columns. All gates within and between the two families act on disjoint sites. A square bond can join two different triangles. Exactly two do so per 24-site cell. After a translation their endpoints are \((1,7),(2,7)\) and \((-1,7),(0,7)\). Both are horizontal. The neighboring triangles lie in the same seam. No dimer bond meets both families.

For a gate on triangle A write \(\mathcal D_A(H)=U_A^THU_A-H\), and analogously for B. The changes computed from each family's four six-site strip marginals cover \(\mathcal D_AH+\mathcal D_BH\), including each bridge's two separate linear contributions. The exact remaining term on a bridge is \(\mathcal D_A\mathcal D_BH\). The identity part of \(H=P/2-I/4\) cancels. The left triangle uses slot 2 of its three-spin rotation for this bond, and the right triangle uses slot 0. On the ordered six spins, the bond permutation \(P\) therefore interchanges positions 2 and 3 (positions start at zero).

For a Cayley parameter \(t=p/q\) in lowest terms, put \(d=q^2+3p^2\). The integer numerator of the gate is \(V=dI+2pqK+2p^2K^2\), where \(U=V/d\). Each such numerator satisfies \(V^TV=d^2I\). Let the two gate numerators be \(V_A,V_B\), with positive denominators \(d,e\), and set \(X=V_A\otimes I\), \(Y=I\otimes V_B\), and \(Z=V_A\otimes V_B\). Twice \((de)^2\) times the bridge cross term is the symmetric integer matrix
\[
 M=Z^TPZ-e^2X^TPX-d^2Y^TPY+(de)^2P .
\]
It preserves total magnetization. The code verifies this block structure from the entries. The seven block dimensions are \(1,6,15,20,15,6,1\).

To enclose the largest eigenvalue of the physical cross term, the program proposes a dyadic rational \(h\) and verifies \(2(de)^2hI-M\succ0\) on every block after clearing the denominator of \(h\). Symmetric fraction-free elimination computes the integer pivots. At each stage it updates an entry by the current pivot times that entry minus the corresponding product from the pivot column, divided by the preceding pivot (the initial divisor is one). It verifies exact division and positivity of every pivot. These pivots are the leading principal minors. Sylvester's criterion proves the claimed bound. If the trial fails, the code increases \(h\) and repeats.

As a result, the sum of the two bridge bounds divided by 24 is a rigorous **upper correction** to the square-bond coefficient per site, applicable for \(g\ge0\). With equal parameters \(t=1/105\), both upper bounds are \(105724175/68719476736<0.001538489233\). This calculation uses the six physical spins of the two neighboring triangles and holds for every input state.

The final comparison adds both families’ interval corrections to the original dimer and square coefficients. The square coefficient additionally receives the sum of the two one-sided bridge bounds divided by 24. The code compares the resulting upper energy at the stated positive rational coupling strictly to \(-3/8\).

### Reference replay of the complete upper checker

The reference single-threaded macOS replay generated the trial tensors from scratch. It checked 102 invariant moments for the first layer and 528 further matching moments for eight six-site marginal centers, using at most 110 transfers for the latter. Every marginal trace-norm radius was below 2.416372e-05. For each of the two shared horizontal bonds the exact rational spectral upper bound was 105724175/68719476736. After both triangle families, the dimer coefficient had center 0.009346849411 and radius below 6.2308212e-07. Including both bridge upper bounds in the square coefficient gave center -0.562282493384 and radius below 2.3479706e-06. These centers are displayed approximately; the comparison is made using exact rational intervals and the stated positive physical coupling. The energy per site was strictly below -0.37500474371, with margin greater than 4.739256e-06 below the exact dimer energy.

Before applying the final spectral shift below, the CPU-only upper checker alone used 129.25 seconds wall time, 761544704 bytes maximum RSS and 877003880 bytes macOS peak physical memory footprint. The lower check and the Linux replay have their own timing measurements.

### Using the already certified triangle marginals to bound a bridge

Put \(Q_{ij}=2P_{ij}-I=\boldsymbol\sigma_i\cdot\boldsymbol\sigma_j\). In the pair order \((01,02,12)\) fix the three coefficients of \(L_A\) to \((-596,-71,39)/10^6\) and of \(L_B\) to \((-110,2,-3)/10^6\). These give real symmetric operators on each triangle. If \(C\) denotes the six-site bridge cross term, the verifier applies the same exact principal-minor test to enclose the largest eigenvalue \(h\) of \(C-L_A\otimes I-I\otimes L_B\). Therefore each bridge expectation is bounded above by \(h+\langle L_A\rangle_{\rm left}+\langle L_B\rangle_{\rm right}\), evaluated in the state after the first gate layer. Each triangle in the 24-site cell appears on the left once and on the right once. The sum of the two bridge upper bounds is thus \(2h+\langle L_A+L_B\rangle_0+\langle L_A+L_B\rangle_2\).

The two local expectations use the already certified six-spin strip densities through their four-site partial traces. On the left old gate the observed output is slot 2, and on the right old gate the observed outputs are slots 1 and 2. The rationally weighted observable is contracted by the same enclosed channel network as the single-triangle correction. Its spectral norm is bounded by three times the sum of the absolute coefficients, since \(\|Q_{ij}\|_2=3\). This norm times \(r+s+rs\) covers the two input trace errors. Its Frobenius norm is below one. The final combined expression divided by 24 enters as an upper correction to the per-site square-bond coefficient.

For this D544 state, applying the fixed spectral shift to the same eight certified reduced density matrices gives an energy margin greater than 0.00000609 per site below the dimer product at the final endpoint 2136/3125.

## Reproduction

Run `python -I run.py` with Python 3.12, NumPy 2.2.6, one BLAS thread and assertions enabled. The program constructs both witnesses, checks their inequalities, and prints the exact rational interval on its last line. The only data it needs are embedded in the program.

The complete final program reproduced both rational endpoints on Linux ARM64 in 326.12 seconds, with a sampled cgroup peak of 1,325,101,056 bytes, one CPU, no swap and no network. An independent macOS ARM64 replay returned the same fractions in 104.92 seconds.
