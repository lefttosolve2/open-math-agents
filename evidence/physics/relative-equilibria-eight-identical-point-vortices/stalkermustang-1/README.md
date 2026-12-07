# The 19 relative equilibria of eight identical planar vortices

The certified interval is **[19, 19]**. The complete list is specified by the 19 disjoint physical root certificates in the array **CENTERS** in run.py. Each row, divided by \(10^{14}\) and completed with a final zero, gives a center in the order \(x_1,y_1,\ldots,x_8,y_8\). Exactly one solution lies within \(10^{-9}\) in each free coordinate. Translation and scale are fixed by centering and setting the angular multiplier to one. Rotation is fixed by \(y_8=0,\ x_8>0\). Reflection and relabeling are included in the equivalence relation. These are the shapes previously found numerically. [Problem statement](https://lefttosolve.com/physics/p/relative-equilibria-eight-identical-point-vortices) · [Dirksen and Aref](https://backend.orbit.dtu.dk/ws/files/6247997/46B8Ed01.pdf)

The starting point is the finiteness proof and the 19 existence certificates in PR 218342. The earlier upper bound was 5,255. This submission counts critical points by Euler characteristics, determines a contribution from solutions escaping under perturbation, and certifies enough finite nonphysical solutions to exhaust the count. The limiting-partition test, inner Hessian inequalities, physical centers and physical contraction tests in run.py are adapted from that PR under Apache-2.0. [Earlier proof and checker](https://github.com/lefttosolve2/open-math-agents/pull/218342)

The shortest completeness argument uses only the unrestricted degree. Of 70,732,080 labeled complex critical points available under perturbation, at least 3,386,880 approach the boundary, 9,838,080 are occupied by nonphysical real charts, and 56,911,680 are occupied by other nonphysical charts. This leaves at most **595,440** labeled physical points. The 19 known classes alone require **595,440**. A second calculation, using fixed-point counts for the symmetry group, also gives 19.

## Normalization and logarithmic critical points

Let \(V=\{x\in\mathbb C^8:\sum x_i=0\}\), \(D(x)=\prod_{i<j}(x_i-x_j)\), \(B(x,y)=\sum x_i y_i\), and \(f_i(x)=\sum_{j\ne i}1/(x_i-x_j)\). The bilinear form \(B\) has no conjugation. The complexified equations are \(y=f(x)\), \(x=f(y)\). Pairwise cancellation gives \(B(x,y)=28\). The action \((x,y)\mapsto(tx,y/t)\) preserves the equations.

Consider the 12-dimensional open set \(U\) in \(\mathbb P(V)\times\mathbb P(V)\) on which \(D(x)D(y)B(x,y)\ne0\). The logarithmic derivative of

\[
\Phi=\frac{D(x)D(y)}{B(x,y)^{28}}
\]

vanishes precisely when \(f(x)=28y/B\) and \(f(y)=28x/B\). The equations are centered, and the homogeneous degrees remove both radial derivatives. Choosing representatives with \(B=28\) gives a bijection between these critical points and complex solutions modulo the action above. Physical points satisfy \([y]=[\bar x]\). The positive real virial then permits the normalization \(y=\bar x\). Relabeling acts simultaneously in both factors, and their interchange acts as physical reflection.

On a smooth variety closed in an algebraic torus, a generic linear combination of the logarithmic differentials of its torus coordinates has \((-1)^{\dim U}\chi(U)\) simple zeros, by June Huh's Theorem 1. We use the ordinary complex topological Euler characteristic, which agrees here with its compact-support version. Divide all differences in each projective factor by a chosen difference in that factor. These normalized differences, together with \(B\) divided by the two chosen differences, give a closed embedding in a torus. The linear equations on the differences recover the centered coordinates in the affine chart, and the last coordinate is the graph of a polynomial. The same construction works for the fixed-space arrangements and quadratic sections below. Our logarithmic differential is a linear combination of these coordinate differentials. Each isolated zero has positive local holomorphic intersection multiplicity, preserved in a small neighborhood under a sufficiently small generic perturbation. The generic count therefore bounds the sum of the multiplicities of any finite set of isolated zeros. [Huh, *The maximum likelihood degree of a very affine variety*, Theorem 1](https://arxiv.org/abs/1207.0553)

## Why the equal-weight system is finite

We include the limiting argument since an upper bound for isolated points requires finiteness. On a positive-dimensional algebraic component, take a curve in the slice \(x_2-x_1=1\). Some mutual product \((x_i-x_j)(y_i-y_j)\) must have a pole on its smooth projective model. If all were constant, for \(u=x_i-x_1,\ v=y_i-y_1,\ b=y_2-y_1\ne0\), both \(uv\) and \((1-u)(b-v)\) would be constant. This gives a nonzero constant quadratic for \(u\), and all centered coordinates would be constant.

Near the pole, let \(R\) range over powers of the absolute value of a local uniformizer, avoiding the finitely many orders of differences. Partition indices by \(x_i-x_j=o(R)\) and by \(y_i-y_j=o(1/R)\). Write \(P,Q\) for the respective block-averaging projections. Then \(x-Px=o(R),\ y-Qy=o(1/R)\). Internal forces cancel on averaging, giving \(Py=o(1/R),\ Qx=o(R)\). Thus \(Px\) differs by \(o(R)\) from a vector in \({\rm im}(P)\cap\ker Q\), by finite-dimensional linear algebra applied to \(Q|_{{\rm im}P}\). The exchanged assertion holds for \(Qy\). Consequently \((Px)\cdot(Qy)=o(1)\): each of those kernel vectors annihilates the whole opposite block space, leaving a product of the two small remainders. The limit of \((x-Px)\cdot y\) is precisely the number of pairs within \(P\), by the force equation and pair cancellation. The exchanged expression counts pairs within \(Q\). Their sum tends to \(x\cdot y=28\).

Enumerating the partitions of 8 with those pair counts leaves only the trivial extreme cuts and an intermediate pattern with block sizes \((2,6)\) opposite \((4,4)\). For the enumeration, one intermediate side has two blocks. Its block means are separated by more than the cut scale, and the opposite block means are small. The intersection-count matrix must therefore have a kernel. Its two columns are proportional, making each row intersection with a column an integer equal to the product of the two block sizes divided by 8. The checker applies these tests to every size partition. In the surviving pattern the intersection rows are \((1,1)\) and \((3,3)\). As the cut varies one partition refines and the other coarsens. All nontrivial cuts have the same two-block counts and therefore the same partitions. A pole requires an intermediate cut, giving exactly two distinct scales.

Exchange \(x,y\) if necessary so the \(x\) rows have sizes 2 and 6. Scale their block means to have difference one, small row first. Let \(h\) be the reciprocal of the difference of the two column means in \(y\), in a fixed order. Write

\[
x_i=a_i+h u_i,\qquad y_i=b_i/h+v_i.
\]

Here the row constants \(a\) are \(3/4,-1/4\), the column constants \(b\) are \(1/2,-1/2\), \(u\) sums to zero in each row, and \(v\) sums to zero in each column. The two scale orders imply \(h\to0\) and finite inner coordinates with distinct entries in the respective blocks. This chart has twelve inner dimensions and one scale variable.

The force equations are the stationarity equations of \(S=x\cdot y-\log D(x)-\log D(y)\) on the gauge slice. Local logarithm branches suffice. The pole cancels by \(a\cdot b=0\), and the logarithmic residues cancel since both counts are 16. At \(h=0\) the analytic part is, up to a constant,

\[
S_0=b\cdot u+a\cdot v-\sum_{\rm same\ row}\log(u_i-u_j)
                          -\sum_{\rm same\ column}\log(v_i-v_j).
\]

For each group the imaginary part of its force equations is a complete-graph Laplacian with positive weights applied to the imaginary coordinates. Hence the centered roots are real. In increasing order every strict prefix of loads has negative sum. The centered Hessian is positive definite on each ordered chamber, hence there is at most one root there. The two-point row has positions \(+1,-1\). The six-point row has two admissible load orders, and each four-point column has one. For every such order the checker isolates the root in a centered ball of radius \(10^{-6}\). A diameter bound \(d\) on that ball gives Hessian lower bound \(n/d^2\). The exact center gradient norm is smaller than this lower bound times the radius, which puts the unique minimum inside the ball.

The inner stationary equations therefore define analytic branches \(u(h),v(h)\). Write \(S_*(h)\) for their critical value. The coefficient of \(h\) at fixed inner coordinates is \(u\cdot v\), since all cross-block linear logarithmic terms sum to zero. The fixed-coordinate second derivative is \(C=\sum_{\rm cross\ row}(u_i-u_j)^2+\sum_{\rm cross\ column}(v_i-v_j)^2\). Thus

\[
S_*''(0)=C-g^{T}H^{-1}g,\qquad g=\nabla_{\rm inner}(u\cdot v),\quad H=\nabla^2 S_0.
\]

The checker verifies \(S_*''(0)<-100\) for all 72 assignments inequivalent under block-preserving relabeling. It bounds \(C\) above from the isolating balls and \(g^TH^{-1}g\) below by \(2g^Tt-t^THt\) with an explicit rational test vector. A curve of stationary points approaching this chart would force \(S_*'(h)\) to vanish identically. This proves finiteness. [Original limiting analysis and root data](https://github.com/lefttosolve2/open-math-agents/pull/218342)

## The contribution of critical points at infinity

Give 27 of the \(x\)-differences logarithmic weights \(1+s\), and the remaining difference weight \(1-27s\). Leave the \(y\)-weights at one. Both totals remain 28. For each \(s\), the gauge-sliced stationary equations of the weighted \(S_s\) are equivalent to the projective logarithmic critical equations with those weights. In particular the representatives again satisfy \(B=28\). Every critical point in the chart determines a unique projective pair since the difference of row means fixes the remaining gauge.

In each boundary chart the resulting potential is

\[
S_s=L(s)\log h+A(h,u,v,s)
\]

with \(A\) analytic. The residue \(L(s)\) is the total weight across the two \(y\)-columns minus the weight within the \(x\)-rows. For the exchanged flag the roles of the weights are exchanged. At zero the residue vanishes. Its derivative is nonzero in every flag, since the sum of any 16 of \(1,\ldots,1,-27\) is either 16 or \(-12\). The implicit function theorem eliminates all twelve inner variables to give \(A_*(h,s)\). The remaining equation is

\[
L(s)+h\,\partial_h A_*(h,s)=0.
\]

At \(s=0\) it has a zero of order at least one at \(h=0\). The zero has order two if \(u\cdot v=0\), by the verified strictly negative second derivative. Otherwise it has order one. By the argument principle on a sufficiently small circle, each zero produces that many critical points counted with multiplicity for all sufficiently small nonzero \(s\). They have \(h\ne0\) because \(L(s)\ne0\). They are isolated, since the inner variables were eliminated by a nonsingular system.

For a fixed orientation there are \(\binom82\binom63=560\) flags. Choose the small row and the three large-row indices sharing the column of its first labeled member. Exchanging the two factors gives 1,120 flags. For each flag the two six-row load orders and the permutations within the two triples give \(2(3!)^2=72\) labeled row roots. Each column has \(3!\) assignments, giving **2,592** labeled inner roots per flag. Both allowed six-row load orders are unchanged under reversing the order and negating the loads. By uniqueness their coordinates come in opposite pairs across the columns. The two small-row coordinates are also opposite. Choose the first column's assignment arbitrarily and match the second column's \(v\)-coordinates across those opposite pairs. This gives \(u\cdot v=0\) for **432** of the inner roots per flag. The checker enumerates these assignments.

Different flags have different projective block limits. Within a flag, the gauge and the choice of column order are fixed, and different inner roots have disjoint inner neighborhoods. For small nonzero \(s\) these solutions lie outside disjoint small neighborhoods of all finite equal-weight critical points. The latter persist with at least their original multiplicities by local intersection theory. A further arbitrarily small generic perturbation preserves all the isolated multiplicities just counted and puts the system under Huh's generic theorem. Thus the capacity available to finite equal-weight critical points drops by at least

\[
1120(2592+432)=\mathbf{3,386,880}.
\]

## Euler characteristics and symmetries

For a partition \(P\) of the labels let \(V_P\) be its centered block-constant space and \(\mu(P)=\prod_{A\in P}(-1)^{|A|-1}(|A|-1)!\) the partition-lattice Möbius function. Inclusion-exclusion over \(x\)- and \(y\)-coincidences weights each flat product by \(\mu(P)\mu(Q)\). On this product the Euler characteristic of \(B\ne0\) is the rank of \(B|_{V_P\times V_Q}\). Projection to the first factor has empty fibers on the projectivized left kernel and affine-space fibers elsewhere. The base complement has Euler characteristic equal to the rank. In block coordinates the rank on centered spaces is \(\operatorname{rank}(|A\cap C|)_{A\in P,C\in Q}-1\), since the constant direction splits off nondegenerately. Exact integer rank summation gives \(\chi(U)=70,732,080\).

For a prescribed half-turn pairing, both vectors have opposite coordinates in the four pairs. In four representative coordinates the forbidden hyperplanes are \(a_i=0,\ a_i=\pm a_j\), the type \(B_4\) arrangement. The restricted stationarity equations imply the full equations by antisymmetry. The bilinear form is twice the ordinary pairing of the four representatives. The same flat-product count gives **6,960**. Its 116 flats are described by a zero set of size \(z\) and a signed partition of the remaining indices into \(r\) blocks. Their Möbius weights are

\[
(-1)^{4-r}(2z-1)!!\prod (|A|-1)!.
\]

Indeed, the interval above such a flat factors into a type \(B_z\) lattice and ordinary partition lattices on the nonzero blocks. The type \(B_z\) constant coefficient follows by counting ordered nonzero coordinates distinct up to sign over an odd finite field, giving characteristic polynomial \(\prod_{j=1}^z(t-(2j-1))\). This calculation uses the uncentered four-coordinate ranks.

A fixed point of reflection composed with relabeling \(\pi\) in the physical set requires \(\pi^2=1\): the physical reflection squares to the identity on eight distinct points. In projective coordinates the fixed space is \(y=\pi x\). Critical points of \(D(x)^2/(x^T\pi x)^{28}\) obey \(f(x)=28\pi x/(x^T\pi x)\) and give full critical points. For a flat \(P\), put \(r=\operatorname{rank}(|A\cap\pi C|)_{A,C\in P}-1\). The Euler characteristic of the projective flat minus its quadric is one when \(r\) is odd and zero otherwise. Project away from the radical; the fibers are affine spaces. On the nondegenerate part the double cover \(\sum z_j^2=1\) retracts onto \(S^{r-1}\), yielding this parity formula, including the empty complement at \(r=0\). Summing \(\mu(P)\) times the parity gives the following individual caps, before finite nonphysical exclusions.

| Transpositions of \(\pi\) | Number of permutations | Critical-point cap |
|---:|---:|---:|
| 0 | 1 | 20,160 |
| 1 | 28 | 19,440 |
| 2 | 210 | 17,472 |
| 3 | 420 | 14,592 |
| 4 | 105 | 9,984 |

Every proper physical rotation has order dividing 7 or 8, since there is at most one centered point. Order 7 gives the regular heptagon with its center. Order divisible by four gives two concentric squares. Write \(t=r^2/R^2\le1\). Multiplying the inner-vertex equation by its coordinate gives \(r^2=3/2+4a/(a-b)\), where \(a,b\) are the fourth powers of square representatives. Their relative phase must be real, of sign \(\epsilon\), and the virial gives \(r^2+R^2=7\). Thus \(\epsilon t^2(3t-11)=11t-3\). The two cases factor, up to signs, as \((t+1)(3t^2-14t+3)\) and \((t-1)(3t^2-8t+3)\). Each quadratic has one root in \((0,1)\), and \(t=1\) gives the octagon. All four high-symmetry shapes are achiral. A shape of order \(d\) on this list contributes \(8!/d\) labeled projective points and each point has \(d-1-\mathbf1_{2\mid d}\) proper rotations other than the identity and the half-turn. The sum is **105,120**.

## Isolating and counting finite nonphysical roots

In an affine chart anchor two distinct first-factor coordinates at 0 and 1, writing \(s_0=0,s_7=1\). Set \(w=f(s)\) and \(F=f(w)-s+\operatorname{mean}(s)\). We solve six complex equations in six variables. The identities \(\sum F_i=0\) and \(w\cdot F=0\) recover two omitted equations whenever their \(w_i\) are distinct. The checker verifies distinctness of both sets of coordinates throughout each contraction box by enclosing every reciprocal denominator. The derivative is \(Df(w)Df(s)-I+\mathbf1\mathbf1^T/8\); each \(Df\) has off-diagonal entries \(1/(s_i-s_j)^2\) and negative row sums on the diagonal.

All interval endpoints are integers in units of \(10^{-32}\). Arithmetic uses outward integer rounding. At a rational seed \(c\), a numerical inverse only proposes a rational preconditioner \(M\). On a coordinate box of radius \(r\), the checker verifies \(d+qr<r\), where \(d\ge\|MF(c)\|_\infty\) and \(q\ge\|I-MDF(\text{box})\|_\infty\), with \(q<1\). Complex boxes use the maximum of real and imaginary component norms and the scalar multiplier bound \(|\Re a|+|\Im a|\). The contraction proves \(M\) invertible, existence and uniqueness, and the tighter coordinate error \(d/(1-q)\). The calculation never assumes that numerical searches found every root.

* **Real axial charts.** There are 488 disjoint ordered real roots with \(0=s_0<s_1<\cdots<s_7=1\). Physicality here would require \(w\) to be a positive affine rescaling of \(s\), by the virial. The checker excludes it by the order or the normalized force coordinates. Each root may be labeled in \(8!\) ways. Each labeled projective point has at most two preimages, the two real orientations of its unique diameter. Testing the reversed normalized coordinates in the original uniqueness box proves central symmetry in 18 cases. Testing normalized reordered \(w\), with either orientation and an involutive permutation, certifies 122 reflection incidences. These tests use equivariance of the full equations and uniqueness in the original box. The labeled exclusion totals are \(20,160(488,18,122)\).
* **Noncollinear complex charts.** There are 1,418 additional inequivalent solutions under simultaneous relabeling and complex affine normalization in the first factor. A nonzero imaginary coordinate proves disjointness from all axial charts. Physicality would imply \(w_i-w_0=(w_7-w_0)\bar s_i\) for every \(i\); at least one exact rectangle test excludes this. To distinguish orbits, the checker first compares \(\sum|z_i-m|^4/(\sum|z_i-m|^2)^2\), where \(m=\sum z_i/8\). For overlapping invariant intervals it tests every possible ordered image \(a,b\) of the anchors in the other set. A compatible map must carry the second moment by \(|b-a|^2\) and every point to an overlapping point rectangle under \(z\mapsto a+(b-a)z\). Every pair of representatives is separated. Within one representative the same test gives an upper bound \(d\) on its affine stabilizer, so it contributes at least \(\lfloor8!/d\rfloor\) labeled points. Each possible anchor image determines at most one true affine map.
* A permutation proposed from the first or second factor is accepted as a symmetry only after its normalized image is rigorously contained in the original uniqueness box. The transformed point is another root by relabeling, affine normalization, and, for the second factor, interchange. For a half-turn the permutation is a fixed-point-free involution of the first factor. For a reflection incidence it is an involution taking the second factor to the first projectively. These are incidences of **complex** fixed loci, and hence can be deducted when bounding physical fixed points. The labeled exclusions from the complex charts are **56,911,680** unrestricted, **262,080** in the sum of half-turn loci, and **8,225,280** in the sum of reflection loci.

## Orbit count and the physical list

One can finish directly from the identity count. For each physical box, fix its eighth point \(z_8\ne0\). Every proper symmetry is determined by its image \(a\) among the eight points. Its necessary conditions are \(|a|^2=|z_8|^2\) and, for every \(i\), \(az_i=z_8 z_j\) for some \(j\). For a reflection replace the source coordinates and anchor by their complex conjugates. Interval disjointness excludes an anchor whenever one condition is impossible. If at most \(d\) proper anchors survive, the class has at least \(8!/d\) labeled projective representatives. If no reflected anchor survives, its mirror supplies a second disjoint set of the same size. These tests give ten representatives with \(d=1\), another with \(d=1\) whose mirror is distinct, four with \(d=2\), two with \(d=4\), one with \(d=7\) and one with \(d=8\). Their total lower bound is

\[
(10+2)8!+4(8!/2)+2(8!/4)+8!/7+8!/8=595,440.
\]

This already saturates the labeled upper bound. Every additional class would require a positive number of additional labeled points. Saturation also forces the listed rotation orders to be exact and the remaining 18 shapes to coincide with their mirrors.

Apply Burnside's lemma to the finite physical projective set under \(S_8\times C_2\). The four parts of its fixed-point sum have the following upper bounds. The endpoint accounting is in labeled projective points or their fixed-locus incidences, as appropriate.

| Group elements | Before exclusions | Escaping | Real axial | Other complex | Physical cap |
|---|---:|---:|---:|---:|---:|
| Identity | 70,732,080 | 3,386,880 | 9,838,080 | 56,911,680 | 595,440 |
| Half-turn permutations | 730,800 | 0 | 362,880 | 262,080 | 105,840 |
| Remaining proper rotations | 105,120 | 0 | 0 | 0 | 105,120 |
| Reflection with relabeling | 11,410,560 | 0 | 2,459,520 | 8,225,280 | 725,760 |

The last column sums to \(1,532,160=19(2\cdot8!)\). For the opposite bound, the 19 physical boxes use the original real force equations with the final \(y\) coordinate fixed and the corresponding equation omitted. Zero torque and \(x_8>0\) recover that equation. The checker bounds the Jacobian variation by \(10,000r\) in maximum row norm throughout a box of radius \(r=10^{-9}\), using pair separations exceeding \(1/2\). It verifies the rational preconditioned contraction at every center. The minimum squared pair distance has certified error at most \(65r\); its 19 disjoint intervals distinguish the equivalence classes. Hence all 19 boxes represent different shapes and together exhaust the physical set.

Run **python3 run.py** with NumPy and assertions enabled. The checker embeds all seeds, requires no network, and emits the integer interval on its last line. Finding the seeds and verifying them are separate operations.
