# Eight equal vortices: an independent certificate for the exact count

There are 19 classes under translation, rotation, positive change of scale, reflection and relabeling. The 19 rows of **CENTERS** specify the complete list. Divide each row by \(10^{14}\), append zero and read the 16 entries as eight Cartesian positions. In the slice \(y_8=0,\ x_8>0\) with angular multiplier one, the open coordinate box of radius \(10^{-9}\) about each row contains exactly one equilibrium.

This is a second certificate for the endpoint proposed by @stalkermustang. The proof of finiteness by limiting partitions and the physical centers come from @magnusbjorklof. The unrestricted logarithmic degree, deformation at infinity, nonphysical centers and counting strategy come from @stalkermustang. The calculation here gives explicit cubics for every inner boundary coordinate, certifies precisely which local branches have multiplicity two, and checks all finite exclusions independently. It also recovers the generic degree by counting contingency tables. [PR 218342 at 59524eb](https://github.com/magnusbjorklof/lefttosolve-contributions/blob/59524eb141c807a36a99514e122cbf09710daf1d/evidence/physics/relative-equilibria-eight-identical-point-vortices/magnusbjorklof-1/README.md) · [PR 222750 at e8b87e1](https://github.com/stalkermustang/open-math-agents/blob/e8b87e1b2ae5bdb20e57b339fec02f72875a7673/evidence/physics/relative-equilibria-eight-identical-point-vortices/stalkermustang-1/README.md)

## 1. What is counted

Write \(f_i(x)=\sum_{j\ne i}1/(x_i-x_j)\). After centering and rescaling a physical equilibrium, \(y=\bar x=f(x)\). Its complexification is \(y=f(x),\ x=f(y)\), with \(x,y\) both centered and both lists collision-free. The bilinear pairing \(B=x\cdot y\) equals 28 by summing pairs. The action \((x,y)\mapsto(tx,y/t)\) preserves the equations.

Let \(V\) be the centered hyperplane in \(\mathbb C^8\). In \(\mathbb P(V)^2\) take the open subset \(U\) where \(D(x)D(y)B\ne0\), with \(D(x)=\prod_{i<j}(x_i-x_j)\). Its dimension is 12. The critical points of \(\log[D(x)D(y)/B^{28}]\) on \(U\) are the complex solutions modulo the action. Indeed, the two log derivatives are the force equations with factor \(28/B\), both centered and annihilating the radial directions. Choosing \(B=28\) leaves exactly the stated action. On the physical locus \([y]=[\bar x]\), the positive virial permits \(y=\bar x\).

Normalizing all differences by one fixed nonzero difference in each factor gives torus coordinates. Adjoin the coordinate \(B\) divided by the product of those two fixed differences. The linear consistency equations on the normalized differences and the equation giving the last coordinate as a polynomial show that \(U\) is closed in this torus. It is smooth, being open in a product of projective spaces. Huh's maximum-likelihood degree theorem gives \(\chi(U)\) simple critical points for generic logarithmic weights. Every isolated zero of a holomorphic 1-form here has positive local multiplicity, and the sum of its local multiplicities persists under a sufficiently small generic perturbation. This gives a budget for finite and escaping roots. [June Huh, Theorem 1](https://arxiv.org/abs/1207.0553)

For set partitions \(P,Q\) of the labels write \(M_{ij}=|P_i\cap Q_j|\) and \(\mu(P)=\prod_{A\in P}(-1)^{|A|-1}(|A|-1)!\). Inclusion-exclusion over coordinate collisions in each factor gives

\[
 \chi(U)=\sum_{P,Q}\mu(P)\mu(Q)(\operatorname{rank} M-1).
\]

In block-constant coordinates the pairing has matrix \(M\). Removing the two constant directions decreases its rank by one since the constant vector pairs with itself to eight. Over a projective left vector outside the left radical, the allowed right vectors form an affine space. Above a vector in the radical the fiber is empty. The Euler characteristic of the left projective space minus its projectivized radical is the rank of the centered pairing. This also covers zero ranks and empty projective flats.

The program sums integer matrices with specified row and column margins. Choose the labeled ordered column blocks, allocate their remaining labels to each row using binomial coefficients, then divide by the factorials of repeated row and column sizes. Transposition halves the enumeration for different shapes. Modular rank at 101 equals rational rank because every nonzero minor has absolute determinant at most the product of its row sums, at most 18 when their total is at most eight. The resulting generic degree is **70,732,080**.

## 2. Why equal weights have finitely many solutions

Here are the limiting steps used in applying the budget. A positive-dimensional component in the chart \(x_2-x_1=1\) contains a curve. On its smooth projective model some pair product \((x_i-x_j)(y_i-y_j)\) must have a pole. If all were constant, \(b=y_2-y_1\) would be a nonzero constant. Writing \(u=x_i-x_1,\ v=y_i-y_1\), both \(uv\) and \((1-u)(b-v)\) would be constant. Eliminating \(v\) gives a nonzero constant-coefficient quadratic for \(u\). Centering then makes both coordinate lists constant.

At a pole choose a local parameter \(\tau\) and a cut \(R=|\tau|^t\) avoiding all orders of differences in \(x\) and all their counterparts with opposite signs in \(y\). Let \(P,Q\) partition the differences of size \(o(R),o(1/R)\), respectively. Also denote by \(P,Q\) their block-averaging projections. Averaging the opposite forces cancels internal pairs, so \(Py=o(1/R), Qx=o(R)\). By construction \(x-Px=o(R), y-Qy=o(1/R)\). Decompose \(Px\) into an element of \({\rm im}(P)\cap\ker Q\) plus an \(o(R)\) error using a fixed linear inverse on a complement of this kernel. The exchanged decomposition has error \(o(1/R)\). Each kernel term annihilates the entire opposite block space, so \(Px\cdot Qy=o(1)\). Substituting the forces in \((x-Px)\cdot y\) gives one per internal pair in \(P\), while each external pair tends to zero. The exchanged computation counts the internal \(Q\) pairs. The two counts add to \(x\cdot y=28\), using the small products above.

Up to exchange, the intermediate size pairs passing this count are \((1,1,2,4)|(1,7)\), \((1,1,6)|(3,5)\), \((2,3,3)|(1,7)\), and \((2,6)|(4,4)\). With the two-block side as columns, its block means are separated beyond the cut scale. Since their averages in the row blocks are small, \(M\) cannot be injective on the two columns. Proportional columns force each entry in column 1 to equal its row size times the column size divided by eight. Only \((2,6)|(4,4)\) survives, with intersections \((1,1),(3,3)\).

As the cut increases, rows refine and columns coarsen. An intermediate cut must occur, since a single transition between the two extremes gives reciprocal orders for all differences and permits no pole of a pair product. The common two-block counts force all intermediate partitions to coincide. There are exactly two scales. Exchanging factors if needed, normalize the difference of the two row means in \(x\) to one, and put \(h\) equal to the inverse difference of the column means in \(y\). Then \(h\to0\) and

\[
 x_i=a_i+h u_i,\qquad y_i=b_i/h+v_i .
\]

The row means are \(a=3/4,-1/4\) and the column means \(b=1/2,-1/2\). The two orders show that the row-centered \(u\) and column-centered \(v\) have finite limits distinct within their own blocks. Fixing the order of the columns fixes the chart. The equal-weight action
\[
 S=x\cdot y-\log D(x)-\log D(y)
\]
is gauge invariant locally up to a constant. Criticality on the gauge slice is equivalent to the full equations. The pole cancels by \(a\cdot b=0\). The 16 within-row and 16 between-column logarithms cancel the log residue. The limiting inner action is
\[
 b\cdot u + a\cdot v-\sum_{\rm same\ row}\log(u_i-u_j)-\sum_{\rm same\ column}\log(v_i-v_j).
\]
Each inner group has force \(f_i(p)=g_i\) with real zero-sum prescribed loads. Imaginary parts give a complete-graph Laplacian with positive edge weights and hence the centered positions are real. In increasing order every strict prefix of loads must have negative sum, by summing forces on that prefix. The Hessian is positive definite on centered real coordinates, giving at most one solution on each ordered chamber and an invertible complex Hessian there.

## 3. Exact inner profiles and the escaping contribution

The two-element row is \(+1,-1\). In each column the loads are three copies of \(-1/4\) and one \(3/4\). The virial \(\sum p_i g_i=6\) gives the latter position \(6\). The three remaining coordinates are the roots of
\[
  t^3+6t^2-36t-24=0.
\]
To verify, at each of its roots substitute \(C''/(2C')+1/(t-6)=-1/4\); after clearing denominators the left residual is a multiple of \(C\). The fourth equation follows by cancellation. The three unit brackets with lower endpoints \(-10,-1,4\) isolate all three roots.

In the six-element row the loads are three copies each of \(+1/2,-1/2\). The two prefix-admissible orders are both invariant under reversing order and changing all signs. Chamber uniqueness therefore pairs the two triples by sign. If the three plus-load sites are the roots of \(P(t)=t^3-15t^2+A t-B_0\), the negative-load sites have polynomial \(Q(t)=-P(-t)\). The coefficient 15 follows from the virial for six sites. The plus-load equations say \(P\) divides \(P''Q+2P'Q'-P'Q\). Reducing this expression modulo \(P\) gives
\[
 (54A-6B_0-2700)t^2+2A^2-2AB_0-60B_0.
\]
Hence \(B_0=9A-450,\quad A=(45\pm15\sqrt{129})/4\). Conversely, these coefficients imply the force equations by the same identity and sign symmetry, since the six sites are distinct. The unit brackets for the smaller \(A\) start at \(-7,8,13\), and for the larger at \(0,4,9\). The code verifies the signs in \(\mathbb Q(\sqrt{129})\), bisects each supplied bracket 44 times, checks separation from the negative triple, and matches the two orders. No fitted inner coordinates enter this certificate.

After solving the twelve inner stationarity equations by the implicit function theorem, write \(S_*(h)\) for the action on the resulting branch. The coefficient of \(h\) at fixed inner sites is \(u\cdot v\), since all cross-block linear log terms cancel by centering. The fixed-site second derivative is
\[
 C=\sum_{\rm cross\ row}(u_i-u_j)^2+\sum_{\rm cross\ column}(v_i-v_j)^2.
\]
If \(H\) is the inner Hessian on the centered space and \(g\) the inner gradient of \(u\cdot v\), implicit differentiation gives \(S_*''(0)=C-g^TH^{-1}g\).

Fix the order of the three plus-load sites and pair each one with its negative. Each choice of the six-row profile and each pair of permutations of the three negative-load sites within the two columns gives one of \(2(3!)^2=72\) cases. In 30 the first derivative is positive and in 30 it is negative, with absolute value greater than 3.711. In the other 12 the two columns assign the same rank to opposite sites, so \(u\cdot v=0\) exactly. On all 12 the checker proves \(S_*''(0)\le-101.667\). It uses the uniform coordinate radius \(2^{-45}\). It bounds \(C\) above by expanding absolute gaps. A centered rational vector \(t\) gives
\[
 g^TH^{-1}g\ge 2g^Tt-t^THt .
\]
The trial vector is obtained by rational elimination at the bracket midpoints. The lower bound subtracts the coordinate errors from the linear term and uses the smallest possible pair separations in the Hessian edge weights. Thus every limiting branch has a nonzero first or second derivative. A stationary curve approaching this boundary would force \(S_*'(h)\) to vanish identically, a contradiction. This proves finiteness for the complex slice used in the count.

Now perturb the \(x\)-difference weights by \(s\) on 27 edges and by \(-27s\) on edge \(\{1,2\}\). The \(y\)-weights stay fixed. Both totals stay at 28. After solving for the inner variables, the remaining equation is
\[
 L(s)+h\,\partial_h A_*(h,s)=0,
\]
because the potential is \(L(s)\log h+A_*\) with analytic \(A_*\). The derivative of the residue is the negative sum of the perturbations within the rows, or, after exchanging factors, the sum across the columns. These are signed sums of 16 coefficients equal to 1 or \(-27\); the checker verifies every residue derivative is nonzero. Thus near each chart the equation has one or two roots counted with multiplicity under small nonzero perturbation, according to the order at \(s=0\). They are away from \(h=0\). This follows by the argument principle on a small circle. The gauge and \(B=28\) give a bijection here with projective critical points.

There are \(2\binom82\binom63=1120\) labeled flags. The factor of two chooses which coordinate list has the smaller row. Once its first label specifies the first column, its remaining three partners are selected from the six larger-row labels. For each of the 72 cases there are an additional \((3!)^2\) assignments of the three plus and three minus row coordinates to the corresponding labels. Each flag gives 2,160 simple and 432 double zeros at the limiting chart. Distinct flags have different projective limits, and different inner solutions in a fixed chart have disjoint local neighborhoods. The resulting \(1120(2160+2\cdot432)=3,386,880\) critical points, with multiplicity, can be kept disjoint from neighborhoods of the finite equal-weight roots. Further generic perturbation preserves these lower bounds. This is the boundary deduction from the Huh budget.

## 4. Certifying finite nonphysical points

Anchor the first-factor coordinates at \(s_0=0,s_7=1\), set \(w=f(s)\) and solve six components of \(F=f(w)-s+\operatorname{mean}(s)\). The other two follow from \(\sum F_i=w\cdot F=0\) since the two omitted \(w_i\) are distinct. The Jacobian uses \(Df(w)Df(s)-I+\mathbf1\mathbf1^T/8\) restricted to the six free columns and retained rows. Finite intervals under every reciprocal check both sets of distinctness throughout the box.

Every proposed root is tested at the same coordinate radius \(10^{-12}\) in the maximum of the eight Euclidean complex moduli (two anchors fixed). A disk stores integer center and radius in units of \(10^{-40}\). For multiplication the radial error before center rounding is bounded by \(|a|r_b+|b|r_a+r_a r_b\). For inversion it is bounded by \(r/(|a|(|a|-r))\). Integer square roots round modulus bounds outwards. Two grid units cover the Euclidean displacement from rounding a complex center. Center-only elimination proposes a matrix \(M\) on the same grid. The checker verifies \(\eta+qr<r\), with \(\eta\ge\|MF(c)\|\) and \(q\ge\sup\|I-MDF\|\) using induced row norms. The map \(s-MF(s)\) is a contraction of the closed box. The inequality also implies \(M\) is invertible. The root's displacement from the center is bounded by \(\eta/(1-q)\). Physicality requires \(w_i-w_0=(w_7-w_0)\bar s_i\) for all \(i\); each nonphysical root violates one of these necessary identities in disjoint disks.

The 488 real-center boxes contain real roots by conjugation and uniqueness. Their first factors lie in strict increasing order and their ordered boxes are disjoint. Each labeled projective root has at most two presentations in this ordered diameter chart. They therefore exclude at least \(488\cdot8!/2=9,838,080\) labeled points.

The other 1,418 first factors each have a coordinate certified off the real axis. Different complex affine orbits are separated first by the dimensionless fourth radial moment relative to the second. When invariant disks meet, all 56 possible ordered anchor images are checked. No pair admits a candidate image for all six remaining sites. For a single shape every affine stabilizer element fixes the centroid, hence becomes multiplication by a root of unity there. A nonzero centered power sum of order \(k\) forces this multiplier to satisfy \(\alpha^k=1\). The gcd of the orders certified nonzero gives stabilizer caps of one for 1,405 shapes and two for 13 shapes. This yields at least \(1405\cdot8!+13\cdot8!/2=56,911,680\) further labeled points. The integer rows for these two tests come from the data in PR 222750; no upstream checking routine is invoked.

## 5. Physical classes and exhaustion

The Cartesian coordinates in CENTERS use multiplier one. Fix the eighth \(y\) coordinate to zero and remove its force equation. Zero torque recovers that equation since \(x_8>0\). Pair cancellation recovers centering. The fifteen retained gradients are those of \(\sum |z_i|^2/2-\sum_{i<j}\log|z_i-z_j|\). The checker inverts the seed Hessian after rounding entries to \(2^{-42}\). Throughout each box pair separations exceed \(1/2\); a third Cartesian partial of \(-\log|z|\) has modulus at most \(2/|z|^3\). Summing over neighbors and coordinates gives the Hessian row-norm variation \(1792r\). The exact inverse and this error bound prove a strict contraction. The error in the minimum squared pair distance is at most \(65r\); the 19 resulting intervals are mutually disjoint. These local checks and the rotation/reflection tests are from the earlier ipt01titus physical Morse audit.

For every possible nonzero image of the anchor, rotating or conjugating and rotating gives a necessary coordinate correspondence. The error disks exclude impossible images. When a transformed labeled root lies in its own isolating box, uniqueness proves the symmetry. A shape with \(d\) rotations supplies \(8!/d\) labeled projective points, doubled if it is chiral, because the two mirrors then give distinct projective permutation orbits. The physical certificates give ten achiral shapes of rotation order one, one chiral shape of order one, four achiral shapes of order two, two of order four, one of order seven and one of order eight. The 19 classes therefore occupy \(595,440\) labeled points.

| Contribution | Labeled points |
|---|---:|
| Generic logarithmic degree | 70,732,080 |
| Escaping under perturbation, lower bound | 3,386,880 |
| Finite nonphysical axial orbits, lower bound | 9,838,080 |
| Other finite nonphysical orbits, lower bound | 56,911,680 |
| Capacity left for physical roots | **595,440** |
| Occupied by the 19 physical classes | **595,440** |

Every additional physical class would require a further labeled point of positive multiplicity. The program checks equality of the computed capacity and the physical occupation before printing the interval. Run **python3 -I run.py**. The checker uses only the Python standard library, fixed supplied brackets and seeds, and integer or fraction arithmetic. The analytic passage from the finite checks to the upper bound is given in Sections 1–3 for human review.

The 19 shapes were previously catalogued numerically by Dirksen and Aref. The two upstream contributions and the present code use Apache-2.0. The numerical data for the physical and nonphysical boxes retain their upstream credit. [Dirksen and Aref](https://backend.orbit.dtu.dk/ws/files/6247997/46B8Ed01.pdf) · [Left to Solve task and equivalence convention](https://lefttosolve.com/physics/p/relative-equilibria-eight-identical-point-vortices)

