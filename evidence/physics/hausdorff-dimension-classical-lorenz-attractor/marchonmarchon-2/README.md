# Hausdorff dimension of the classical Lorenz attractor — lower-bound certificate

Proposed interval: `[20563/10000, 12007/5000]`. The standalone lower-bound certificate passed the local repository-format check, offline single-core Docker replay in 419 seconds (600-second limit), and exact rational claim comparison on December 7, 2026. Windows-only launcher compatibility fixes were used locally; the evidence files and sandbox constraints were unchanged. Independent mathematical review remains pending. The complementary upper-bound certificate is in PR #220047. No combined replay is claimed. Run `python -I run.py` in the prescribed offline environment. The only nonstandard dependencies are NumPy and mpmath. The final interval is printed only if every numerical gate passes. No stored derivative, time, image or pressure value is trusted by the verifier.

Attribution: the curved chart, bins and Markov crossing strategy are adapted from PhantasticUniverse, [PR #220060](https://github.com/lefttosolve2/open-math-agents/pull/220060); symbolic crossing and earlier validated integration ideas from Magnus Björklöf, [PR #218296](https://github.com/lefttosolve2/open-math-agents/pull/218296). The coarse grid comes from Fabian Immler's AFP Lorenz_Approximation Result_File_Coarse.thy; the fine grid is extracted from Warwick Tucker's original ResultFile. The source code here recomputes its own return-time, containment and derivative enclosures. The pressure method and exterior-product derivative propagation are the refinements. Developed with Codex and ChatGPT assistance. See the original and later PRs for provenance. The source archive and applicable third-party notices still need a separate redistribution audit.

## Lower numerical replay

The chart is `u=x+(13/5)y`, `v=y-P(x)`, with the exact cubic coefficients in `run.py`. The active bins have the first 15 dyadic u intervals from #220060, with narrower vertical extent `|v|<=1/64`. The exact chart check verifies monotonicity, strict initial wing separation, transversality, and the chart domain. The folded map is injective because the true oriented first return is injective and commutes with reflection, and the source wing is disjoint from its reflection. Compact backward cylinders lift to true backward returns in the two wings. Attractor membership uses Tucker’s original fine trapping region, not an identification of it with Immler’s larger coarse union. The verifier independently checks the fine-region membership bridge below. References: [Tucker](https://pi.math.cornell.edu/~warwick/main/rodes.html), [Immler](https://pmc.ncbi.nlm.nih.gov/articles/PMC6044317/), [Pacifico, Yang and Yang](https://arxiv.org/abs/2209.10784).

The embedded plans contain only initial dyadic boxes, integration step choices and the optional mean-value enclosure method flag. The verifier checks gap-free coverage of every original interior root by the specified binary tree and each boundary by contiguous intervals. It integrates every leaf, rejects an unresolved or ambiguous leaf, and verifies strict boundary crossing and interior vertical containment, N inclusion, and finite upper derivative and return-time bounds. For mean-value refinement, an enclosure of the exact chart midpoint is propagated alongside the full box as detailed below; a separate validated midpoint integration is used if that tracking fails. The absolute entrywise bounds on the full return derivative in `(u,16v)` coordinates multiply the outward-rounded midpoint radii. Intersect this enclosure with the direct hit enclosure. The final chart rectangle is independently converted to eigenbasis coordinates for the N containment check if necessary. The center calculation must be a return in the same wing: continuity and strict wing separation across the entire connected source rectangle ensure this. The code recomputes all norm and time bounds. The 29-edge active graph is the induced graph of 15 bins; the earlier 30-edge count included the inactive sixteenth bin.

The higher-block graph uses all admissible words of length 10 as states; overlapping length-11 words are edges. A closed source-image rectangle intersecting a target source leaf supplies a Boolean auxiliary edge. Every true orbit has an auxiliary path, so repeated Boolean preimages from the suffix overapproximate the possible initial leaves for the word. An empty candidate set fails rather than dropping the word. For each such context the least outward-rounded positive weight across those initial leaves is used. A candidate positive vector is obtained by shifted NumPy power iteration, but only exact integer row inequalities determine success. The lower weights use 60-digit outward-rounded mpmath intervals, then a checked dyadic rounding down. For `s=563/10000` the required strict row inequality is `M(s)V > V` componentwise. No stored edge weight or pressure certificate is imported.

## Tracked midpoint and algebraic optimizations (development revision)

For each chart source box, let q be the exact image of its representable chart midpoint under the inverse chart. The interval root solver and outward coordinate transform enclose q. The initial QR-frame residual bounds q-c by Q[-rc,rc], where rc is the outward frame-coordinate bound of the transformed midpoint interval minus its representable center c. Its z radius is zero because the source is exactly on z=27 and the initial frame separates z. The full source enclosure is c+Q[-r,r], with rc<=r.

At an accepted step h, the validated derivative D encloses the fixed-time flow derivative on the axis-aligned hull of the full parallelepiped. The validated center Taylor calculation encloses Phi_h(c) in C. Both the midpoint trajectory and c are inside the full source hull, so their joining segment is there. For the new center cn and verified inverse of Qn, use the same interval matrix M=Qn^{-1} D Q and frame error E=Qn^{-1}(C-cn). The new full radius is an outward row-sum bound on |M|r+|E|. The midpoint radius is the identical operation on rc, i.e. rc_new >= |M|rc+|E| componentwise. The code checks that rc_new is finite, nonnegative and no larger than the full radius. Induction encloses the true flow of the exact original chart midpoint at every accepted step. No initial or propagated midpoint is replaced by the full-box numerical center.

During each possible downward return of the full box, a separate strict Picard tube on the current smaller midpoint box bounds the midpoint trajectory throughout that step. A tube excluding z=27 cannot contain its hit. For tubes that can contain a hit, intersect its velocity enclosure with the already verified full-box velocity enclosure; the actual midpoint velocity belongs to both. Use the same interval plane-projection formula on the smaller midpoint radius and the intersected velocity. Hull all possible midpoint hits; require nonempty, finite, chart-valid bounds and an accepted complete full-box return. Any midpoint-tube failure or chart ambiguity disables the tracked estimate for that leaf and triggers the original separate midpoint replay. Thus this only replaces the second integration, not the full-box return, derivative, membership or pressure tests. Both independent midpoint enclosures use the same exact representable chart midpoint.

In the variational Taylor recurrences, V_0=I exactly, so the last term J_j V_0 is J_j and V_1=J_0 exactly. Substituting these identities removes interval matrix products and rounding operations without weakening enclosures. A multiplication with a point interval repeats endpoint products; omitting duplicates gives the same outward minimum and maximum. For whole steps of the direct method, the exterior derivative is enclosed by the cofactor of the validated state derivative D: cross(Da,Db)=cofactor(D)cross(a,b). The minors are computed with interval operations. Mean-value leaves retain the separate compound Taylor equation, and event-time tangents use the compound Taylor enclosure in both methods. The pilot tests do not replace any required numerical gate.

## Fine-region membership bridge (new)

Let N_f be Tucker's original fine section trapping region, represented by the closed grid cells of the original ResultFile together with their reflections. Let N_c be the larger coarse region. The fine-cell data and their identification with Tucker's N_f are the published input; no inference that every backward survivor in N_c belongs to the attractor is needed.

Classify each dyadic input leaf as safe if its outward-rounded eigenbasis rectangle is wholly covered by N_f; the coverage test enumerates every intersected fine grid cell. All other leaves are labelled uncertain, even when they may actually be contained in N_f. Construct the interval-image intersection relation only on uncertain leaves: a possible i-to-j edge is present whenever the source's freshly verified return rectangle intersects the target leaf, provided the corresponding bin edge is admissible. The verifier requires that this relation have zero edges. It does not require every leaf to be safe. The archived fresh records gave 11,433 safe leaves out of 11,445 and zero uncertain-to-uncertain edges. The new verifier recomputes both tests from its own input enclosures and newly integrated image rectangles.

For any infinite backward itinerary furnished by the crossing lemma, choose a partition leaf containing each point. If two consecutive points lie in uncertain leaves, their transition would be in the above relation, a contradiction. Thus every pair of consecutive past points includes a safe point, and there are arbitrarily remote past points in N_f. Since the original oriented first-return map preserves N_f (Tucker's published trapping theorem), every intervening forward return of the unfolded orbit is also in N_f, including its terminal point. The same argument applies at any earlier index. Reflection preserves N_f, so the folded-to-unfolded lifting introduces no extra premise. The entire infinite backward itinerary is consequently in N_f, and its terminal point belongs to the maximal backward-survivor section set of Tucker's classical attractor (the published identification used in the original lower argument). This avoids the previous unproved coarse-region membership assertion. Attribution and independent review of the original fine grid as the published trapping-region input remain required.

## Numerical improvement: compound equation instead of event-time subtraction

For the Lorenz flow in any fixed linear coordinate system, the flow vector F and a tangent vector w satisfy the variational equation with coefficient J=DF along an orbit. Define the cross product U=F cross w. The identity

    (J a) cross b + a cross (J b) = (tr(J) I - J^T)(a cross b)

shows that U solves the linear compound equation U' = (-41/3 I - J^T) U. Propagate this equation with outward-rounded interval Taylor integration and QR enclosures, using the same validated state tube. Its Taylor coefficients follow the linear variational convolution with coefficients of -J^T and the constant trace. The return-map tangent w_hit is in the plane z=27; the derivative of the hitting time adds a multiple of F and therefore does not change U. At the hit,

    (w_hit)_x = U_y/F_z,   (w_hit)_y = -U_x/F_z.

This recovers the projected derivative without subtracting two large, highly correlated variational quantities. The division uses a strictly negative verified F_z enclosure at the hit. The same identity is valid in the fixed eigenbasis used for the state integration; convert the recovered plane tangent back to physical coordinates, then multiply by the outward interval chart derivative. Both source tangents are propagated, and a Frobenius norm bounds the spectral norm. The event-time interval t in [0,h] follows from the mean value identity t=(27-z0)/average(F_z). If this interval is empty for a candidate tube, retaining the full interval [0,h] is conservative; an ambiguous wing or failed enclosure receives no credit.

## Metric cancellation and higher-block pressure lemma

Let B_i be the disjoint compact curved chart rectangles, H=(u,16v), and T the symmetry-folded first return map. The replay is designed to certify the following on the entire active family:

1. T extends C^1 locally to each B_i, is injective on their union, has no exceptional nonreturning point there, is transverse, and maps the family into the specified vertical band with T(B_i) in N. The true unfolding of infinite backward paths lies in Tucker’s original fine two-band trapping region by the fine-region membership bridge below, and hence on the attractor by Tucker’s trapping/attractor theorem.
2. For every edge i->j in a fixed strongly connected graph, both full vertical boundaries of B_i map strictly beyond opposite vertical boundaries of B_j. The image path stays inside the vertical band. The replay checks each boundary and interior hypothesis for all 15 active bins and their 29 directed edges.
3. For every admissible block w of length d+2, every point whose forward itinerary begins with w has return time tau and derivative satisfying D tau+log(max(1,||D T_H||)) <= C_w, where D=41/3. These bounds must be computed from complete interior enclosures, not from sampled preimages.

Let the directed higher-block graph have vertices the admissible words of length d+1, with edges joining overlapping words of length d+2. Write M(s) for its weighted adjacency matrix with edge weight exp(-s C_w). If a strictly positive vector certifies rho(M(s))>1, then dim_H Lambda >= 2+s. One may restrict to a strongly connected component of the higher-block graph, provided all words used are admissible and the strict pressure inequality is on that component.

Proof. In chart coordinates write b(p)=|F_z(p)|/|det DH(p)|, interpreting p as a physical section point before H. This is bounded above and below by positive constants on the compact family. Liouville's formula and the symmetry isometry give

    |det D T_H(p)|=exp(-D tau(p)) b(p)/b(Tp).

In the local conformal chart metric with length density b, the derivative conorm is at least exp(-D tau)/max(1,||D T_H||). This follows from the identity for two singular values: the smaller equals the determinant magnitude divided by the larger. Thus each context w has lower derivative expansion exp(-C_w) in this metric. The density can be extended positively and continuously to a compact chart neighborhood; its path metric is locally bi-Lipschitz equivalent to Euclidean coordinates. For any small epsilon>0, uniform differentiability and uniform continuity of the density on compact sets imply a uniform radius r0 such that pairs of points sharing the context and closer than r0 obey the distance lower bound a_w=(1-epsilon)exp(-C_w). To see this, compare the distance ratio for close points to the derivative at the first point, with an error tending uniformly to zero; use the finitely many contexts and their positive lower factors. For more distant pairs, injectivity and compactness give a uniform positive separation after applying T. Since there are finitely many bins, points in distinct bins have uniformly positively separated T-images as well. These observations justify iteration of the local bounds with a fixed prefactor, even if some intermediate pairs are not close.

Every admissible finite word has a compact cylinder meeting every vertical slice of its last bin. Indeed the image of a horizontal crossing under T contains a subpath crossing the next bin, by the intermediate value theorem and strict boundary inequalities. Repeated restriction gives the finite cylinder crossing. Define cylinders as sets of points with a constrained finite past (all intermediate visits, not simply an unconstrained image). Infinite backward words are realized on each terminal slice by nested nonempty compact finite-cylinder intersections. Injectivity gives unique pasts, and different words have different past bin labels. Their realized points are separated as follows.

Fix a terminal higher-block vertex, i.e. a fixed suffix of d+1 original states. Two distinct infinite backward higher-block paths sharing k terminal edges but diverging just before them have points at the first common state which are images of points in distinct earlier bins. Their distance is at least a fixed positive constant. Along the common edges, the forward contexts used to bound the first step of each edge are known from their overlap and the fixed suffix. The distance after the k shared edges is at least c times the product of the k factors a_w. If at any intermediate stage the pair is farther than r0, use the compactness separation instead; reducing c once suffices because all a_w<=1. The remaining d transitions in the fixed terminal suffix cost only a fixed positive factor (the minimum local conorm on the full compact family, with the same compactness argument). Absorb it into c. Thus the distance at the terminal slice is bounded below by c times the product of the shared-prefix factors, where prefix is taken in reverse time.

Choose epsilon small so the matrix with weights a_w^s still has spectral radius rho>1, by continuity (all weights acquire the common factor (1-epsilon)^s). On its irreducible component choose a strictly positive left PF eigenvector z. With terminal vertex j fixed, the probability of a backwards edge i->j is z_i a_w^s/(rho z_j) (sum over parallel edges if needed), giving a consistent probability on backward paths. Each finite backward cylinder of k edges has mass at most (max z/min z) times the product of a_w^s because rho>1. On a fixed vertical terminal slice choose one point from each finite cylinder at depth k and place the corresponding mass there. A weakly convergent subsequence exists on the compact slice. Its limit is supported on the infinite backward survivor set, with the same masses on finite cylinders: for each depth these cylinders are compact, disjoint and positively separated, and deeper representatives lie in them. Continuous separating functions verify the limiting masses.

Stop each path when its product of a_w first becomes <=2r/c. The finite prefix-free stopping family exists for every r>0 since the finite set of factors has maximum<1. Two different stopping cylinders have shared-prefix product >2r/c, hence are separated by >2r. A radius-r ball meets at most one stopping cylinder. Its mass is at most C(2r/c)^s, which is a Frostman bound. Every terminal slice thus has Hausdorff dimension >=s. Since the terminal u interval has positive length and all its slices satisfy the same lower bound, the Hausdorff slicing inequality gives section dimension >=1+s. A local transverse flow box adds a time interval and gives attractor dimension >=2+s.



# Published upper endpoint

This lower-bound-only development candidate uses the previously published global Lyapunov-dimension upper bound allowed by the problem statement, Leonov et al. [arXiv:1508.07498](https://arxiv.org/abs/1508.07498). The formula is 3 - (82/3)/(11+sqrt(1201)). The exact upper bracket sqrt(1201)<4332/125 yields 41113/17121<12007/5000=2.4014; the verifier checks the rational inequalities. No new upper endpoint is claimed in this standalone lower replay.

**Review status (December 7 continuation):** All 11,445 interior leaves were freshly recomputed with the tracked-midpoint/identity optimization, in four disjoint worker partitions. The final 44 high-resolution leaves were then freshly replayed together in one batch and substituted for their matching leaf identities. The exact partition identity test, fine-region membership gate (11,433 safe leaves, zero uncertain-to-uncertain transitions), and pressure test at s=563/10000 passed. The exact minimum pressure ratio is 22732464800817727349283/22726178170370994995200 > 1. The historical target s=2827/50000 failed on this fresh replay; it is not claimed. The pressure test also passed at s=562/10000 and s=56/1000. The four-worker development replay was followed by a successful standalone single-core Docker replay in 419 seconds, including exact rational claim comparison. The recovered upper-only result with the prior lower bound passed the official checker in 333 seconds (historical hash-matched run). Independent mathematical review remains necessary. Computational verification has passed locally; independent mathematical acceptance remains pending.

## Third-party notice


The coarse numeric grid is from the Archive of Formal Proofs, Ordinary Differential Equations entry, Fabian Immler and Johannes Hölzl. The Tucker counts are numeric coordinates and bounds extracted from the published ResultFile. The verifier credits Magnus Björklöf for the lower crossing construction and Warwick Tucker and Zbigniew Galias for the published dynamics. The AFP BSD notice follows.

Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors
                    (see author notice in individual files)

All rights reserved.

All files in the Archive of Formal Proofs that are unmarked or marked
with 'License: BSD' are released under the following license. Files
marked with 'License: LGPL' are released under the terms detailed in
LICENSE.LGPL


Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

Redistributions of source code must retain the above copyright notice,
this list of conditions and the following disclaimer.  Redistributions
in binary form must reproduce the above copyright notice, this list of
conditions and the following disclaimer in the documentation and/or
other materials provided with the distribution.  Neither the name of
the Archive of Formal Proofs nor the names of its contributors may be
used to endorse or promote products derived from this software without
specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
