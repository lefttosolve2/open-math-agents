# Binary labels for the 29-apex numerical inventory

## Assessment

The two-bit labeling reformulates the existing binary-rank bound exactly; by itself it supplies no stronger obstruction. Combining it with the **exact eighteen two-edge path components** of the redistributed numerical inventory does give an additional necessary condition: the binary span of all even fan cycles would have rank between 32 and 34, so the thin cycles would have to add at least three independent relations beyond the 29 full-fan rows.

The resulting code and color-count conditions are consistent. An explicit binary ambient space satisfies them. This does not construct the actual cycles, a radius coloring, or a GP37 configuration. The minimum-distance obstruction survives regrouping the same eighteen two-edge paths among eighteen fibers: a complete-graph endpoint argument supplies the stronger reason. The assessment nevertheless does not exclude the redistributed endpoint or close H3.

## 1. The labels are equivalent to the binary-rank statement

Let W be the span over F2 of the supports of all even cycle components of actual radius fans on a GP37 set. The alternating integer relations from the reviewed parity packet give

\[
r=\dim W\le34.
\]

Every generating support has even size, so the all-ones vector belongs to W-perpendicular. Its dimension is at least three. Choose two other vectors f,g independent modulo the constant vector, and label each point p by c(p)=(f(p),g(p)) in F2². The labels span the affine plane: otherwise an affine equation on the labels would contradict the independence of 1,f,g. Every even fan cycle has XOR of its labels equal to zero.

Conversely, an affine-spanning two-bit labeling with zero XOR on every even cycle puts the three independent vectors 1,f,g in W-perpendicular. It therefore gives r≤34. Thus the labeling alone is precisely the same binary information as the rank bound.

At an all-even saturated apex a, the full support X\{a} belongs to W. Consequently

\[
c(a)=\bigoplus_{p\in X}c(p).
\]

Since 37 is odd, translating every label by that total XOR makes all such apices have label zero and also makes the total XOR zero. Equivalently, work with the even-weight subspace

\[
H=\{h\in W^\perp:\operatorname{wt}(h)\text{ is even}\}.
\]

The odd-weight constant vector shows that

\[
\dim H=36-r\ge2. \tag{1}
\]

Every vector of H vanishes at every all-even saturated apex.

## 2. The redistributed profiles exclude weight-two words

The reviewed alternative inventory has 29 k=2 apices and eight k=0 apices. Let A be the former set and B the latter. The profiles are only numerical inventories at present. In this section, assume hypothetically that the listed graphs really are the radius fibers at every apex. Then H is supported on B, so it is a binary code of length eight.

At each apex, all cycle components have length 6,12, or 36. Exactly four fibers contain paths:

- Two fibers each consisting of six disjoint two-edge paths.
- One fiber consisting of a C6 and three disjoint two-edge paths.
- One fiber consisting of three disjoint two-edge paths.

Suppose h in H has weight two, supported on {u,v}. Both u and v lie in B. Every even cycle meets {u,v} in an even number of points. At apex u a cycle cannot contain u, so no cycle can contain v either.

Thus all fan edges incident with v at apex u must belong to the four path-containing fibers. The degree-two fan cap allows at most eight such edges. But the radius fibers partition all pairs on the 36 completion points, and v has 35 incident edges in that complete graph. This contradiction excludes weight two.

There is a stronger reason that does not depend on how the eighteen two-edge paths are grouped into fibers. Consider any edge partition of K36 into cycles and exactly eighteen two-edge paths. At every vertex, the path endpoint multiplicity is odd, because the complete-graph degree is 35 and cycles and path middles contribute even degree. There are exactly 36 endpoint occurrences in total. Every vertex is therefore an endpoint exactly once.

If a vertex v lay in no cycle, its degree would be 1+2m=35, so it would be the middle of seventeen paths. Their 34 endpoints are distinct, and exhaust every vertex except v and its partner u in the eighteenth endpoint pair. The eighteenth path has endpoints v,u and a middle z distinct from both. Thus z is an endpoint of one of the seventeen paths centered at v. The edge vz occurs in that path and again in the eighteenth path, contradicting the edge partition. Every vertex must therefore belong to a cycle.

In both profiles discussed here all cycles are even. A weight-two word {u,v} would force v to belong to no such cycle at apex u, contradicting the preceding argument. Hence H has no weight-two word under either grouping of the eighteen paths.

Since H has even weights, every nonzero word has weight at least four. Distinct codewords have distance at least four as well. Their Hamming balls of radius one, each of size nine in F2⁸, are disjoint. Therefore

\[
9\cdot2^{\dim H}\le256,
\qquad \dim H\le4.
\]

Together with (1), this proves the conditional constraint

\[
\boxed{32\le r\le34.} \tag{2}
\]

The 29 full-fan rows have binary rank 29 by the earlier parity proof. Under either inventory, even cycles in the thin fibers must therefore supply at least three additional independent rows. This is a constraint on a hypothetical simultaneous realization; it is not a claim that the numerical inventory supplies those rows already.

## 3. Exact two-bit color multiplicities

Choose any two independent words of H. Write n10,n01,n11 for the counts of the three nonzero labels. They are supported on the eight exceptional apices. The three nonzero words of their span have weights

\[
n_{10}+n_{11},\quad n_{01}+n_{11},\quad n_{10}+n_{01}.
\]

Each is an even integer at least four, and n10+n01+n11≤8. The exact possibilities, up to permuting the three nonzero labels, are

\[
\boxed{(2,2,2),\quad(1,3,3),\quad(0,4,4),\quad(2,2,4).} \tag{3}
\]

The adjacent checker enumerates these inequalities directly. In particular at least six of the eight exceptional apices receive a nonzero label. An elementary proof of that lower bound is that the sum of the three displayed codeword weights is twice the size of their union support, and is at least twelve.

These conditions have an explicit binary solution. Partition B into two sets of four and take H0 spanned by their indicator vectors. Its nonzero weights are 4,4,8. Extend the two vectors by zero on A, and define

\[
W_0=\operatorname{span}\{1,h_1,h_2\}^{\perp}\subset\mathbb F_2^{37}.
\]

Then dim(W0)=34, its even-weight perpendicular code is H0, and it contains every full-fan support X\{a} for a in A. The color multiplicities are 29,4,4,0. Thus the binary rank, minimum-distance, full-fan, and color-count conditions are jointly consistent.

W0 is only an ambient binary space. This calculation does not show that the required even-cycle supports generate it, that all edge fibers partition the actual complete graphs, or that any Euclidean coordinates realize the relations.

## 4. Regrouping preserves the stronger obstruction

The quick four-fiber argument is specific to the first grouping, but the endpoint argument applies to both. The same per-apex scalar counts arise from this alternative profile for k=0,1,2:

| Fiber shape | Multiplicity |
|---|---:|
| C36 | k |
| C12 | 34−3k |
| C10 together with one disjoint two-edge path | 18 |
| C6 | 1 |

There are still eighteen two-edge path components, every cycle is even, and there are no C3 or C4 components. The profile has the same 630 edges, 612 degree-two fan vertices, energy 6894+864k, Phi=594, and clean-pair capacity 2241+432k as before. The checker computes these identities directly on the individual graphs.

Now eighteen fibers contain paths. The quick degree upper bound becomes 36 and no longer contradicts the required 35 incidences at v. Nevertheless, seventeen middle occurrences and one endpoint occurrence would force the repeated edge proved in section 2. Thus the minimum-distance-four conclusion and rank bound (2) still apply. The regrouped profile does not escape this obstruction.

The exact two-edge-path hypothesis remains essential. For example, K4 decomposes into the two three-edge paths 0-1-2-3 and 2-0-3-1. Each vertex is an endpoint exactly once, yet no cycle occurs. The present proof therefore supplies no automatic extension to arbitrary longer path components.

The rank/color reformulation is useful for tracking compatibility, and the endpoint argument constrains both redistributed profiles, but the explicit ambient binary code still meets all the derived conditions. Neither the original nor the regrouped inventory has been realized as a globally consistent coloring, and neither has been ruled out in full. No large search or SAT claim is involved.

## 5. Reproduction and status

Run `python verify_binary_label_assessment.py`. It checks the finite color-count list, the ambient binary-space construction, the Hamming-bound arithmetic, the forced repeated-edge endpoint calculation, and the exact regrouped individual-graph counts. The geometry and rank premises are the frozen `parity-fans/SATURATED_FAN_PARITY_CONSTRAINT.md` packet; its author and independent-review bytes are unchanged. The endpoint strengthening was identified during independent review and is included in this final author version.

This is an ordinary mathematical assessment with author checks. It preserves the distinction among scalar counts, binary compatibility, a globally consistent radius coloring, and a geometric configuration. The registered H3 remains open.
