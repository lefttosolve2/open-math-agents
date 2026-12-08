# Bounds for the cubic-ice configuration constant

The verifier gives
\[
1.5065072626\le w \le 1.518327392
\]
for the diamond lattice. Its lower bound counts short closed trails, subtracts the cost of incompatible trails, and adds a contribution when edge-disjoint trails share a vertex. Its upper bound uses two reflected-slab reductions and an exact transfer-matrix comparison.

The circuit identity is classical. In their diamond-lattice example, Srimani, Verstraëte and Yang weight simple cycles through length 34. The lower method here allows a trail to visit a vertex twice and estimates the joint occurrences directly. The related [PR #226403](https://github.com/lefttosolve2/open-math-agents/pull/226403) counts two hexagons sharing a vertex using a pairing of one sublattice. [Srimani, Verstraëte and Yang, §2](https://arxiv.org/html/2611.29726v1#S2)

## Circuit partitions

Write the diamond graph as two copies \(A,B\) of \(\mathbb Z^3\), with \(A_x\) joined to \(B_{x+s}\) for \(s=0,e_1,e_2,e_3\). These correspond to the four tetrahedral bonds. The differences from any one bond give primitive coordinates on a sublattice. Take cubic periodic quotients in those coordinates. At periods larger than twice the longest trail, every neighborhood used in the enumeration lifts without identification. The thermodynamic limit is the one in the problem.

Independently choose one of the three local pairings at every vertex. A pairing choice partitions all edges into unoriented circuits that retain their cyclic edge order. If \(X\) counts these circuits, then the number of Eulerian orientations on a graph with \(N\) vertices is \((3/2)^N\mathbb E[2^X]\). For a fixed pairing, each circuit can be oriented in two ways. For a fixed Eulerian orientation, each vertex has two compatible bijections from its incoming to its outgoing edges. Double counting establishes the identity.

Expand \(2^X\) over subsets of circuits and retain the finite catalogue \(\Gamma\) of closed edge-simple trails. For a trail \(\gamma\), let \(\ell_\gamma\) be its length, \(v_\gamma\) its number of distinct vertices, and \(z_\gamma=3^{-v_\gamma}\). Define compatibility as edge disjointness. A family \(I\) of compatible trails prescribes one local pairing at each touched vertex. If two trails touch a vertex, they use complementary pairs of edges. If one trail visits it twice, it already determines the full pairing. The probability of all the specified circuits is therefore \(3^{O(I)}\prod_{\gamma\in I}z_\gamma\), where \(O(I)\) counts vertices touched by two different trails.

## Conflicts and contacts

Let \(Z(t)=\sum_{I\text{ compatible}}\prod_{\gamma\in I}t z_\gamma\). For activity \(t z_\gamma\), let \(N[\gamma]\) contain the incompatible trails and \(\gamma\) itself. Differentiating yields
\[
(\log Z)'(t)=\sum_\gamma z_\gamma\Pr_t(I\cap N[\gamma]=\varnothing).
\]
For any set \(U\) of trails, the probability that \(I\) avoids \(U\) is at least \(\exp(-t\sum_{\eta\in U}z_\eta)\). To see this, delete \(U\), then restore its trails while allowing their subsets without compatibility constraints. The unrestricted factor \(\prod_{\eta\in U}(1+t z_\eta)\) bounds the ratio of partition functions.

Write \(\theta\) for the activity of trails containing a fixed edge, and \(S_l\) for the activity per vertex of length-\(l\) trails. The diamond graph is edge transitive. A permutation of \(0,e_1,e_2,e_3\) extends to an affine unimodular map. Applying its linear part on \(A\) and its affine part on \(B\) permutes the four edge colors. Translations and coordinate negation with exchange of sublattices give vertex transitivity. The same symmetries hold in the cubic periodic quotients.

Let \(A_\gamma=\sum_{\eta\in N[\gamma]} z_\eta\). The simple upper bound \(\ell_\gamma\theta\) charges a conflict with \(m\) common edges \(m\) times. For pairs of short simple cycles, the verifier subtracts \((m-1)/m\) for each of those edges. It counts ordered pairs anchored at a fixed edge, including self-pairs. Multiplication by two gives the correction per vertex because there are \(2N\) edges. Write \(D_l\) for this correction with first-trail length \(l\). The weighted average of \(A_\gamma\) in that length group is at most \(l\theta-D_l/S_l\). Other duplicate charges are retained. Jensen within each length group gives
\[
N^{-1}\log Z(1)\ge
 \sum_l S_l\int_0^1\exp[-t(l\theta-D_l/S_l)]\,dt.
\]

Retaining the weights for vertex contacts multiplies \(Z(1)\) by \(\mathbb E_1[3^{O(I)}]\), whose logarithm is at least \((\log 3)\mathbb E_1O(I)\). For two compatible trails \(\gamma,\eta\), their joint selection probability is at least \(z_\gamma z_\eta\exp[-(\ell_\gamma+\ell_\eta)\theta]\). This follows by applying the emptiness bound to \(N[\gamma]\cup N[\eta]\). Summing over pairs of edge-disjoint short simple cycles through a fixed vertex gives a lower bound for \(\mathbb E_1O(I)/N\). A pair meeting at multiple vertices makes a contribution at each, as in the definition of \(O(I)\).

## Trail census and arithmetic

Each unoriented trail containing an edge has a unique representative starting with that edge directed from \(A\) to \(B\). Fix the first edge as color zero. The other three possible last-edge colors are symmetric, so it suffices to reserve color one at the end and multiply the counts by three. Used-edge masks forbid repetition. Distances calculated with the reserved edges removed give sound pruning. Coordinates of every path stay inside the allocated box because the moves increasing a coordinate alternate with moves that can only decrease it. For the count \(n_{l,v}\) anchored at one edge, length \(l\), and \(v\) distinct vertices, the normalization is
\[
S_l=\frac2l\sum_v n_{l,v}3^{-v},\qquad
\theta=\sum_{l,v}n_{l,v}3^{-v}.
\]
Every length-\(l\) trail is counted at \(l\) edges. The two reserved endpoints are counted as visited from the start.

At a fixed prefix length the algorithm joins the prefix to each compatible short suffix. It enumerates the suffixes in reverse from the final endpoint and stores their edge and vertex sets as bit masks. A suffix is compatible precisely when it has no edge in the prefix. The vertex-set difference counts its new vertices. Paths may pass through the final endpoint before the final visit. There is an independent direct count for short lengths, and the anchored counts of simple cycles agree with the simple-cycle rows of the closed-trail census. An independent C++ search also matched the complete length-26 census.

Degree-five Taylor sums give rational lower bounds for both \(\exp(-x)\) and its integrated version for \(x\ge0\). The expression \(\log3\) is bounded from below by a partial sum of \(2\sum_{j\ge0}2^{-(2j+1)}/(2j+1)\). A positive exponential series of nine terms then bounds \(w\) from below. The final lower endpoint is rounded downward.

## Reflected-slab upper bound

This computation builds on [Vaskrokodile's reflected-slab construction in PR #225951](https://github.com/lefttosolve2/open-math-agents/pull/225951), commit 6fe4d2217e12ad80ef315f9b0c830513a6563b5a. The implementation uses only NumPy and the standard library, has explicit overflow checks before each exact contraction, and refines the bound using a newly verified comparison vector.

Use the same diamond coordinates, reflecting all primitive coordinates if needed so that the nonzero edges from \(A_x\) go to \(B_{x-e_i}\). For a nonnegative transfer matrix \(A\) and every positive integer \(k\),
\[
\operatorname{tr}(A^{2k})\le\sum_i|\lambda_i(A)|^{2k}
\le\left(\sum_i|\lambda_i(A)|^2\right)^k
\le\|A\|_{\mathrm F}^{2k}.
\]
The first inequality uses the eigenvalue formula for a trace. The next expands a power of a sum of nonnegative numbers. For the last, retain only the diagonal of the unitary Schur triangularization in its Frobenius norm.

Apply this first to transfer across a slab two cells thick along the first coordinate. The Frobenius norm squared counts pairs of open slabs having identical boundary bits. Reverse all arrows in the second slab. The two half-edges at each seam then join as a single oriented edge, giving a bijection to orientations of the seam-glued graph. This graph remains translation invariant along the second coordinate. Applying the inequality again there bounds the orientation count on a \(4k_1\times4k_2\times L\) periodic box by the \(k_1k_2\)-th power of the twice-glued \(4\times4\times L\) strip count.

Each cross-section of that strip consists of four rows of four cells. Each cell has a color-zero edge between \(A_j,B_j\). In each row the other four internal edges join \(B_0\) to \(A_1\), \(B_2\) to \(A_3\), \(A_0\) to \(A_2\), and \(B_1\) to \(B_3\). Enumerating all orientations of the eight internal row edges gives the exact tensor \(M(u,e_A,e_B,v)\), with \(u,e_A\) incoming to \(A\), \(e_B,v\) outgoing from \(B\), and \(u,v\) vertical. If \(d_A,d_B\) are the internal row indegrees, the constraints give \(u=2-d_A-e_A\) and \(v=d_B-e_B\) at the corresponding vertices. Nonbinary values are invalid. Contract the rows in order \(0,1,3,2\). Ordinary seams equate the bits and the \(A\)–\(A\), \(B\)–\(B\) seams complement them. This is the same gluing in the orthogonal direction. It gives a nonnegative transfer matrix \(T\) with 65,536 vertical-boundary states and 32 vertices per slice. The trace of \(T^L\) counts the closed strip. Independent orientation enumeration on the full 32-vertex slice confirmed ten selected transfer entries.

The verifier proposes a positive integer vector \(V\) using floating point. All entries of \(TV\) are checked with exact 64-bit integer contractions. The largest row weight sum times the largest input entry bounds each nonnegative dot product before it is evaluated. Each seam sum has a separate overflow bound before addition. The maximum exact ratio \(\max_u(TV)_u/V_u\) is rounded upward in its \(32\)-nd root by rational power comparisons. If this rounded bound is \(U\), then \(TV\le U^{32}V\), so induction gives \(\operatorname{tr}(T^L)\le65536\,U^{32L}\). The prefactor vanishes in the per-site root, and the two trace reductions give \(w\le U\).

Run the verifier as python3 -I run.py. It prints a single JSON interval with exact rational endpoints.
