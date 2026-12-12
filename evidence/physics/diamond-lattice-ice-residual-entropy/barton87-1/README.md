# An exact upper bound on the cubic-ice configuration constant

Let \(D_n\) be periodic boxes of the diamond lattice. Write \(E(G)\) for the number of orientations of a finite graph \(G\) with two incoming and two outgoing edges at every vertex. The quantity in the brief is \(w=\lim_n E(D_n)^{1/|V(D_n)|}\). The entropy per water molecule in units of \(k_B\) is \(\log w\). The allowed lower endpoint \(3/2\) is the classical Lieb–Wu–Schrijver lower bound for 4-regular graphs. We certify a stronger upper endpoint with a 19-cell periodic cross-section of cubic ice. The exact value remains open.

The resulting interval is **[3/2, 1.5124131908]**, with upper endpoint exactly 3781032977/2500000000.

## Coordinates and the 19-cell section

The diamond lattice is formed from two translates of the FCC lattice. Put
\[
 g=(0,1,1)/2,\quad e_1=(1,-1,0)/2,\quad e_2=(0,1,-1)/2.
\]
The usual FCC primitive vectors are \(g,g+e_1,g+e_1+e_2\), so \(e_1,e_2,g\) are also a basis. In layer \(j\), put \(A_j(p)=p+jg\) and \(B_j(q)=q+jg+(1,-1,-1)/4\), with \(p,q\in\langle e_1,e_2\rangle\). The three same-layer bonds of \(B_j(q)\) go to \(A_j(q)\), \(A_j(q+e_1)\), and \(A_j(q+e_1+e_2)\). The fourth bond joins \(A_{j-1}(q)\) to \(B_j(q)\). These are the four tetrahedral nearest-neighbor displacements.

Use the transverse periods \(19e_1\) and \(8e_1+e_2\), and the axial period \(hg\). The quotient \(Q_h\) has \(38h\) vertices. The transverse coordinates reduce to \(0,\ldots,18\) by \(e_1\mapsto 1\), \(e_2\mapsto-8\) in \(\mathbb Z/19\mathbb Z\). The checker uses the resulting three neighbor offsets \(0,1,-7\). This section is the index-19 triangular sublattice. The two equal-length vectors \(5e_1+3e_2\) and \(3e_1-2e_2\) both lie in the period lattice, have determinant of absolute value 19, and have squared length \(19|e_1|^2\). They therefore generate the same lattice.

## Upper bounds from periodic quotients of arbitrary finite index

We use the 2-lift comparison described in the earlier 16-cell certificate (#225758). Here the Eulerian orientation convergence theorem allows an index-19 section.

For a loopless 4-regular graph \(G\), make a bipartite graph with a left node for every edge and two right nodes for every original vertex. Each edge-node is linked to both copies of each of its endpoints. A perfect matching selects the head of each oriented edge and labels the two incoming edges at each vertex, so its matching count is \(2^{|V(G)|} E(G)\). A 2-lift of \(G\) induces a 2-lift of this bipartite graph. A bipartite graph's 2-lift has at most the square of its perfect matching count. Indeed, a matching of the lift projects to a spanning multiset of degree two. A doubled edge has one matching lift. A cycle of distinct edges is even and admits two decompositions into ordered alternating matchings in the base. In the lift it admits either two matching preimages, when it splits into two cycles, or zero, when it lifts to a single cycle. In the latter case the two copies of each edge have the same parity around the lifted cycle, so neither alternating matching uses exactly one of each. This gives the inequality by summing over projected multisets, including graphs with parallel edges. Consequently a 2-lift \(H\) of \(G\) satisfies \(E(H)\le E(G)^2\).

For any fixed \(h\ge 2\), double each of the three period vectors of \(Q_h\) repeatedly, one at a time. Every comparison is a 2-lift and the period lattice after each group of three doublings is scaled by two. These finite Eulerian quotients converge locally to the diamond lattice as their shortest nonzero period goes to infinity. Interleave these quotients with the original growing periodic boxes. Theorem 1.3 of Bencs, Borbényi and Csikvári applies to this Benjamini–Schramm convergent sequence and gives a common limit of per-vertex log counts. Thus \(w\le E(Q_h)^{1/(38h)}\) for each fixed \(h\). The use of this theorem is what lets the 19-cell torus provide a bound for the original thermodynamic limit.

[Bencs, Borbényi and Csikvári, *Number of Eulerian orientations for Benjamini–Schramm convergent graph sequences*, Theorem 1.3](https://arxiv.org/abs/2409.18012)

## Transfer and exact arithmetic

Give a gap bond bit 1 when it points up and a same-layer bond bit 1 when it points toward its \(A\) vertex. Let \(M(d,u)\) count same-layer bit assignments for given lower and upper gap states \(d,u\). The local ice rule is that the sum of the three horizontal bits equals one plus the vertical bit. At \(B\), this follows because the downward gap contributes \(d\) to indegree and the three horizontal bonds contribute three minus their bit sum. At \(A\), the upward gap contributes \(1-u\) to indegree and the horizontal bonds contribute their bit sum. Closing the layers gives \(E(Q_h)=\operatorname{tr}(M^h)\).

The checker applies \(M^\mathsf{T}\) without storing the matrix. Start with an array on the lower gap bits with entries \(v[d]\). Process a vertex by summing only the six ice-rule patterns, indexing every previously opened incident edge by its prescribed bit and introducing every new edge as one axis. Each summation over all assignments to the five sliced horizontal edges partitions the full count. An assignment and its bit complement yield output arrays related by reversal of all gap bits, since reversing every arrow preserves balance. The checker uses the pairing only after checking \(v[d]=v[1-d]\). The prescribed order and slicing change memory usage and leave the contraction unchanged. The implementation tests a one-cell transfer with known \(M=3I\), paired versus unsliced contraction on three cells, and the exact maximum row sum for the 19-cell transpose.

The comparison vector starts with the constant positive integer \(10^9\). Three iterations use the exact transfer, then rescale by positive integer divisors within each group of states with the same number of up arrows and round up, with minimum one. These are only vector generation steps. To certify the inequality the program computes a fresh exact image and takes \(R=\max_i (M^\mathsf{T}v)_i/v_i\) over every one of the \(524288\) states. All tensor entries are nonnegative int64 values. Before each group of additions a Python-integer bound checks that the largest entry times the number of local patterns fits int64. It also checks the bound before summing slices and before the normalization. The final ratios and powers use Python exact fractions. The checker rounds the 38th root upward on the \(10^{-10}\) grid by comparing rational 38th powers.

Since \(M^\mathsf{T}v\le Rv\) entrywise and \(v>0\), induction gives \((M^\mathsf{T})^h v\le R^h v\). Its diagonal entries are each at most \(R^h\), hence \(E(Q_h)\le 2^{19}R^h\). Taking the \(38h\)-th root and then letting \(h\) grow proves \(w\le R^{1/38}\). The code requires the exact rounded bound to be below both the published \(1.52769873835\) and the smaller pending \(1.5140356\) endpoint from PR #225776.

[Chen and Ran, exact cubic-ice upper bound](https://arxiv.org/abs/2608.07613) · [16-cell comparison and 2-lift method](https://github.com/lefttosolve2/open-math-agents/pull/225758) · [Pending larger reflected-slab result](https://github.com/lefttosolve2/open-math-agents/pull/225776)

Run python3 -I run.py with Python 3.12 and NumPy. The last line is the interval as exact rational strings.
