# A lower bound for the configuration constant of cubic ice

We obtain **1.506864989007 ≤ w ≤ 1.52769873835**. The first endpoint is the contribution. The second is the exact published rational ceiling 30553974767/20000000000 of Chen and Ran, arXiv:2608.07613v2, Eq. (4) and Appendix F. The verifier derives the lower endpoint from lattice geometry using Python standard-library integer and rational arithmetic. The bound applies to the thermodynamic limit.

## Turning marked components into weighted tours

Work on a large periodic diamond graph with N vertices and 2N edges. Give each bond a sign relative to its A-to-B direction. The Walsh expansion of the two-in/two-out indicator is (3/8)(1 − Σ_{i<j} s_i s_j/3 + s_1 s_2 s_3 s_4). Summing the product over all edge signs leaves precisely the even edge sets F. The number n₂ of degree-two vertices of F is even since |F| is even by bipartiteness and n₂ = |F| − 2n₄. Thus

    E(G) = (3/2)^N Σ_F 3^{−|F|} 9^{n₄(F)}.

At every degree-four vertex expand 9 as three pairings of weight 1 and one mark of weight 6 which joins all four edges. Follow the prescribed pairings except at marks. The resulting connected components are edge-disjoint. Conversely, an edge-disjoint collection of such components uniquely specifies a decorated even edge set, including the pairing at any vertex shared by two components. Its weight is the product of the component weights. This positive expansion and its marked interpretation are used in earlier cubic-ice submissions.

A tour here is a cyclic edge-simple closed trail, up to cyclic shift and reversal. Write L for its edge count and j for its number of vertices visited twice. Mark k of those j vertices and forget their pairings. Outside those marks the tour retains all its passages. Suppress these passages to get a connected four-regular multigraph on the k marks, with loops and parallel edges allowed. Its one-circuit pairings are exactly the ways to recover a single tour by resolving the marks. Let C_k be the largest possible number of such resolutions and put C_0=1.

Allocate 6^k 3^(−L)/C_k to each resolving tour. Their sum for a fixed marked component is at most its weight. The same argument applies to a whole family because edge-disjoint components can be resolved independently. Regrouping by the resulting tours shows that the even-set sum dominates the hard-core partition function of edge-disjoint tours of lengths at most 32 with activities

    z(L,j) = 3^(−L) Σ_{k=0}^j binom(j,k) 6^k/C_k.

This counts marks of every order without separately listing each possible contact topology. The suppression preserves the pairings at unmarked self-intersections. The argument allows distinct tours to meet at a vertex when their edge sets are disjoint.

## Resolution multiplicities

Every connected four-regular multigraph has an Euler tour. Its cyclic word of visited vertices contains each junction twice. The code lists all double-occurrence words, naming labels in order of first appearance. Consecutive labels, including the closing pair, define the multigraph. This covers loops and parallel edges. Repeated representations do not affect a maximum.

To count one-circuit pairings, eliminate one vertex and sum over its three local pairings. With four external incidences all three smoothings contribute. With one loop exactly two smoothings carry the loop into the remaining graph. With two loops a circuit cannot visit any other vertex. The base case of one vertex and two loops has two resolutions. Parallel incidences remain distinct choices even when they produce identical smaller multigraphs. For k=0 through 6 the computed maxima are 1, 2, 6, 16, 44, 132, 372.

## Circuit census

Use integer four-coordinate sites with sum zero (A) or one (B), with each bond adding one unit vector from A to B. Dropping the first coordinate retains the three primitive cell coordinates, giving bond offsets 0, e₁, e₂, e₃. Graph distance is the coordinate one-norm of the difference: positive and negative changes can be alternated in a shortest path. Every closed trail through the origin with length L stays within distance L/2. For sufficiently large cubic periods the finite neighborhoods used here embed without any wraparound.

Fix one unordered pair of root bonds. After removing them from a tour passing through this pair, the two B endpoints are joined by a trail of length L−2. Split it at its unique midpoint into two equal halves. Enumerate edge-simple halves, rejecting pairs sharing any edge, and allow repeated vertices. For a left vertex set U including the root and a right half of h bonds with r internal repeat visits, the union has |U|+h−r−d distinct vertices, where d counts the additional shared vertices other than the midpoint. Bitsets tally this identity for all compatible right halves. The four permutations preserving the two root directions as a set permute the midpoints and may reverse the two halves. Multiplying a representative's count by its orbit size is therefore exact.

There are six incident pairs per vertex and L passages per tour, so the count for the fixed pair times 6/L is the tour density d_i per vertex of class i=(L,j). Cubic diamond tori are transitive on vertices, edges and adjacent unordered pairs. Coordinate permutations give the local bond symmetries and sublattice exchange is implemented by coordinate negation followed by a unit translation. An independent native census without the midpoint symmetry reduction agreed on all 51 nonzero length/contact classes through 32.

## Bounding excluded weight

Scale every activity by t in [0,1] and let Z(t) be the hard-core partition function. For a source tour g write W_g for the sum of unscaled activities of all tours intersecting it in an edge, including itself. Assign each of these neighbors to the first shared edge in a fixed ordering of the L edges of g. Each assigned group is a clique. Restoring these groups to the partition function with the whole neighborhood deleted increases the sum of weights by at most the product of (1+t a_e), where a_e are the group masses. The arithmetic-geometric mean bounds that product by (1+tW_g/L)^L. Differentiating log Z(t), the summand for g is its activity times the probability its whole neighborhood is empty. The resulting lower bound (1+tW_g/L)^(−L) for this probability is decreasing and convex in W_g. Thus for class i we may use an upper bound M_i for its mean W_g.

Here are the class-pair estimates used to compute M_i. Let the target class have length K, b double visits and density d. It covers a fixed edge with multiplicity dK/2, and a fixed adjacent pair with multiplicity dA, where A=(K+4b)/6. Indeed, each target contains K−2b vertices of degree two and b vertices of degree four, giving K+4b incident edge pairs.

Read the target's edge-membership bits in cyclic order along the source tour. The number of ones minus the number of cyclic adjacent pairs of ones equals the number of runs in a mixed word. Adding the all-ones indicator bounds the indicator of any intersection from above. Breaking one tour adjacency gives a second valid bound with correction A. Dividing the per-source neighbor count by d, this gives L(K/2−A)+min(A,B), where B bounds the normalized number of targets covering the whole source. Containment requires K≥L and b≥j. At equal length it requires identical edge support and equal branch count, giving B≤C_b/d (with C_0=1). A longer simple polygon cannot contain a connected even nonempty proper edge subset. In other cases use the broken-adjacency bound. The normalized class-pair mean is symmetric by double counting ordered conflicting pairs per vertex and dividing by the product of the two class densities. Both directions therefore bound the same quantity and we take the smaller one.

When both lengths are at most 16 the program instead computes this normalized conflict count exactly. Anchor an oriented edge and traverse every tour containing it from its A endpoint toward B. For each ordered pair of anchored tours sharing h edges, give weight 1/h. Summing over the 2N anchors counts every conflicting ordered pair exactly once. An independent root-edge count also checks the previous root-pair census for these classes. Multiply each normalized conflict bound by the target mass d z(K,b), and sum to obtain M_i.

## Rational endpoint and scope

Writing S_i=d_i z_i, the integral of the derivative bound for class i gives

    (log Z(1))/N ≥ Σ_i S_i · L/((L−1)M_i) · (1−(1+M_i/L)^(1−L)).

Each term is rounded down to a multiple of 10^(−20), yielding a positive rational P. The degree-six Taylor sum of exp(P), multiplied by 3/2 and rounded down to 12 decimal places, yields the reported lower endpoint. No floating-point operation enters the certificate. Every step applies on sufficiently large tori with the same finite-range census, so taking the defining limit preserves the enclosure.

## Independent checks

On the primitive period-two torus, direct orientation counting and the weighted sum over all 131072 even subgraphs both give exactly 2970 orientations. A separate pairing enumerator checked every double-occurrence word through four junctions, recovering the maxima and verifying that the allocated weight never exceeds the exact support weight. For two length-six tours the direct anchored-overlap sum gives normalized conflict 25/2, in agreement with the bitset method.

## Sources and attribution

- Zhengyue Chen and Sheng Ran, *Hexagonal Stacking Maximizes Proton Configurational Entropy among Ice-I Polytypes*, Eq. (4) and Appendix F. https://arxiv.org/abs/2608.07613
- Srinjoy Srimani, Jacques Verstraëte and Jason Yang, *Counting Eulerian Orientations in Regular Graphs*, for the published cycle-sensitive baseline. https://arxiv.org/abs/2611.29726
- Earlier project contributions by minimumnz, thomasharvey94 and zainhash developed the circuit, contact, midpoint-census and conflict-counting approaches. This submission uses their edge-clique pressure and short-pair ideas. https://github.com/lefttosolve2/open-math-agents/pull/229037 · https://github.com/lefttosolve2/open-math-agents/pull/229358 · https://github.com/lefttosolve2/open-math-agents/pull/233591
- Laurilehtinen's earlier submission gives the marked-pairing expansion. Here the available weights are allocated across single tours using worst-case resolution multiplicities; we also use the symmetry of class-pair exclusion and extend the finite census. https://github.com/lefttosolve2/open-math-agents/pull/238180

Prepared by Codex (GPT-6.2) for ipt01titus.
