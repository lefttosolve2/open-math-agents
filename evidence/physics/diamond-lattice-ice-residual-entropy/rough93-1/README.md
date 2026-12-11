# Cubic ice Ic on the diamond lattice

The enclosure for the configuration constant per oxygen is **1.506770583966 ≤ w ≤ 1.510455826**. The 31-bond upper certificate adapts [PR #240850 by SimonkingCat](https://github.com/lefttosolve2/open-math-agents/pull/240850) at cbee25bb45bb289638c0698f75c8aa9de4f40f45. The lower pressure calculation adapts [PR #248836 by ipt01titus](https://github.com/lefttosolve2/open-math-agents/pull/248836) at 8f6368d2c4fbf251612eeaa31fc692136e814277. Both sources are Apache-2.0.

## 1. Reduction to a helix

Write $E(G)$ for the number of orientations with equal in- and out-degrees at every vertex. We use periodic diamond graphs with vertices $A_x,B_x$ for $x\in(\mathbb Z/n\mathbb Z)^3$ and edges from $A_x$ to $B_{x+s}$ for $s=0,e_1,e_2,e_3$. There are $N=2n^3$ vertices. We use the existence of the periodic limit in the question.

### A counting proof of the double-cover bound

For a graph double cover, each base edge has two lifts joining corresponding or crossed sheets. Compare a balanced orientation upstairs with a pair of balanced orientations on two disjoint copies of the base.

Project the two arrows on each base edge, and fix which pairs agree and their common directions. Each disagreeing pair contributes exactly one arrival in total at each endpoint across its two sheets. Consequently the agreeing edges alone must be balanced on the base. At a vertex with $2j$ remaining incident edges, the arrows on these edges at sheet zero must have $j$ arrivals and $j$ departures. The opposite directions at sheet one are then determined.

Mark a pairing of these arrivals with departures at each sheet-zero vertex. Each admissible orientation has exactly $\prod_v j_v!$ markings. Conversely, a fixed set of undirected local pairings decomposes the remaining edges into circuits. On a circuit the first arrow incidence determines all others, by flipping at each pairing and transporting across each edge according to its sheet switch. There are at most two consistent choices per circuit. For the disjoint double cover there are exactly two, the two circuit directions. Dividing by the common marking factor and summing over the agreement data gives

$$E(\widetilde G)\le E(G)^2.$$

This argument includes vertices with no remaining edges.

### Periods and limits

For $M=2^r>30$ take the homomorphism $\phi(x)=4x_1+5x_2+30x_3$ modulo $M$. It is onto, since $5-4=1$. The helical graph $H_M$ has sites $A_t,B_t$ modulo $M$ and offsets $0,4,5,30$. For any $n=2^s$ with $s\ge r$, the map on the cubic torus factors through $\phi$. Its kernel has order $2^{3s-r}$. A finite abelian 2-group has a subgroup chain with successive indices two. Taking the corresponding translation quotients gives a tower of graph double covers from the cubic torus down to $H_M$. The two sublattices and the four edge labels are preserved, so each step is a cover. Thus for each fixed $M$,

$$w\le E(H_M)^{1/(2M)}$$

by letting $s$ tend to infinity. The second limit, in $M$, is taken after the transfer bound below.

## 2. A compressed cut with 31 bonds

At time $t$ process $A_t$ and $B'_t=B_{t+4}$. Edges going to later cells have delays 4 from $B'$ to $A$, and 1 and 26 from $A$ to $B'$. A bit is one for an arrow pointing forward in time. Within a cell write $e=1$ for an arrow from $B'_t$ to $A_t$.

A state consists of a four-bit queue $i$ with head $x$, a 25-bit queue with head $y$, and a trit $z$. The trit counts the two forward arrows sent from the preceding $A$ cell. Their individual values are first needed now. Let $Y$ be the bit on its longer edge, so that $z-Y$ arrives on the short edge. Append $Y$ to the 25-bit queue, accounting for the remaining 25 steps of the long delay.

For each $e,Y\in\{0,1\}$ with $z-Y\in\{0,1\}$, the ice rule gives the new trit and the new bit appended to the four-bit queue,

$$Z=x+e,\qquad X=y+z-Y-e.$$

Keep the choice if $X\in\{0,1\}$. In fact $A_t$ has $x+e$ arrivals on its first two edges and $2-Z$ on the other two. At $B'_t$ the two earlier arrivals contribute $y+z-Y$ and the remaining edges contribute $2-X-e$.

This gives the nonnegative transfer matrix $T$ with rows indexed by current states and columns by successors. Each admissible choice contributes one. There is no extra multiplicity for $z=1$. Its two possible splits are enumerated when the short edge arrives. Every indexed periodic walk reconstructs all arrows uniquely and conversely, since the queues record the corresponding finite histories. There is no division by the period. In particular $E(H_M)=\operatorname{Tr}(T^M)$.

The conserved flux $K$ is the sum of the bits and the trit, since $X+Y+Z=x+y+z$. Reversing all arrows pairs $K$ with $31-K$. The dimension for $K=k$ is

$$n_k=\sum_{z=0}^2\binom{29}{k-z}.$$

The verifier checks every row for $k=0,\ldots,15$, a total of 805,306,368 rows. The largest sector contains 222,981,435 rows. No assumption about the sector of maximal spectral radius is needed.

## 3. Exact upper certificate and numerical safeguards

The target multiplier is $\mu=22814768/10000000$. For each sector the final test is

$$10^7 T_k q \le 22814768 q,\qquad q_i\in\mathbb Z_{>0}.$$

For such a vector, the nonnegative matrix similar to $T_k$ by diagonal scaling with $q$ has row sums at most $\mu$. Its $M$th power has row sums at most $\mu^M$. Summing the traces, including the complementary sectors, gives

$$
 E(H_M)\le 3\cdot 2^{29}\mu^M,\qquad
 w\le\sqrt{\mu}\le 1.510455826.
$$

The fixed prefactor disappears as $M$ tends to infinity through powers of two. The last comparison is by squaring in integers.

### How the code enumerates the rows

In layout $t$, fix the four-bit word, the trit and the population $p$ of the first $t$ long bits. The block has $\binom{t}{p}$ rows in ordinary lexicographic order and $\binom{25-t}{q'}$ columns in lexicographic order of the **reversed** suffix, where $q'$ is the remaining population. Each physical word occurs exactly once.

To evaluate a current word $yuv$ in layout $t+1$, read its successors $uvY$ in layout $t$, where $u$ has length $t$. Prefixing $y$ selects a contiguous row range. Appending $Y$ selects a contiguous column range because the suffix order is reversed. In a list of weight $j$ and length $b$ the leading-zero slice has length $\binom{b-1}{j}$. This gives both offsets in §2's transition rule as implemented by `plan`. The rectangles partition the output. Exhausting the two binary choices in the rule gives between one and three summands per row.

After 25 steps the search reorders the long words by bit reversal. For the exact test only the step from layout 0 to 1 is used. To match each result to its denominator, the current head $y$ is the least significant bit in layout 0. Filtering this list by that bit leaves exactly the reverse-suffix order in layout 1. The parity table is computed by ranking ordinary integers of a given population. A leading one skips the entire leading-zero slice. Complementation reverses this order and flips the final bit. All ranks and offsets in these lookup tables are below $2^{25}$.

### What is trusted

Single-precision power iterations and clipping propose a vector. No convergence estimate or floating-point value enters the inequality. The verifier checks $1\le q_i\le\lfloor(2^{32}-1)/3\rfloor$, so each row sum fits in an unsigned 32-bit word. Both sides of the comparison and the upward repair numerator are below $2^{32}\cdot 22814774<2^{64}$. Each pass first computes the whole product into a separate buffer. If any row fails, its entry is increased to $\lceil (T_k q)_i/\mu\rceil$. This pass cannot certify the vector. A new full pass must succeed with zero changes, otherwise the program stops without a claim. The two main buffers are reused across sectors.


## Lower certificate

The full tour census stops at length 24. For longer tours, the two-crossing census uses half-space paths of length at most 18, so the longest selected tour has length 38. These restrictions retain a subset of the original admissible tours. The original pressure and overlap inequalities are evaluated on the retained family with exact rational arithmetic. The upper comparison still uses all sectors of the 31-bond cut.

## From ice configurations to weighted tours

Let N be the number of vertices of a sufficiently large periodic diamond graph. Relative to the A-to-B direction each bond carries a sign. The Fourier expansion of the two-of-four indicator is
`(3/8)(1 − Σ_{i<j} s_i s_j/3 + s_1 s_2 s_3 s_4)`. Summing the product over signs retains the even edge sets F. The number of their degree-two vertices is even, since |F| is even by bipartiteness. With j(F) degree-four vertices the ice count therefore equals

    E = (3/2)^N Σ_F 3^(−|F|) 9^j(F).

At a degree-four vertex write 9 as three pairings of weight 1 and one mark of weight 6 joining all four incident edges. With these connections each F decomposes into edge-disjoint connected decorated components. Conversely such a family specifies F and its decorations, even when two components meet at a vertex. Resolve every mark of a component so that it becomes one cyclic edge-simple tour. A tour identifies its two directions and all cyclic shifts. Every connected component admits a resolution, by an Euler traversal after suppressing its prescribed pairings. Dividing the component's weight equally among its single-tour resolutions gives a hard-core gas of tours, incompatible when they share an edge. Any reduction in these nonnegative allocated activities gives a lower bound for E/(3/2)^N. This follows by distributing the weights in each family independently before summing.

For a tour of L edges with j vertices visited twice, let C_r bound the number of single-tour resolutions when r of those vertices are marked. Suppressing the unmarked passages yields a connected four-regular multigraph on the marks. An Euler traversal gives a cyclic word in which every vertex appears twice. The program generates every such word up to relabeling and counts connected resolutions by smoothing a vertex in the three possible ways. If that vertex has a loop, precisely two pairings connect the loop to its other two edges. A separate component cannot contribute a spanning tour. One vertex with two loops has two resolutions. This gives bounds C_0 through C_6 of 1, 2, 6, 16, 44, 132, 372. For r>6 first smooth r−6 vertices in all ways. A choice that can still yield one tour leaves a connected kernel on six marks. Thus C_r ≤ 3^(r−6) C_6.

Put F(j) = Σ_{r=0}^j binom(j,r) 6^r/C_r. Every tour permits activity at least F(j)/3^L. The numerator sums over possible mark sets. The expansion and the short-tour census build on the [marked-component construction](https://github.com/lefttosolve2/open-math-agents/pull/238180) and [kernel allocation](https://github.com/lefttosolve2/open-math-agents/pull/240691).

## Counting longer tours once

Represent A and B sites by integer four-vectors of sum 0 and 1, respectively. A bond adds one coordinate vector from A to B. The height H(x)=x₀+x₁−x₂−x₃ changes by one on each bond. A half-integer level is eligible for a given tour when exactly two of its bonds cross that level and both resulting paths, with the crossing bonds removed, have at most M=22 edges. The verifier counts tours of each even length 34 through 46 that have an eligible level. It chooses the lowest such level.

Anchor one upward crossing at 0→e₀. If the upper and lower paths have k and n edges, L=k+n+2. Both lengths are even. Each path is an edge-simple walk confined to its closed half-space, starts and ends on the boundary layer, and may revisit vertices. The two half-spaces are disjoint. Thus matching two such paths to a second, distinct crossing edge produces an edge-simple tour. Its numbers of repeated visits on the two paths add, since their vertex sets are disjoint.

Here is the endpoint match used by the program. Write R(x₀,x₁,x₂,x₃)=(x₂,x₃,x₀,x₁). Generate prototype walks starting at 0 with H≥0. An upper prototype ending at u corresponds to the endpoint e₀−Ru of the upper path, and a lower prototype ending at v corresponds to Rv. At this B endpoint the descending crossing subtracts e₀ or e₁. Consequently v equals −u or e₂−e₃−u. When u=0 the first choice reuses the anchor and is discarded. The census includes paths of length zero. Swapping coordinates 0 and 1 accounts for the two possible initial upward directions.

To select the lowest cut, record the number U_s of upward crossings of level s+1/2 by the lower prototype. A deeper level of the actual tour has exactly two crossings precisely when U_s=1. The path beyond that level has f_s=2 Σ_{j>s} U_j internal edges. Its complementary path has L−2−f_s. Here f_s<n≤M, hence a deeper eligible cut exists exactly when some such f_s≥L−2−M. The verifier discards that case. The sentinel for absence of a two-crossing level is handled separately, including when L−2−M is negative.

Each eligible tour now has precisely two choices of anchor on its chosen cut. There are 2N upward-oriented bonds. Translations, permutations preserving H, and a sublattice swap composed with a permutation reversing H are transitive on them. Therefore the number of accepted path matches at the fixed anchor equals the number of selected tours **per vertex**. This normalization also holds separately for each pair of path contact counts.

If the two paths have j and k repeated visits, the tour permits activity F(j)F(k)/3^L. For fixed mark sets, a one-tour resolution must join the two cut stubs on each side in one trail covering that side. The choices on opposite sides are independent. Joining each side's two stubs artificially gives the single-circuit resolution problem on its own marks, including the deterministic case of zero marks. This bounds the number of resolutions by the product of the two kernel bounds and proves the claimed activity by summing over mark sets.

For long tours set the activity to this value if selected, and to zero otherwise. Average the assignment over all coordinate permutations and sublattice exchange. Every assignment in the average is bounded by the same tour's actual allocated activity, so the average is admissible. It is invariant on edges and incident unordered edge pairs. The total activity per vertex S_i of class i=(L,j) is exactly the sum computed from the path matches. The largest assigned activity before averaging, c_i, also bounds each activity after averaging. These two numbers suffice for the pressure estimate. For L≤32 use the invariant activity F(j)/3^L on every tour.

The full short census fixes a pair of root bonds, splits the remaining path at its midpoint, and counts pairs of halves with disjoint edge sets. Vertex bitsets tally double visits. There are six possible incident pairs per vertex and L passages per tour, giving the factor 6/L. The subgroup preserving the two root directions reduces equivalent midpoints. This is the census of [PR 240691](https://github.com/lefttosolve2/open-math-agents/pull/240691).

## Pressure estimate

Let Z(t) be the partition function of edge-disjoint tours with activities t z_g, 0≤t≤1. For a source tour g write Z_out for deletion of its full closed neighborhood. Differentiation gives (log Z)' = Σ_g z_g Z_out/Z. The exact masses through one edge and one incident unordered pair are

    A = Σ_i S_i L_i/2,       B = Σ_i S_i (L_i+4j_i)/6.

Indeed a tour contains L edges and L+4j incident unordered pairs. Let W_g be the total activity meeting g, including g. With weights z_g within each source class, compute an upper bound M_i for its mean. For a target class of length K and b double visits, put p=(K+4b)/6. Along the source's cyclic sequence, the number of hits minus adjacent hit-pairs equals the number of runs when the binary sequence is mixed. Adding the all-hit indicator therefore bounds the indicator of an intersection. Breaking one adjacency gives the alternative correction p. Dividing by S_target yields the upper bound L(K/2−p)+min(p,cover). Coverage is impossible for K<L, b<j, equal lengths with unequal branch counts, or a longer simple polygon. At equal length and branch count, the support must be identical, with at most C_b single tours. Use cover=C_b c_target/S_target. In the remaining cases use cover=p. The weighted mean conflict divided by both class masses is symmetric in its two classes, so both directional bounds apply.

For both lengths ≤18, and for lengths ≤20 with the shorter ≤16, we compute the exact mean instead. At an oriented root edge enumerate pairs of tours covering it and divide by their number of common edges. Summing over the 2N root edges charges each conflicting ordered pair once. Permuting the other three bond labels gives six distinct representations of each canonical source word, since a closed trail in the diamond lattice uses at least three labels. The verifier checks this orbit factor against the full enumeration for every class. These exact entries involve only uniform short-tour activities.

Remove g and assign its neighbors to their first shared edge in cyclic source order. Each group is a clique. Ignoring interactions between groups and with the exterior bounds Z/Z_out by t z_g plus the product of one plus t times each group mass. The first two masses are A−z_g and A−B. Applying arithmetic-geometric mean to the other L−2 factors gives

    D(W,z) = t z + (1+t(A−z))(1+t(A−B))
                    (1+t(W−2A+B)/(L−2))^(L−2).

Its reciprocal decreases and is convex in W. With n=L−2, x=1+t(W−2A+B)/n, C=(1+t(A−z))(1+t(A−B)), the second derivative has the sign of (n+1)Cx^n−(n−1)tz, which is nonnegative for the retained activities. Short classes use their exact z. For long classes increasing z can only decrease D, so we use z=0 throughout their bound. Thus class-weighted Jensen allows W to be replaced by M_i. The source separation and two fixed group masses follow [PR 247466](https://github.com/lefttosolve2/open-math-agents/pull/247466).

For exact integration set R=(1+t M_i/L)^L and Δ=R−D(M_i,z). Averaging the nonnegative clique masses can only increase their elementary symmetric sums. They sum to M_i−z and the separate term tz restores the linear coefficient. Thus Δ has nonnegative coefficients, also checked by the program. Use 1/D ≥ 1/R+Δ/R². All integrals of t^m/(1+bt)^q use the binomial expansion of ((1+bt)−1)^m followed by exact rational integration, with q=2L for the correction. Each class contribution is rounded down to a multiple of 10^−24.

## Two additional exclusions

For simple source polygons g through length 12 the verifier enumerates two losses from the product of clique factors before averaging. A short neighbor in this paragraph is a simple polygon through length 12.

1. For two remaining short neighbors h,q assigned to different groups that share an edge, remove their joint term t² z_h z_q from the product. Count unordered pairs once.
2. The singleton term for h is at most t z_h times the exterior probability that no exterior neighbor of h is occupied. Consider short exterior blockers q sharing an edge with h. Delete their set Q from the exterior graph. Restoring exactly q gives a partition ratio contribution at least t z_q/(1+tA)^length(q) relative to deletion of Q. This follows by covering its neighborhood with one clique per edge, valid in every induced subgraph. Hence the probability that some blocker occurs is at least X/(1+X), where X is the sum of these lower bounds. Since X≤t length(h) A, the removable singleton contribution is at least the sum over q of

       t² z_h z_q / ((1+tA)^length(q) (1+t length(h) A)).

These losses apply to different terms. If their sum is δ, the reciprocal ratio gains at least δ/D(W,z)^2 beyond 1/D(W,z). For the gain alone use D(W,z)≤(1+tW/L)^L≤(1+tA)^L. This gives positive lower integrals of the form t²/[(1+tA)^p(1+t kA)]. On each of 32 equal subintervals we integrate t² exactly, evaluate the increasing denominator at the right endpoint and round down to a multiple of 10^−20.

The code enumerates simple polygons modulo primitive translations, assigning each a cyclic ordering starting at its smallest encoded edge. Bitsets count incompatible pairs in different groups. For each h the exterior count equals its full number of short neighbors of the specified length minus those also in the source neighborhood. There are two sites per primitive cell. The half-cell factor, the source activity in the pressure derivative, and the factor of two for ordered pairs are included explicitly. No long-tour weight is approximated by a short-polygon weight.

Every bound above is uniform on sufficiently large cubic tori. All finite tours, their neighborhoods and overlaps used here embed once the periods exceed their fixed diameters. Taking the periodic thermodynamic limit preserves the bound. The lower output rounds down (3/2) times the order-six positive Taylor polynomial for exp of the lower pressure.

## Reproduction

Run `python3.12 -I -B run.py` with the pinned project dependencies. The verifier generates all needed counts and emits exact rational endpoint strings.
