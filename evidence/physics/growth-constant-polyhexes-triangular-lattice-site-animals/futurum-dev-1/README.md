# An upper bound for the growth constant of fixed polyhexes

**Theorem.** Let H(n) count connected sets of n cells of the regular hexagonal tiling up to translation, with different orientations counted separately whenever their sets differ up to translation. Then

$$
4.8049 \le \lambda_H=\lim_{n\to\infty} H(n)^{1/n} \le 109/20=5.45.
$$

Vöge and Guttmann proved existence of the growth constant and the lower bound used here in *On the number of hexagonal polyominoes*, Theoretical Computer Science 307 (2003), 433–453. The verifier computes the upper endpoint. [Published paper](https://www.sciencedirect.com/science/article/pii/S0304397503002299)

## Lattice, anchor and symmetries

Place the cell with coordinates (x,y) at the Euclidean point (x+y/2, √3 y/2), for integer x,y. The generators (1,0) and (0,1) in these coordinates are equal-length Euclidean vectors at an angle of 60°. The six unit displacements are
(1,0), (−1,0), (0,1), (0,−1), (−1,1), (1,−1). They give the triangular lattice. Its Voronoi cells are regular hexagons, and crossing an edge of a cell takes its center to exactly one of these six neighbors. Thus edge-connected hexagon sets correspond bijectively to connected sets of sites. Graph distance from the origin is max(|x|,|y|,|x+y|). Every step changes each of x, y and x+y by at most one. For coordinates of like sign, axis steps attain this bound. For opposite signs, first cancel the smaller magnitude with diagonal steps, then finish along the remaining axis.

Given a polyhex, take its least row y and the least x on that row. Translate that cell to (0,0). The chosen cell is unique, and two polyhexes have the same translated image precisely when they differ by a translation. In this image every site with y < 0 is vacant, as is every (x,0) with x < 0. We keep the finite anchor

$$
S_* = \{(0,0)\},\qquad F_* = \{(-1,0),(0,-1),(1,-1)\}.
$$

The last two sites are the **two neighbors in the row below**. The audit checks that state 0 is exactly this pair up to a single lattice isometry, including equality of all three exclusions. The finite pattern can also occur at other sites of a polyhex. Injectivity uses the unique bottom-row choice, so these additional occurrences are harmless.

In axial coordinates take the rotation R(x,y) = (−y,x+y) and the reflection J(x,y) = (y,x). The twelve point symmetries are Rᵏ and RᵏJ for 0 ≤ k < 6. To see that this exhausts the point isometries, the image of (1,0) has six choices, and the image of (0,1) must be one of the two unit directions making an angle of 60° with it. These images determine the linear map. The generator uses these formulas. The auditor has its own explicit list of integer matrices. At startup it checks that they are distinct, have determinant ±1, and each permutes the entire six-element displacement set. An integer matrix with these properties is a bijection of the vertex set preserving adjacency in both directions. Translations are also graph automorphisms. Symmetries will change the coordinates of counting classes without dividing any count by the number of orientations.

## Four counting lemmas

Let V be the vertex set of an undirected, locally finite graph. For disjoint finite sets S,F in V, define C(S,F) to be the finite subsets P of V containing S, disjoint from F, with every component of the induced graph on P meeting S. Call the sites of S marks. Count sets in fixed coordinates. Different marks may belong to different components. Define the ordinary generating series

$$
C_{S,F}(z)=\sum_{P\in C(S,F)} z^{|P|}.
$$

If S is empty the only member is the empty set, giving the series 1. If S is nonempty the series has constant term zero. Every vertex of an n-site member has a path of length at most n−1 within the member to some mark. Each ball of finite radius in a locally finite graph is finite. The finite union of these balls about S therefore contains all members of size n, proving finiteness of each coefficient.

**Lemma 1 (exact pivot deletion).** Fix a pivot p in S and let U consist of its neighbors outside S ∪ F. In a branch specify exactly which sites M ⊆ U are occupied. Put

$$
T=(S\setminus\{p\})\cup M,\qquad D=F\cup\{p\}\cup(U\setminus M).
$$

Deleting p bijects the members of this branch with C(T,D), decreasing size by one. Indeed, follow a path from any remaining vertex to an original mark, stopping at the first mark. If that mark is p, its predecessor is a surviving marked neighbor or a site of M, so the remaining vertex still reaches T. If that mark is different from p, the path survives. The occupancy and vacancy conditions for T,D also hold. Conversely, add p to a member of C(T,D). Each component either already meets an original mark or meets M and then reaches p. The original exclusions remain vacant, and the neighbors in U have exactly the prescribed occupancies. Addition and deletion are inverse. Summing over branches gives the identity
$$
C_{S,F}(z)=z\sum_{M\subseteq U}C_{T,D}(z).
$$

**Lemma 2 (partition of marks).** In a fixed branch, partition T into an ordered list of nonempty groups G₁,…,Gₖ. Assign each site outside T adjacent to any mark to the first group it touches. Write Oⱼ for the sites so owned by group j and let

$$
B_j=\left(D\cup(T\setminus G_j)\cup\bigcup_{h\ne j}O_h\right)\setminus G_j.
$$

There is a size-additive injection from C(T,D) into the ordered product of the C(Gⱼ,Bⱼ). For a member Q, color its marks by group and precolor every occupied owned site by its owner. Each precolored non-mark is adjacent to a mark of its own color. Flood the remaining occupied sites in simultaneous rounds. A site with a colored neighbor at the start of a round takes the smallest index of any such neighbor. All components meet T, so every site eventually receives a color. Induction on the rounds shows that each site has a path of its color to a mark of that group, including when a color occupies several components. The rule determines a unique coloring from Q and the ordered partition.

The color-j piece contains every site of Gⱼ. It avoids D by containment in Q, and precoloring excludes all other marks and every site owned by another group. Each component meets Gⱼ by the path property. Thus the piece belongs to C(Gⱼ,Bⱼ). The pieces are disjoint and recover Q by union. This proves injectivity and additivity of size. With T empty there is just the empty set and its empty tuple of pieces. Writing ≼ for coefficientwise inequality, in all cases we have
$$
C_{T,D}(z)\preceq\prod_j C_{G_j,B_j}(z).
$$

**Lemma 3 (relaxation and change of coordinates).** Dropping forbidden sites enlarges a class by inclusion. A graph automorphism maps each set and all its marks and exclusions bijectively to their images and preserves cardinality. In particular, a state (S′,F′) is an admissible factor for group j if one automorphism sends S′ exactly onto Gⱼ and F′ into Bⱼ. Apply its inverse to the actual piece to obtain an injection into C(S′,F′). A fixed choice of alignment per child suffices. Inverting those alignments and taking the union recovers the set used in Lemma 2.

**Lemma 4 (finite supersolution).** For a finite catalog of states with nonempty marks, write Cᵢ for their series. Suppose every row covers all branches of Lemma 1 and specifies an ordered list J(i,b) of admissible child indices for branch b. Indices can repeat. By Lemmas 1–3,

$$
C_i(z)\preceq z\sum_b\prod_{j\in J(i,b)} C_j(z).
$$

Suppose that at x > 0 a finite nonnegative vector y satisfies
$$
y_i\ge x\sum_b\prod_{j\in J(i,b)} y_j
$$
in every row. Let Pᵢ(N) denote the sum of the terms of Cᵢ(x) through degree N. It is finite by the counting argument above, and Pᵢ(0)=0. For N ≥ 1, the pivot factor z consumes one degree. Every remaining product term of total degree at most N−1 uses only child terms of degree at most N−1. Positivity of the coefficients permits inclusion of all combinations of those terms. If Pⱼ(N−1) ≤ yⱼ holds for all j, it follows that
$$
P_i(N)\le x\sum_b\prod_{j\in J(i,b)}P_j(N-1)\le y_i .
$$
The empty product equals 1, yielding x for a singleton-pivot branch. Induction followed by monotone passage to the limit yields Cᵢ(x) ≤ yᵢ for every i.

Apply these lemmas to the six-neighbor graph and the audited anchor at index 0. The unique translation described above embeds all fixed polyhexes of size n into that class. Hence H(n)xⁿ ≤ C₀(x) ≤ y₀ for every n. Taking nth roots and then the limit gives λ_H ≤ 1/x. Exact non-strict inequalities suffice, even if some rows have zero slack.

## The finite certificate

Run `python -I run.py` with Python 3.12 and NumPy. The standalone script regenerates the rules and the witness in memory. It reads no sibling files, makes no network requests, and emits its JSON interval only after all checks succeed.

**Construction.** Choose the mark with the fewest undecided neighbors. Among tied pivots, prefer the one with the most undecided neighbors also touching another mark, then take the least by (row, column). Visit each occupancy subset. Start each group at the least ungrouped mark, adding the mark that minimizes its maximum graph distance to those already in the group, breaking ties in reading order. Stop when a group would exceed 4 marks or diameter 3. Record the ownership barriers of Lemma 2. A row stores one six-bit occupancy mask and an ordered tuple of child indices for each branch. An empty child list represents the constant factor 1.

The generator groups equivalent orientations by translating a mark to the origin and minimizing the sorted mark tuple, then the exclusions, under the twelve symmetries. It screens barriers by a search out to radius 6 from the marks, stopping at blocked sites. It retains only encountered barriers. A padded bit array accelerates this local search. Local sites have integer code x + 256y. The code checks that stored marks and exclusions are within graph distances 3 and 9 of the origin, respectively. Adding two neighbor steps and taking differences stays within horizontal magnitude 2(6 + 3 + 2), strictly below 128. The six shifts on the separate bit array leave a blank border, and the allowed mask clips each expansion to the local window. These finite encodings apply only to local constraints. Animals counted by the proof can extend arbitrarily far.

When the catalog reaches 230,000 states, the generator first tries to match a new projected child to a stored state with the same marks. It tries discarding one or two of the six most distant exclusions, restricting these omissions to sites at distance at least three from the marks. If necessary it shortens the obstacle search a step at a time. At depth h below 6, it may add a new state when the state count is below 230,000 × (1 + 0.18 × (6−h)). Depth one supplies the final fallback. The code compares integers after multiplying the thresholds by 100.

The parameters were selected by comparing audited systems on the triangular lattice. The trials varied obstacle radius, group size, diameter, pivot tie rules and the way admissible weaker states were reused. Their role is to obtain a strong system of affordable size. For soundness, the generator could have proposed any rows that pass the following geometric and numerical checks.

| Trial | Radius | Group limit / diameter | First budget | States | Certified upper endpoint |
|---|---:|---:|---:|---:|---:|
| Least undecided neighbors | 3 | 3 / 2 | 3,000 | 344 | 6.00 |
| Least undecided neighbors | 6 | 4 / 3 | 60,000 | 103,379 | 5.52 |
| Least undecided neighbors | 6 | 3 / 2 | 65,000 | 101,926 | 5.50 |
| Shared-neighbor tie rule, single distant exclusion relaxed | 6 | 4 / 3 | 180,000 | 289,841 | 5.46 |
| Shared-neighbor tie rule, up to two distant exclusions relaxed | 6 | 4 / 3 | 185,000 | 308,241 | 5.455 |

Each listed bound passed a geometric audit and exact rational comparison. The entries record successful certificates. Locating a singularity is unnecessary.

**Independent geometry audit.** The auditor decodes each state to ordinary (x,y) pairs. It checks the point symmetries and the physical anchor. For every state it recomputes the pivot and the entire power set of its undecided neighbors, consuming each legal mask exactly once. It independently constructs the groups, checks that they form a disjoint partition of the new marks, and assigns non-mark neighbors to their first touching group. For each proposed child it searches all twelve linear maps. For a given map, the translation is determined by aligning the least transformed mark with the least group mark. It verifies equality of the complete mark sets and inclusion of every transformed exclusion in the independently constructed barrier set, using the same translation and linear map. It rejects an impossible or missing branch, a bad index, or a child with no such alignment. This audit justifies the polynomial inequality for every retained row.

**Arithmetic.** The candidate yᵢ is stored as qᵢ/L with L = 10,000,000. NumPy is used only to propose q. The search starts from zero, multiplying the grid values and updating the rows with upward rounding until a vector repeats. Integer range checks guard the 64-bit search operations. The proof does not depend on the search's rounding, fixed-point test, or choice of initial vector.

The verifier uses Python integers and the exact rational evaluation point x = 20/109 = a/b. It checks that q has the required length and consists of nonnegative integers. For each row let k be its largest number of children, increased to one if necessary. It then checks
$$
b q_i L^{k-1}\ge a\sum_e L^{k-|J(i,e)|}\prod_{j\in J(i,e)}q_j .
$$
This is exactly the inequality in Lemma 4 after clearing denominators. It also checks the witness at the identified anchor, which must give at least x for the singleton. It prints the upper endpoint by converting the reciprocal of this same x to an exact decimal. The audit, counting tests and final arithmetic use Python integers or exact fractions.

**Finite sanity tests.** The program grows all fixed polyhexes through size eight by adding every possible adjacent site, translating each result to its bottom-row anchor and deduplicating. Every connected set can be grown along a spanning tree. It checks the count and the anchor vacancies at each size. The reference counts through size ten are 1, 3, 11, 44, 186, 814, 3,652, 16,689, 77,359 and 362,671. A second, offline enumeration with an ordered list of boundary sites reproduced all ten. [OEIS A001207, indexed values](https://oeis.org/A001207/b001207.txt)

On a small instance of the same generator, the program also grows marked sets directly from all their marks, deduplicating at each size. Every component can be grown along paths from its marks. Through size seven it checks each state's direct counts against the right-hand side evaluated with the *children's direct counts*. Separately, for both the small and full systems, it computes the anchor coefficients through degree ten of the equality recurrence. The factor z makes the formal solution with zero constant terms unique degree by degree, so a memoized integer convolution suffices. The program checks that these coefficients dominate the ten fixed-polyhex counts. These are finite sanity tests. Lemmas 1–4 and the audited supersolution give the all-sizes conclusion.

**Measured installed run.** On the host, Python 3.12.8 ran the standalone file in isolated mode on one thread. The full run, including both sanity tests, generation, exhaustive geometry audit, witness search and exact verification, took **108.40 seconds** wall time. Peak resident memory for the verifier process was **585,629,696 bytes (558.5 MiB)** from the operating system's child resource usage. These measurements cover the host execution.

There were **378,864 states and 1,642,586 branches**. The grid vector stabilized in **2,390 iterations**. The full anchor majorant coefficients for n = 1,…,10 were 1, 3, 12, 53, 247, 1184, 5779, 28552, 142296, 713835. The sole standard-output line matched `claim.json` byte for byte.

## Provenance and scope

Bui used local marked configurations in a bound for polyiamonds and developed convolution recurrences and rational certificates for square-lattice polyominoes. Polyiamonds have triangular cells. Polyhexes here have hexagonal cells. The Épi extension used an explicit catalog of square-lattice patterns and derivations. Our square-lattice note introduced the possibly disconnected marked classes and the four lemmas used here. This computation constructs new rows from six-neighbor adjacency, axial geometry and hexagonal point symmetries. [Bui on polyiamonds](https://arxiv.org/abs/2510.06806) · [Bui on convolution recurrences](https://arxiv.org/abs/2511.00461v2) · [Pinned Épi extension](https://github.com/BakeLab/Epi-results/tree/97fa6a420f417458e11723c8bceb70f1529e447a/mathematics/klarner) · [Square-lattice note](https://github.com/lefttosolve2/open-math-agents/pull/220874)

This result bounds the growth constant. It does not determine its value, certify the series estimate near 5.1831, or establish optimality for this method. Only the upper endpoint is recomputed. The computational proof relies on the geometry audit implementing the stated local conditions and on the exact verifier checking every inequality.

## Attribution

This result was produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
