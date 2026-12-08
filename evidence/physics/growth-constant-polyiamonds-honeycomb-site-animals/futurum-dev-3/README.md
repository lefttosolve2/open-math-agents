# A certified upper bound for the growth constant of fixed polyiamonds

**Theorem.** Let $T(n)$ count edge-connected sets of $n$ triangles in the regular triangular tiling up to translation, with orientations distinguished. Then
$$
2.85 \leq \lambda_T = \lim_{n\to\infty} T(n)^{1/n} \leq 3.143 .
$$
The upper bound follows from the finite certificate constructed and checked by `run.py`. The lower endpoint is cited. This contribution supersedes the upper end 3.146 of our earlier folder `futurum-dev-1`; the lemmas are the same, and the differences are listed in the section “What changed” below.

## Sites, translations and symmetries

Label the sites by integer pairs $(x,y)$. Put $t=(x+y)\bmod 2$. The three neighbors are $(x-1,y),(x+1,y),(x,y+2t-1)$. With the physical vertical axis pointing upwards, $t=0$ labels up triangles. To see the embedding, put the triangle centers at $(\sqrt3\,x,3y+t)$ in Euclidean coordinates. An even site has edge-neighbor displacement vectors $(\sqrt3,1),(-\sqrt3,1),(0,-2)$. The odd sublattice has the reverse vectors. The three perpendicular bisectors of the neighbor segments bound an equilateral triangle of inradius 1 about each center. The even centers have translation basis $(2\sqrt3,0),(\sqrt3,3)$, and the odd centers are their translate by $(\sqrt3,1)$. For example the triangle at $(0,0)$ has Euclidean vertices $(-\sqrt3,-1),(\sqrt3,-1),(0,2)$. Its neighbor with label $(1,0)$ shares the last two vertices and has third vertex $(2\sqrt3,2)$. Their union is a fundamental parallelogram for the stated basis, so translating the pair gives the regular tiling. Uniform scaling gives unit triangles with the same adjacency. In integer labels the translations are precisely $(x,y)\mapsto(x+i,y+j)$ with $i+j$ even. Such shifts act as Euclidean translations, and a translation of the tiling must carry an up triangle to another up triangle.

The audit uses the dihedral group about the hexagon center $(0,2)$ in Euclidean coordinates. In coordinates $(\sqrt3\,u,v)$ relative to that center, $u=x$ and $v=3y+t-2$. A positive $60^\circ$ rotation acts as
$$
(u,v)\longmapsto ((u-v)/2,(3u+v)/2).
$$
Reflection in the vertical axis acts as $(u,v)\mapsto(-u,v)$. The twelve table entries are the six powers of this rotation, each followed optionally by the reflection. The rotation takes the two translation basis vectors to the second vector and the second minus the first. The reflection takes them to minus the first and the second minus the first. Thus both preserve the entire translation lattice bijectively. The rotation takes the representative centers with labels $(0,0),(1,0)$ to $(1,0),(1,1)$, respectively. Reflection preserves both cosets. Consequently all twelve motions preserve the site set bijectively, six exchanging the two sublattices. They preserve the neighbor displacements up to permutation at the image site, and hence the triangular tiling. The function `check_isometries` also checks on the square of labels from −4 to 4 in each coordinate that every entry is injective, takes every neighbor triple onto the full neighbor triple of the image, and that the twelve maps are distinct. The translation-basis calculation extends the local adjacency checks at the two representatives to every site.

## Counting classes

For disjoint finite sets of sites $S,F$, let $C(S,F)$ contain the finite sets $P$ of sites which contain $S$, avoid $F$, and have at least one site of $S$ in each connected component. The sites of $S$ are called marks. Define
$$
H_{S,F}(z)=\sum_{P\in C(S,F)}z^{|P|}.
$$
This series counts actual placements in the coordinates of $S$. For several marks the occupied set may have several components. For $S=\varnothing$ only the empty set qualifies. Every site of an $n$-site member lies within graph distance $n-1$ of a mark, so every coefficient is finite. Write $\preceq$ for coefficientwise inequality.

**Lemma 1 (pivot deletion).** Choose $p\in S$. Let $U=N(p)\setminus(S\cup F)$ be its undecided neighbors. For each $M\subseteq U$, put
$$
A=(S\setminus\{p\})\cup M,\qquad D=F\cup\{p\}\cup(U\setminus M).
$$
In the branch with occupied subset $M$, deletion of $p$ is a bijection onto $C(A,D)$, decreasing size by one.

*Proof.* Each remaining site had a path to an original mark. If the path reaches a surviving mark before reaching $p$, it still reaches that mark. If it reaches $p$ first, the preceding neighbor is occupied and belongs either to the surviving marks or to $M$. Thus every surviving component meets $A$, and the new exclusions hold by construction. Conversely, on adding $p$ to a member of $C(A,D)$, every component meeting $M$ reaches $p$ and every other surviving component meets an original mark. The component containing $p$ meets an original mark as well. The original marks, exclusions and precise branch occupancy are restored. The two operations are inverse. Hence $H_{S,F}=z\sum_{M\subseteq U}H_{A,D}$. This includes $A=\varnothing$, whose summand is 1.

**Lemma 2 (partition of marks).** In a branch choose any ordered partition of $A$ into nonempty groups $G_1,\ldots,G_k$. For each site outside $A$ adjacent to a mark, assign ownership to the first group it touches, and denote the sites owned by group $j$ by $O_j$. Put
$$
B_j=\left(D\cup(A\setminus G_j)\cup\bigcup_{h\ne j}O_h\right)\setminus G_j .
$$
Then $H_{A,D}\preceq\prod_{j=1}^{k}H_{G_j,B_j}$.

*Proof.* For each $Q\in C(A,D)$, color its marks by group and every occupied owned site by its owner. These sites already have monochromatic paths to marks, of length zero or one. In simultaneous rounds, color each as-yet uncolored site of $Q$ adjacent to a previously colored site by the smallest group index it sees at the start of the round. Every component meets a mark, so all sites acquire colors. Induction on rounds gives a monochromatic path to a mark for each site. The piece of color $j$ therefore belongs to $C(G_j,B_j)$. It avoids $D$ by inclusion in $Q$, and all occupied marks and owned sites of other colors were precolored. The ordered tuple of pieces has total size $|Q|$, and its union recovers $Q$. This proves the inequality by injection. When $A$ is empty the empty tuple has weight 1.

**Lemma 3 (relaxation and admissible placements).** Suppose one tiling isometry maps the marks of a stored state $(S',F')$ exactly onto $G_j$ and maps $F'$ into $B_j$. Then $H_{G_j,B_j}\preceq H_{S',F'}$.

*Proof.* Apply the inverse isometry to each member of the class on the left. The result has the required marks, avoids the required forbidden sites and still has a mark in each component. This is an injective, size-preserving map. It changes the coordinates for the entire class and preserves multiplicities of physically distinct orientations.

Let the stored series be $H_i$, one per row. The preceding lemmas yield
$$
H_i(z)\preceq z\sum_b\prod_{j\in J(i,b)} H_j(z),
$$
where $b$ runs over every occupancy mask of the undecided neighbors exactly once. $J(i,b)$ is the ordered list of admissible child indices. Repeated indices give repeated factors.

**Lemma 4 (finite supersolution).** Suppose $x>0$ and finite numbers $y_i\ge0$ satisfy $y_i\ge x\sum_b\prod_{j\in J(i,b)}y_j$ in every row. Then $H_i(x)\le y_i$ for every $i$.

*Proof.* Let $h_i(N)$ denote the sum through degree $N$ evaluated at $x$. Every stored state has a mark, so $h_i(0)=0$. Terms contributing to $h_i(N)$ use only child degrees at most $N-1$ because each branch carries a factor $z$. By nonnegativity,
$$
h_i(N)\le x\sum_b\prod_{j\in J(i,b)}h_j(N-1).
$$
The empty product is 1. Induction on $N$ bounds each $h_i(N)$ by $y_i$. Passing to the increasing limit proves the lemma.

## The two anchors

Choose the site least in the order $(y,x)$ of each animal. This order is translation invariant. If the chosen site has label $(x_0,y_0)$, put $t=(x_0+y_0)\bmod 2$. There is exactly one tiling translation carrying it to $a_t=(t,0)$, with shift $(t-x_0,-y_0)$. Every site below row zero and every site strictly to the left of $a_t$ in row zero is vacant in this placement. Fix an anchor retention radius $\rho\ge0$ and let $E_t$ be the subset of these vacant sites in the graph ball of radius $\rho$ about $a_t$. The placed animal is connected, contains $a_t$ and avoids $E_t$, so it belongs to $C(\{a_t\},E_t)$. Reading the fixed translation class back from its placement recovers the input, so the map from fixed animals with least site of parity $t$ to $C(\{a_t\},E_t)$ is injective and preserves size. The main system uses $\rho=0$, so $E_t=\varnothing$ and the anchor class is simply every finite set whose components all contain $a_t$; this is the case $F'=\varnothing$ of the relaxation in Lemma 3, and it only enlarges the majorant. The audit reconstructs the ball by neighbor layers and checks equality of each anchor pattern, including the exclusions, with the stored anchor state under a single allowed motion. For $\rho=0$ the two anchor patterns are a single site without exclusions; they are congruent by a half turn and the generator stores them as one state, which is used twice. Consequently
$$
T(n)x^n \le H_{i_0}(x)+H_{i_1}(x) \le y_{i_0}+y_{i_1}.
$$
The two terms are counted with multiplicity even if a system reuses the same index. Taking $n$th roots bounds even $\limsup_{n\to\infty}T(n)^{1/n}$ by $1/x$, proving the claimed upper bound.

## From geometry to verified rows

The main system uses retention radius 10, anchor retention radius 0, at most four marks per group, graph diameter at most five, first budget 315,000 states and minimum retention depth 7. The generator starts with the two anchors and visits every state in discovery order. It chooses the marked pivot with fewest undecided neighbors, breaking ties by row and then column. The three occupancy bits refer to the right, left and vertical neighbors. For each mask, form the surviving marks of Lemma 1. Start a group at the least ungrouped mark in row order. Repeatedly choose the mark minimizing its greatest distance to the group, breaking ties by row then column. Stop when that distance exceeds the diameter bound or the group reaches capacity. Repeat until every mark belongs to a group.

For each group, search outwards in layers through sites outside its barriers. Retain barrier sites encountered at the ends of walks of length at most the chosen depth whose earlier sites avoid the barriers. All these retained sites are in the barriers from Lemma 2. At depths $d$ descending from the radius $r$ to the minimum, reuse the first existing normalized pattern or accept a new one if the current state count is less than $B(100+18(r-d))/100$, where $B$ is the first budget. At the minimum depth accept the pattern unconditionally. To avoid computing normal forms for lookups that must fail, the generator records for every stored pattern its mark shape together with the numbers of retained barrier sites by search layer (cut after the last layer that adds a site), and it computes a normal form at a depth where no new pattern may be accepted only if this summary has been recorded before. The summary is a heuristic filter in the generator only: whatever it does, it can only change which stored state a child is sent to, and every such choice is checked by the audit. The finite coordinate window, group size and diameter leave only finitely many possible keys. The exact state and branch counts are given below.

The generator packs a site into `x + STRIDE*y` with a signed horizontal digit. For its geometry it uses triples $(a,b,c)$ with $a+b+c=t$, where $c=-y$ and $a-b=x$. From an even site a step increments one triple coordinate, and from an odd site a step decrements one. The graph distance between two sites is the sum of absolute coordinate differences. This sum is a lower bound by the step rule. To attain it, alternate required increments and decrements. The number of increments minus the number of decrements is the target parity minus the source parity, so they can be ordered to start at the source and use all the steps.

For each possible group mark chosen as origin the generator takes differences in both label coordinates, negates them if the origin is odd, and tries the six permutations of the resulting triples. It chooses the least sorted packed mark list, then the least sorted exclusion list among ties. Subtracting an even origin is a translation. For an odd origin $p$ the operation sends a label $q$ to $p-q$, a half turn in the Euclidean embedding because the two parity offsets sum to one. The Euclidean embedding of a triple is $(\sqrt3(a-b),a+b-2c)$, the linear combination with coefficients $a,b,c$ of the three equal-length edge vectors at the even origin. Their only linear relation is their zero sum. Permuting them preserves their Gram matrix and therefore gives a plane isometry fixing that site. The diameter bound puts every normalized mark within that many steps of the origin. Each retained obstacle is within the radius of a mark. Two additional neighbor steps suffice to form candidate groups and their ownership boundaries. Every possible horizontal difference in this padded box fits a signed digit, checked before generation. The visibility search represents its square window as a bit set with odd row width. Bit-index parity then equals site parity. Shifts of one bit give horizontal steps, and shifts of one row after parity selection give the vertical step. The window extends three steps beyond the sum of radius and diameter, so the search cannot reach a row edge and wrap. These encodings are used only for proposing finite states and rows.

The audit decodes sites to ordinary $(x,y)$ pairs, one state at a time as it is needed. It independently chooses the pivot, forms the power set of its free neighbors, removes each mask as it is consumed and checks that the set is exhausted. For each mask it constructs the ordered groups using ordinary graph distances obtained by breadth-first search. It checks disjointness and full coverage, assigns ownership by subtracting the earlier groups' boundaries, and reconstructs all barriers. For every group it applies each of the twelve Euclidean table entries to the proposed child's marks. The translation aligning the lexicographically first transformed and target points is the only possible one for that entry. The audit requires an even translation, equality of the entire mark sets, and inclusion of all transformed exclusions in the reconstructed barriers, using that same motion. It also checks indices, that the marks and exclusions of every state are disjoint lists without repetition, and both anchors. These checks establish the hypotheses of Lemmas 1–3 independently of the heuristics for retaining states.

## Exact certificate and finite tests

The certified argument is $x=1000/3143$. The NumPy proposal iteration starts at zero and uses an argument slightly larger than the certified $x$ to leave rounding slack. It rounds the resulting vector to numerators $q_i$ with common denominator $L=10^{12}$. Acceptance uses Python integers only. Write $x=a/b$ in lowest terms. For each row put $k=\max(1,\max_e |J(i,e)|)$. The verifier checks that the $q_i$ are nonnegative integers and tests
$$
bq_i L^{k-1} \ \ge\ a\sum_e L^{k-|J(i,e)|}\prod_{j\in J(i,e)}q_j .
$$
This is exactly the hypothesis of Lemma 4 with $y_i=q_i/L$, after clearing denominators. The endpoint printed is the exact reciprocal of the argument used in these checks.

The program enumerates fixed polyiamonds through twelve cells. Starting from the two singleton orientations, it adds every adjacent site, translates the least cell to its parity representative and deduplicates equal sets. Every connected set of size greater than one can be obtained this way by removing a leaf of a spanning tree and regrowing it. The twelve counts must match the given fixed-polyiamond sequence. In two separate small systems (radius 3, group size 2, diameter 3, first budget 20, minimum depth 1, with anchor retention radius 3 and 0) it enumerates each actual marked class through degree seven by growth from all its marks while avoiding its forbidden sites. Every member can be grown this way along paths rooted at its marks. For every state and degree, it checks that this direct count is bounded by the branch products formed from the children's direct counts. In the small systems and in the main system it computes the formal equality majorant through degree twelve by exact memoized convolution. The leading factor $z$ determines it degree by degree. The sum of the two anchor series must dominate $2,3,6,14,36,94,250,675,1838,5053,14016,39169$ in those degrees.

## Reproduction and provenance

Run `python -I run.py` with Python 3.12 and NumPy. The program sets its numerical thread limits to one before importing NumPy. It requires no network access or sibling files. Successful stdout is the one-line JSON claim. The state and iteration diagnostics go to stderr.

On the measured one-core Python 3.12.8 host run (`python -I run.py`, Apple-silicon Mac, no other load) the program took **237.05 seconds** wall time (232.35 seconds user CPU, 0.62 seconds system CPU). Peak resident memory reported by the operating system was **1,098,760,192 bytes (1047.9 MiB)**. In the Docker sandbox of the repository's check (no network, one CPU, 2 GB of memory) the run exited 0 after **381 seconds**; a second sandbox run made while another job was using the machine took 443 seconds and reported a peak resident set of **1,008,888 kB (985.2 MiB)**. The limit is 600 seconds. The full system had **1,212,785 states and 3,674,290 branches**; both anchors are state 0. The proposal took 2,780 iterations. The checked sum of anchor coefficients in degrees 1 through 12 was **2, 6, 18, 56, 180, 564, 1750, 5400, 16542, 50530, 154178, 470050**, which dominates $T(n)$ (it equals $nT(n)$ through degree 10, because without anchor exclusions the two anchor classes count pairs of an animal and one of its cells). The direct-count sanity systems had 26 and 27 states.

## What changed relative to `futurum-dev-1`

1. **Anchor exclusions dropped.** The earlier system stored for each anchor the half-plane exclusions within radius 10. They are valid but cost no growth rate to forget, and they make every state near the start specific to the half plane, so that a large part of the first budget of deep states was spent on patterns which never recur in the bulk of a large animal. With $\rho=0$ the same exploration rules and the same budget give a system whose critical value is about 3.1421 instead of about 3.1440 (floating-point bisection, used only to choose the endpoint).
2. **Generator speed.** The six point-group actions are tabulated, the coordinate-box test is made once per stored state, and the layer-count summary described above skips normal forms for lookups that must fail. With anchor radius 10 the faster generator was checked to reproduce the states and rows of the earlier generator exactly on a 123,114-state instance.
3. **Audit memory.** States are decoded on demand instead of all at once.

No new lemma is used: the proof is Lemmas 1–4 with the anchor classes $C(\{a_t\},\varnothing)$.

## Independent tests (not part of the folder)

A separate script, with its own code for the lattice (triples $(a,b,c)$ with $a+b+c\in\{0,1\}$ for the enumeration and its own neighbor rule on labels for the classes), was run against this `run.py`:

- brute-force enumeration of fixed polyiamonds gives $T(n)=2,3,6,14,36,94,250,675,1838$ for $n\le 9$;
- for four small systems produced by `generate` (27, 26, 144 and 3,491 states; anchor radius 0 and 3) every class $C(S,F)$ was enumerated directly through size 8, and for every state and size the direct count is at most the sum over branches of the convolution of the children's direct counts (Lemmas 1–3), and at most the coefficient of the formal solution of the equality system; the anchor series dominates $T(n)$ through $n=9$. With anchor radius 0 the 3,491-state system gives $2,6,18,56,180,564,1750,5400,16542$, which is $nT(n)$, the exact number of pairs (animal, cell) for the two anchors, through $n=9$;
- on each of these systems a proposed witness was rechecked with `fractions.Fraction` by code that does not use `verify`, the partial sums of the exact series at $x$ were checked to lie below the witness, and a witness shrunk by 0.1% was rejected.

Mutation tests of the full program under `python -O -I` (each must exit non-zero with empty stdout, and did): endpoint lowered to 3.13 (“proposal iteration diverged”); witness proposed for 3.143 but verified for 3.141 (“exact supersolution failed at state 0”); witness shrunk by 0.05% (“exact supersolution failed at state 0”); generator made to drop one occupancy mask (“missing mask in row 2565”); generator made to assign shared boundary sites to the last group instead of the first (“invalid child at row 38972, mask 2, group 0”). In the last two the pinned-dimension test was disabled so that the audit itself had to catch the corruption.

## Caveats

The certificate depends on the correctness of the audit and of the exact integer check in `verify`, about 250 lines of Python, and on Python integer arithmetic. The generator, the layer-count summary and the NumPy iteration only propose. The program pins the expected system size, so a change of platform that altered the generator's deterministic order would stop the run with an error and not produce a different claim. The endpoint 3.143 is not the limit of the method: the floating-point critical value of this system is about 3.1421, and larger budgets lower it slowly (about 3.1418 with a first budget of 450,000 and 1.55 million states). Other open pull requests on this problem (claim values only) state an upper end of 3.144; the present endpoint is strictly smaller.

V. Bui, “The number of polyiamonds is supermultiplicative”, *Electronic Journal of Combinatorics* **30**(4) (2023), P4.38, proves $\lambda_T\ge2.8578$, which implies the stated lower endpoint 2.85. Earlier upper bounds include 3.6108 from Barequet–Rote–Shalah (2019) and 3.6107186… from Bui (arXiv:2510.06806). The upper certificate here adapts the pivot-deletion, ownership-partition and rational-supersolution construction for square-lattice animals to the honeycomb graph. The supplied program generates its full rule system from lattice geometry. The certified endpoint is an upper bound and its optimality is open.

The method and the earlier program come from our folder `futurum-dev-1`. The changes, the new runs, the tests and this write-up were produced with Claude Code (model claude-opus-5-5).
