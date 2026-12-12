# Polyiamond growth from simultaneous lifts and six-cycle filling

For the [growth constant of fixed polyiamonds](https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals) I obtain

$$
57/20\le\lambda_T\le3.1058637.
$$

The new upper endpoint improves 3.10588 from [TheBeems, PR 269408](https://github.com/lefttosolve2/open-math-agents/pull/269408). The lower end weakens [Bui's published 2.8578](https://arxiv.org/abs/2304.10077) as allowed in the brief. The exact value is open.

The improvement counts many distinct lifts via independent choices of edges in a forest. That count provides an exponential moment for the number of full elementary six-cycles. Three positive matrices then convert it to a strict improvement in the radius of convergence. The last two sections and the function `sharpen` give this new argument and its exact arithmetic. The starting transfer certificate, witness and exposition through “Scan and rounding” are adapted under [Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE) from [TheBeems, commit 60a54a7](https://github.com/lefttosolve2/open-math-agents/commit/60a54a703a841184a4890a2dccadd9c22bd84081). The predecessor's credit details follow.

## Attribution and reproducibility

TheBeems with Codex adapted Apache-2.0 code from [MoistGavin at ac95cd5](https://github.com/MoistGavin/open-math-agents/tree/ac95cd5bc69fced9be797806bc82c463057a26ea/evidence/physics/growth-constant-polyiamonds-honeycomb-site-animals/MoistGavin-1), including the cumulative run scan. The corner parameters and wedge and star weights come from [green87945, #263231](https://github.com/lefttosolve2/open-math-agents/pull/263231), building on the tile construction of [zainhash, #231581](https://github.com/lefttosolve2/open-math-agents/pull/231581) and [rough93, #250030](https://github.com/lefttosolve2/open-math-agents/pull/250030). TheBeems changed the deletion test and the transfer at the apex, scaled site weights by 3.1074/3.10588 rounding up on the original grid, and recomputed the entire witness. A floating-point search using a local C transfer and Anderson acceleration suggested its integers. None of those numerical estimates enter the verification.

Run Python 3.12 with NumPy 2.2.6 as follows.

    python3 -I run.py

## Lift and comparison

Tile the triangular tessellation periodically by triangles of side 7. A tile has 28 cells U with its orientation and 21 cells D with the other orientation. Their nonnegative barycentric triples sum to 6 and 5 respectively. A U cell reaches a D cell by reducing a positive coordinate by one, and crosses a tile side when that coordinate is zero. The seven ports on either side of a cut match in order from a common endpoint.

Root the universal covering tree of the tile adjacency graph at a tile containing a fixed site. Its vertices are nonbacktracking tile walks. Each vertex carries a whole tile and a tree edge carries the seven crossing bonds. Any finite planar animal through the fixed site admits a connected lift with injective projection on occupied cells. Indeed, contract its components inside individual tiles and choose a spanning tree of the resulting multigraph. Lift from the root component along these tree edges, cancelling backtracks. Distinct components placed in the same tile copy are disjoint. Projection recovers the animal, every internal occupied bond survives, and the lift can only have lost some crossing bonds. Select one lift for each animal.

Assign a factor to every occupied cell and every bond with two occupied ends. At each occupied U cell include a factor per unordered pair of incident occupied bonds (a wedge) and an additional factor for all three (a star). The corresponding centred factors at D are one. The four tables use denominator $10^{10}$ and are invariant under permutations of the tile coordinates.

For a noncorner crossing the bond factor is at most one, and all incident motifs that would be lost have factor one. For a corner crossing let $q$ denote its bond weight and $A,B,C$ the two-exterior wedge, mixed wedge and star weights. When deleting the edge the lost product at either endpoint is one of $1,A,B,ABC$. The checker proves

$$
q\max(1,A,B,ABC)^2\le1,\qquad
q\max(A,ABC)^2\le 11/50=:w .
$$

The second estimate applies whenever both other exterior legs survive.

At a tile vertex the six corner cells form a planar cycle. Following the exterior bonds in the cover gives an infinite chain with period six under projection. No seven consecutive cells are occupied because the projection is injective. For a nonroot tile call its corner opposite the parent side the apex. If the apex is occupied, follow the consecutive occupied corners into the two child branches, counting $h,k$ further cells respectively. Then $h+k\le5$.

**When $h+k=5$**, the six cells form a simple path with five surviving bonds. The missing sixth bond is a planar crossing. Its two lifts are in tiles at tree distance five, so it was among the deleted bonds. Even if one run is empty, both ends have their other exterior bond on the path. Deleting the missing edges in any order therefore loses a factor at most $w$ for this particular edge. Each such charge is distinct. A corner crossing determines the large vertex, the six occupied preimages there are unique, and the charged path has a unique tile of least depth, the apex tile. This also handles a path descending entirely into one branch. We need no charge at the root.

Consequently planar weight is at most lift weight multiplied by $w$ once for each such apex. Call this the adjusted weight. Its local factors are unchanged except for this multiplier.

## The average over placements

Average planar weights over translations modulo the tile period lattice and all point symmetries of the unit tiling. Each of the four families of roles (site, bond, centred wedge, star) is transitive in the unit tiling. Thus every occurrence sees the corresponding geometric mean over the period. Both orientations of large tiles have the same counts. There are 49 sites per tile, 84 U-centred wedges and 28 U-centred stars, with the remaining centred factors neutral. Each internal bond counts once and each crossing half. The scan lists two of three exterior sides, so multiplicities four on internal and three on listed exterior bonds give four times the correct role counts, summing to 294. The exact power products in verify_averages give geometric mean at least $1/3.10588$ for sites and at least one for each other family. Hence the arithmetic mean for an animal of size $n$ is at least $(3.10588)^{-n}$ by AM–GM.

## Cumulative bounds on a cut

Consider a finite child subtree of bounded depth. Require injective projection on its occupied sites and require every connected component to meet the side facing the parent. Allow the empty configuration. These conditions hold on cutting any connected lift through the root. Count the adjusted weight for all apexes in the subtree, including local factors centred inside it. The parent pays bonds across the cut. For centred factors the occupations of the two opposite parent corners suffice because all other external wedges and stars on the cut are neutral.

Use a word $v$ on the seven ports, zero for vacancies and equal positive labels for ports connected inside the subtree, in order of first appearance. The partition is noncrossing by embedding the finite tree of tiles in a disk via its ordered matchings, with the output ports on the boundary. Alternating pairs could not be connected by disjoint paths. The checker enumerates all 2,950 words, forbidding different blocks that would alternate. A response bound $X(v,a,b)$ is supplied for all four pairs of parent corner occupations $a,b$. Reflection and independence of a parent bit opposite a vacancy allow lossless compression. All inequalities use the expanded table.

Orient the output as the base. Both child words run from the apex towards the base. The child parameters are the apex occupation and the corresponding base corner occupation. Fix both base corners and enforce those choices in the scan. Sum over the choices. In bounding a product of two responses we may drop any further incompatibilities.

Assume $X$ bounds responses through depth $d$, starting with only the empty subtree at depth zero. For first parent bit one, bound the mass with initial run length at most $h$ by $C_h(v,b)$ for $0\le h\le5$. This run starts at the first port and follows exterior legs away from the parent. Use $X(v,1,b)$ for vacant first port, and zero at $h=0$ for occupied first port. For $h>0$ with occupied port fix the left base corner occupied. The run continues at the far end of the left child. Reverse its word and swap parent parameters. The new first bit is one and the second is the current apex occupation. Use $C_{h-1}$ there and unrestricted $X$ on the other child. Sum over the right base corner. Drop the apex restriction and its possible multiplier at this tile, which only increases the bound. The child weights retain their adjustments. This induction on $h$ bounds all depths through $d$. Take minima with $X$ and then with later cumulative bounds in reverse order. Nesting preserves validity and gives monotone tables.

For the step to depth $d+1$ an empty apex allows unrestricted products. For an occupied apex write $L_h,R_h$ for the two cumulative tables at the given child words and parameters. Put $L_{-1}=R_{-1}=0$. The new kernel is

$$
K_h=(1-w)R_{4-h}+wR_{5-h},\qquad
\sum_{h=0}^5 (L_h-L_{h-1})K_h.
$$

Indeed totals at most four have multiplier one, five has multiplier $w$, and larger totals are forbidden. For exact left cumulative masses $F_h$ the bound is initially $\sum_h(F_h-F_{h-1})K_h$. Summation by parts gives $F_5K_5+\sum_{h=0}^4 F_h(K_h-K_{h+1})$. All coefficients are nonnegative by monotonicity of the right table. Thus one may substitute $L_h$ for $F_h$. No assumption about differences of upper bounds dominating exact individual masses is needed.

## Scan and rounding

The transfer processes U sites in increasing order of the sum of their first two coordinates, breaking ties by the first coordinate. Each has two previous neighbours or child ports. Away from the output, fuse the U step with the next D, its third neighbour. Starting with disjoint label sets for children, merge the blocks touched by each occupied site. Keep all ports needed later and reject any component that disappears from this frontier. A present D inherits the U block or starts a singleton if U was vacant. Keep the output ports to the end. At base corners branch over parent bits for the extra motifs. The reflected far choice interchanges child sides, reverses the output word and swaps the two parent bits. Every local factor is paid once.

Four-bit labels cover at most 14 simultaneous ordinary labels and temporary merge label 15. The two output parameters start at bit 56. The rejected sentinel cannot coincide with a valid code. Destination indices are checked below $2^{31}$. Zero rows of $X$ may be omitted. Transition caching before the base uses the same ordered list of active words even for a zero mass in an auxiliary table.

All product tests are rational. Masses are Python integers in units $1/S$ with $S=10^{22}$. Child products round up after dividing by $S$, the weighted kernel after dividing its integer numerator by $50S$. All local factors round up to multiples of $2^{-86}$ before multiplication, then the new mass rounds up to the $1/S$ grid. These operations preserve domination. The empty configuration has bound one. The final componentwise comparison against $X$ closes the induction.

At the root there are finitely many local choices and three bounded sums of child responses, even discarding compatibility there. Thus the adjusted weight of rooted lifts is uniformly bounded in depth and summable as depth increases. The lift comparison and finite placement average imply summability of the rooted animal series at $1/3.10588$. Translating a cell to one of two fixed representatives, one per orientation, covers every translation class. This proves $\sum_n T(n)(3.10588)^{-n}<\infty$ and hence the initial upper bound.

## Keeping many lifts of the same animal

Put $R=3.10588$. For an animal $A$, let $F(A)$ count vertices of the unit triangular tiling at which all six incident triangular cells are occupied. The following step strengthens the summability conclusion above.

Fix a placement of the side-seven tiles. Among the $F(A)$ vertices let $s$ be the number which are vertices of these large tiles. Properly three-color the triangular lattice of large tile vertices (for nearest-neighbor basis vectors at angle 60 degrees use the difference of the coordinates modulo three). One color contains at least $s/3$ of the $s$ vertices. The six tiles around distinct vertices in this color set are disjoint **as sets of tiles**, since the three vertices of any one tile have different colors.

Use the component graph from the lift construction. Each selected vertex gives a six-cycle of occupied corner cells in six distinct tiles, hence a cycle on six distinct components. The selected cycles are vertex-disjoint. Independently on each one keep any five of its six edges. The result is a forest in the component graph. Since that graph is connected the forest extends to a spanning tree, for instance by repeatedly adding edges between different components. Lift this tree from the fixed root. All five chosen bonds on every selected cycle survive. The omitted sixth bond cannot survive, because walking around the six distinct tiles would then give a closed nonbacktracking walk in the tree of tiles. Different sets of choices therefore give different lifted occupied sets, since projection on occupied cells is injective and all adjacencies between occupied cells are determined by the lifted set.

The preceding weight comparison applies to every such lift. In particular the sum over lifts of this animal is at least $6^{s/3}$ times its planar weight. Distinct animals project from disjoint sets of lifts. The full adjusted lift sum for this placement is finite by the transfer argument. A uniform translation of the tiling modulo its periods includes any fixed unit-lattice vertex as a large tile vertex with probability $1/49$. Thus $\mathbb E s=F(A)/49$. Averaging the product of this multiplicity and the planar weight over the same finite placements and symmetries as before, AM–GM yields
$$
 \sum_A R^{-|A|}\,\beta^{F(A)}<\infty,\qquad \beta=6^{1/147}.
$$
Here and below the animals are connected sets containing a fixed unit cell. The estimate applies separately to both orientations of that root.

## Spending the extra weight by filling six-cycles

Three-color the **unit** triangular lattice by the same rule. For a fixed color $c$, its six-cell neighborhoods partition all unit cells since each triangle has exactly one corner of that color. Write $F_c(B)$ for the number of these neighborhoods full in $B$. Choose $g>1$ such that
$$
 (R+g)^6-(R+1)^6+1\le\beta.
$$
Define a nonnegative matrix $K_c(A,B)$ on rooted animals. It is zero unless $B$ is obtained from $A$ by filling some of its partially occupied color-$c$ neighborhoods. On allowed pairs use the product of these factors over neighborhoods.

* An unchanged nonfull neighborhood has factor one.
* A neighborhood already full in $A$ has factor $g^6$.
* A neighborhood filled from $j$ occupied cells, $1\le j\le5$, has factor $R^{6-j}(g^j-1)$.

For fixed $B$, possible predecessors can differ only in its full neighborhoods. Dropping connectedness and root constraints in this upper bound, the sum of the factors at a full neighborhood is
$$
 g^6+\sum_{j=1}^{5}\binom6j R^{6-j}(g^j-1)
 =1+(R+g)^6-(R+1)^6\le\beta.
$$
Consequently the column sum is at most $\beta^{F_c(B)}$.

Conversely for fixed $A$ every choice of touched neighborhoods to fill keeps it connected, because each six-cycle meets $A$. In the sum weighted by $R^{-|B|}$, the $R^{6-j}$ factor exactly cancels the cost of the added sites. The two choices in a partially occupied neighborhood contribute $1+(g^j-1)=g^j$. Thus
$$
 \sum_B K_c(A,B)R^{-|B|}=g^{|A|} R^{-|A|}.
$$

Compose the three matrices in a fixed order $K=K_0K_1K_2$. All intermediate sets lie between the initial and final sets by inclusion. Summing backwards from $B$, every intermediate number of full neighborhoods of a color is at most its final number, so the total column sum is at most $\beta^{F(B)}$. Summing forwards from $A$, every intermediate size is at least $|A|$, so the weighted row sum is at least $g^{3|A|}R^{-|A|}$. Nonnegativity now gives
$$
 \sum_A(g^3/R)^{|A|}\le
 \sum_{A,B} K(A,B)R^{-|B|}\le
 \sum_B \beta^{F(B)}R^{-|B|}<\infty.
$$
The two root orientations together cover all translation classes. Taking the radius of convergence yields $\lambda_T\le R/g^3$. The program uses $g=1.00000175$, verifies the budget by raising to power 147, and checks $R/g^3\le3.1058637$ with exact rationals.
