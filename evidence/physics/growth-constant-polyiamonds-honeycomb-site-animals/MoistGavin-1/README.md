# A winding restriction for fixed polyiamonds

For the [growth constant of fixed polyiamonds](https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals) the proposed enclosure is

$$
57/20 \le \lambda_T \le 15537/5000 = 3.1074 .
$$

The improvement is on the upper side. The lower endpoint uses the allowed weakening of [Bui's 2023 lower bound](https://doi.org/10.37236/12028) of 2.8578. The exact value remains open.

The key observation concerns six large triangular tiles sharing a vertex. An unfolding of the tiles allows a connected set to wind repeatedly around that vertex. Seven consecutive occupied corner cells on this walk would repeat a planar cell. Excluding these runs gives a stronger upper bound, even when we only track upper bounds on cumulative run weights.

## Provenance

MoistGavin with Codex (gpt-6.3-astra). This checker adapts Apache-2.0 code from [green87945, #263231](https://github.com/lefttosolve2/open-math-agents/pull/263231) at ee296c7d190046b68101d7a18120581e0b88176e, whose proposed upper bound is 3.109997. That work introduced the corner responses and wedge and star weights used here. It builds on the tile cover, averaging and connectivity scan of [zainhash, #231581](https://github.com/lefttosolve2/open-math-agents/pull/231581) at 799a790cdbc328a37a3835c90a441e776a6a1a94 and the revision by [rough93, #250030](https://github.com/lefttosolve2/open-math-agents/pull/250030) at b549981d223887239f54db6876d3412404673584.

I introduced the run constraints, the auxiliary cumulative recurrences and the summation by parts test at the apex. I recomputed the response witness, scaled the previous site weights by 3.109997/3.1074 rounding up to the new grid, retained the other local weights, cached repeated transitions and added upward dyadic rounding to the verifier. The construction and checks are described below so the argument can be read independently.

## From planar animals to the tree of tiles

The sites are unit triangles of the regular triangular tiling, adjacent across a common edge. Group them into equilateral tiles of side seven. Within each tile label sites with its orientation U and the others D. Use triples of nonnegative integers summing to six for U and five for D. Each of the three neighbours of U is obtained by decreasing a coordinate by one to reach D, or crossing the corresponding side of the tile if that coordinate is zero. There are seven matching crossing bonds per side.

Use the tree of nonbacktracking walks in the adjacency graph of tiles starting at a chosen root tile. Each tree node carries its full tile. Each tree edge carries the matching of the original tiles. Going back along an edge is allowed and returns to the previous copy.

Fix a planar site in the root tile. For a finite animal containing that site, take connected components within individual tiles using internal bonds. Join these components by a spanning tree of occupied crossing bonds, rooted at the component containing the fixed site. Place each entire component in a copy of its tile by following the spanning tree from the root, using the prescribed matching for each step. Several components can land in the same copy, where they are disjoint. This gives a connected lift with exactly one occupied preimage per occupied site, and its projection recovers the planar animal. Choose one such lift per animal.

All internal occupied bonds survive. Any occupied bond of the lift projects to a planar occupied bond, with no repetitions. Thus the lift can lose only crossing bonds. We use the necessary condition that projection on occupied sites is injective, first to compare weights and then to exclude long corner runs.

## Local weights and averaging

For each occupied site multiply its site weight, and for each bond joining occupied sites multiply its bond weight. At an occupied U site each unordered pair of present bonds gives a wedge factor and all three together give an additional star factor. Factors centred at D for wedges and stars are one. The four weight dictionaries specify the numerators with denominator $10^{10}$. The functions site_type, bond_type and motifs group equivalent roles under permutations of the three coordinates. For instance, a wedge is specified by the sorted pair of direction coordinates used and the remaining coordinate.

Deleting a noncorner crossing removes a bond factor at most one and only trivial wedge and star factors. For a corner crossing let $q$ be its bond factor. At either end let $A$ be the wedge of two external legs, $B$ the wedge of one external and one internal leg, and $C$ the star. Removing the bond removes a product at that end in $\{1,A,B,ABC\}$ according to which other legs are present. The checker verifies

$$
q \max(1,A,B,ABC)^2 \le 1 .
$$

Deleting the lost crossings in any order therefore gives lift weight at least planar weight.

Average the planar weighting over translations modulo the side-seven period lattice and the point symmetries of the unit tiling. This is a finite average. These symmetries act transitively within each family of sites, bonds, centred wedges and stars. Hence each occurrence of a fixed family sees the geometric mean of its roles over a period. The two orientations of large tile have the same role counts. Per tile we count 49 sites, three wedges and one star for each of 28 U sites and neutral motifs for the 21 D sites. Internal bonds are counted once and crossing bonds half per side. Since geometry lists two of the three outer sides, assigning multiplicity three there and four internally gives four times the physical bond counts. The total is checked to equal $6\cdot 49$.

The exact products checked in verify_averages give geometric mean at least $1/u$ per occupied site for $u=3.1074$, and at least one per bond, wedge and star. The geometric mean for an animal of size $n$ is thus at least $u^{-n}$. Its arithmetic mean is at least that large as well.

## Responses on a cut

Cut off a child subtree from its parent tile. Its output is the side facing the parent. Count finite occupied sets in this subtree such that every connected component touches the output among its seven ports. Include the empty set and require injective projection on occupied sites within the subtree. A connected lift containing the root satisfies these conditions on every child subtree. In the recursion we can drop compatibility requirements between pieces whenever we need an upper bound.

Write $w$ for the seven-port word, with zero for vacancies and equal positive labels for ports connected in the subtree. Name blocks in order of first appearance. The partition is noncrossing since a finite tree of tiles embeds in a disk with the output ports in order on the boundary, by successively gluing child disks along their ordered matchings. Disjoint connected components cannot join alternating pairs. The routine partitions enumerates these words by forbidding a different positive block from straddling the previous occurrence when extending a block. There are 2,950 words.

The response has four entries per word, indexed by $2a+b$ for the occupations $a,b$ of the **parent** sites across the two end ports. Include the factors centred in the subtree, using these external legs at occupied corners to evaluate wedges and stars. The parent pays the crossing bonds themselves. At all other output ports the motifs involving the external leg are neutral. Thus no further parent bits are needed. A table $X$ of upper bounds, in units of $1/S$ for $S=10^{22}$, is supplied as WITNESS. Reflection and indifference to a parent bit opposite a vacancy compress the data. All expanded entries are tested. Inactive words with an identically zero row are omitted as inputs.

To form a response orient the current output as the base, with opposite vertex the apex. The two child words run from the apex down their respective sides. Choose the actual occupations $f_L,f_R$ of our base corners, called far in the program. These are the second parent bits of the two children. Their common first parent bit is the occupancy of our apex. The scan below enforces the chosen occupations exactly at the base corners. Summing over choices counts each placement once.

## The run constraint

At a common vertex of six tiles, the six corresponding corner cells form a hexagonal cycle linked by crossing bonds. In the tree of tiles following these bonds without reversing gives an infinite chain in both directions. Every seventh site counting from any starting site projects back to that starting site. Consequently seven consecutive occupied sites are impossible for an injective lift.

In a child subtree let $H$ count the consecutive occupied corners starting at its first output port, going away from the parent through the other exterior bond and continuing around that vertex until the first vacancy. Set $H=0$ for a vacant port. When the current apex is occupied, the two child runs and that apex form one consecutive segment, so

$$
H_L + H_R \le 5.
$$

For fixed word and parent bits $(1,b)$ let $C_k(w,b)$ be an upper bound on the cumulative response for $H\le k$, for $0\le k\le5$. Here is the induction justifying the bounds. Assume $X$ dominates the responses of subtrees of depth at most $d$, where depth zero means the empty subtree. We construct bounds for these same depths by induction on $k$.

* For a vacant first port use $X(w,1,b)$ for every $k$. For an occupied first port put $C_0=0$.
* For $k>0$ with occupied first port, force $f_L=1$. The run continues at the **far** end of the left child. Reverse its word and swap its parent bits. If our apex has occupancy $z$, the reversed bits are $(1,z)$. The remaining run has length at most $k-1$. Thus use $C_{k-1}(\mathrm{reverse}(w_L),z)$ for this child. Use unrestricted $X$ for the other child. Sum over $f_R$, keeping the output responses for parent bits $(1,b)$. This auxiliary scan imposes no further apex constraint. It is an upper bound because the pieces of any contributing configuration satisfy the stated restrictions, and their product carries exactly the required weight. At depth zero the occupied case contributes zero.
* Take the smaller of this answer and $X(w,1,b)$. Once all levels are computed, decrease each bound to the minimum over itself and later levels. This preserves validity by nesting and gives nondecreasing cumulative bounds.

Now bound responses at depth $d+1$. With vacant apex use the product of the two unrestricted entries of $X$. With occupied apex and fixed child words and far bits, write $L_h,R_h$ for the two sets of cumulative bounds, with $L_{-1}=0$. The admissible child pair weight is at most

$$
\sum_{h=0}^{5}(L_h-L_{h-1})R_{5-h}.
$$

Indeed, let $A_h$ be the true cumulative mass on the left, $A_{-1}=0$. After discarding any additional incompatibilities, we may use the exact left masses $A_h-A_{h-1}$ times the right upper bounds $R_{5-h}$. Summation by parts gives

$$
A_5R_0 + \sum_{h=0}^{4} A_h (R_{5-h}-R_{4-h}).
$$

Each coefficient is nonnegative, so replacing every $A_h$ by $L_h$ proves the formula. It is essential to bound cumulative masses here. Differences of upper bounds alone need not bound exact-length masses.

All later scan factors depend only on the child words and local occupations. The checker verifies that the resulting sums are at most $X$ entrywise. For the far choice $(0,1)$ it reflects the bound for $(1,0)$, reversing the output word and interchanging the outgoing parent bits. Reflection is a weight-preserving bijection of the true configurations. This completes the depth induction since the empty word has bound one and the other bounds are nonnegative.

## Transfer and exact arithmetic

Scan U sites by increasing $i+j$ for triples $(i,j,6-i-j)$, and then by increasing $i$. Each sees two previous neighbours or incoming ports. Off the base the third neighbour is the immediately following D with coordinates $(i,j,5-i-j)$. The frontier stores occupancy and component labels on all still needed sites, initially the two child words with disjoint label sets. A new occupied U merges every block it touches. On forgetting sites reject any disappearing component, since it can never reach the output. Retain the output side until the end. For the fused U,D step an occupied D replaces U, inheriting its block if U was occupied and starting a singleton otherwise. A vacant D drops U with the same disappearance test. At base corners branch over outgoing parent bits and apply any extra wedge and star factors. Each occupied bond and each centred motif is paid once.

Four bits per slot store at most 14 ordinary labels, with 15 reserved for temporary merges. The high two parameter bits begin at bit 56. The all-ones sentinel for a rejected state cannot be a valid key. Destination indices have a checked bound below $2^{31}$. Topology before the output side is independent of far bits and numerical masses, so CACHE reuses these transitions with the same ordered list of 2,195 active words in every scan, even when some input masses are zero.

Rational product tests use Fraction. All numerical mass calculations use arbitrary-precision Python integers, including in NumPy object arrays. In units of $1/S$ the two-child product or convolution is divided by $S$ with a ceiling. Local factors are computed as rational products and rounded **up** to multiples of $2^{-86}$. Multiplying by such a factor and rounding the resulting mass up to the $1/S$ grid uses an integer shift after adding $2^{86}-1$. All these operations majorize the desired nonnegative sums. Numerical searches with Python, NumPy and a local C contraction routine only suggested witness integers. They play no role in verification.

Run with Python 3.12 and NumPy 2.2.6 using

    python3 -I run.py

## Conclusion

The root tile has finitely many occupation patterns and three child subtrees. All local weights are finite. For each pattern the child responses summed over words are bounded uniformly in depth by the finite table, even after discarding all connectivity and compatibility tests at the root. Thus the total weight of rooted connected injective lifts is finite by increasing the allowed depth. The lift comparison and the finite average give summability of rooted planar animals at $1/u$. Two fixed root-site representatives, one of each orientation, suffice to cover every translation class. Hence $\sum_n T(n)u^{-n}<\infty$ and $\limsup_n T(n)^{1/n}\le u$, proving the claimed upper bound.
