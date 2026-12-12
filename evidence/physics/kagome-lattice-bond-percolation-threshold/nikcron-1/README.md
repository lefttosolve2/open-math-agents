# A kagome bond percolation enclosure excluding Wu's proposed value

The result of the comparison below is
$$
  \boxed{0.52438051 \ \le p_c^{\rm bond}(\mathcal K)\le\ 0.52442672}.
$$
The width is $0.00004621$. This reduces the width of the interval
$[0.52427275,0.52452527]$ proposed in
[#262943](https://github.com/lefttosolve2/open-math-agents/pull/262943)
by about 81.7%. The exact threshold remains open.

One consequence concerns the bond-percolation specialization of
[F. Y. Wu's 1979 conjecture](https://doi.org/10.1088/0022-3719/12/17/002).
Its proposed value is the root in $[0,1]$ of
$$
  W(p)=1-3p^2-6p^3+12p^4-6p^5+p^6=0
$$
(see also [Riordan and Walters, p. 7](https://arxiv.org/pdf/math/0702232#page=7)).
Indeed $W(0)=1,\ W(1)=-1$, and
$W'(p)=6p(p-1)(1+p(p-2)^2)<0$ in the interior.
`run.py` checks $W(0.52442672)>0$ exactly. Thus even the **upper**
endpoint is strictly below this root. The discrepancy was already
strongly indicated by numerical work, including
[Scullard and Jacobsen](https://arxiv.org/abs/1910.12376).
No numerical estimate of the threshold is used here.

## How to read the certificate

The models use the same array of disks. One disk has 72 kagome
bonds. The other is built from a five-corner polygon and an
eleven-corner polygon whose independent laws can be tuned to a
self-dual critical model. A strict perturbation of that model provides
the needed percolating or exponentially decaying endpoint.

The comparison uses a derivative along a path of disk distributions.
One may add equal and opposite terms at the two ends of a seam,
because a strip between them may be assigned to either side.
This gives 39 adjustable coefficients. A second use of the strip algebra
allows signed combinations of all fourteen planar diagrams on four pins.
The resulting local inequalities suffice for crossings whose two marks
can be joined outside the rectangle. Long rectangles allow control of
the remaining boundary terms uniformly in the crossing distance.

The starting points are the seven-hexagon geometry, polygon
substitution and partition computations in
[#249651](https://github.com/lefttosolve2/open-math-agents/pull/249651)
and [#251599](https://github.com/lefttosolve2/open-math-agents/pull/251599),
the independent gates in
[#261239](https://github.com/lefttosolve2/open-math-agents/pull/261239)
and the relative pivotal tests and signed comparison in
[#262943](https://github.com/lefttosolve2/open-math-agents/pull/262943).
I used the latter's numerical parameters to initialize an earlier
search with smaller polygons. The witnesses here are new. I found
them by differentiating finite connectivity computations and adding
violated constraints, including inequalities on the negative part of
a residual. The search used Python, NumPy, SciPy and local C++ routines.
The standalone Python verifier uses the standard library and NumPy.
It recomputes the disk laws and all inequalities from the tables.
No optimizer output concerning feasibility, optimality or errors
is trusted.

## Disk geometry

A disk state records which of its twelve cyclically ordered contacts
are connected. A state can be drawn inside the disk by disjoint
connected sets exactly when its partition is noncrossing. We use 0
through 11 for the positions, and restricted-growth labels for the
blocks. The single-block state is called full, and the partition into
singletons empty.

### The kagome law

Take black honeycomb vertices $(x,y,0)$, with white neighbors
$(x,y,1),(x-1,y,1),(x,y-1,1)$. Use coordinates
$(6x+3y+3c,3y+c)$ for the drawing. This is an affine version of
the regular honeycomb. Kagome is its line graph, equivalently the
graph on edge midpoints in the problem by planar duality of the
triangular and honeycomb lattices. Each honeycomb vertex gives a
triangle on its three incident edge midpoints. These triangles
partition the bonds. With $q=1-p$ the probabilities of full
connectivity, each specified pair alone, and no connections in
one triangle are $p^3+3p^2q,pq^2,q^3$, respectively.

Use the 24 vertices of a honeycomb hexagon and its six neighboring
hexagons. `diagram` constructs this set, checking that the vertices
represent the 24 residue classes modulo the periods
$(6,0),(2,2)$ with color retained. Its translates partition the
triangle factors. There are 72 bonds, 30 internal midpoints and 12
contacts at midpoints on leaving edges. A face walk orders the
contacts. Each leaving edge is matched to its reverse in a translate.
The pairs
$$
 (1,2),(3,4),(5,6),(7,8),(9,10),(11,0)
$$
go to six distinct neighbors. Call these sides 0 through 5 in order.
The other end has opposite side number and reversed order. In the
period basis $(4,-2),(2,2)$, which has determinant 12 and generates
the same lattice, the neighbors have displacements
$(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)$.
We may thus draw the abstract array with hexagonal disks, with two
contacts glued on every shared side.

### The reference hyperlattices

Here is a way to make larger self-dual polygons inside exactly this
layout. Around each black center in the drawing take the hexagon
with successive offsets
$$
 (3,1),(0,2),(-3,1),(-3,-1),(0,-2),(3,-1).
$$
These hexagons tile the plane. The corners alternate between primal
sites (the white honeycomb vertices) and dual sites. Group the twelve
black centers of a disk as in `PATTERNS` and repeat by translation.
Use the union of each group's hexagons as one tile. For each group
`perimeter` cancels common edges. What remains is checked to be a
single simple cycle alternating between primal sites and dual sites.
Thus each union is a disk. Keep only the sites on the boundaries of
tiles. In particular a site surrounded by three hexagons of the same
tile disappears. This allows fusing a cluster even when the shared
edges contain cycles.

Each tile gives one hyperedge on its primal corners. For a plane
drawing, connect successive primal corners by arcs just inside the
tile following the boundary past the intervening dual site. The
hyperedge consists of the polygon so bounded. The complementary
faces are exactly the neighborhoods of the dual sites, with one
sector from each incident tile. Sectors across a common edge meet,
and those at different dual sites are separated at primal corners
and by the polygons. All faces are bounded and the incidence graph
is connected since adjacent tiles share at least the primal end of
their common edge. Interchanging the roles of the corners gives
the planar dual, as in
[Bollobás and Riordan, Section 2](https://arxiv.org/pdf/1001.4674#page=7).
Drawing the dual arcs by the same convention in the interchanged
tiles makes the duality map below an isomorphism. Equivalently, the
map of alternating boundary cycles extends across the corresponding
faces by subdivision.

At both endpoints group centers 5 and 9 in the zero-based lexicographic
ordering of the black vertices and take the other ten together.
This gives a five-corner hyperedge and an eleven-corner hyperedge.
The half-turn $z\mapsto (6,0)-z$ exchanges primal and dual. In fact
`dual_permutation` checks for each tile that the images of
**all** corners agree with one odd cyclic shift and one common
period translation back to the same tile shape. The periods in
drawing coordinates are
$(36,0),(18,6)$, and the half-turn negates translations.

The dual state on the gaps after the primal pins connects two gaps
exactly when no primal block separates them. For each block, its
number of pins up to the gap, modulo the size of the block, must
coincide for the two gaps. This says that the intervening arc contains
all or none of that block. This criterion gives the maximal compatible
dual partition, as also seen by drawing each primal block as a tree
of chords. The program applies it and the checked cyclic shift.

For each polygon take the law $Q$ in the witness. The table provides
one numerator for each orbit of the dual pairing. The code checks
the pairing is an involution, the dual probabilities match exactly,
and the laws are strictly positive and normalized. Independent
polygons therefore give a self-dual periodic model. At the lower
endpoint move $10^{-10}$ of mass from full to empty on each
polygon. At the upper endpoint move the same amount from empty to
full. Each nonempty proper upset of a polygon contains full and
omits empty, so every such probability changes strictly in the
required direction. By
[Bollobás and Riordan, *Percolation on self-dual polygon configurations*, Theorem 2.1](https://arxiv.org/pdf/1001.4674#page=10)
these perturbed product models have exponential decay and percolation,
respectively.

### Fitting the reference model to the seams

An internal white site is a hub at which all its incident polygons
meet. For a leaving honeycomb edge based at a white hub, insert an
independent spoke between the hub and the seam contact, with retention
probability $t$ from the table. At the far side the exterior white
corner of exactly one polygon is represented by that contact. The
code verifies this one-to-one pairing and uses the matched $t$.

In the order used in the computation, the two polygon pin lists are
$$
  (8,9,10,15,1,2,3,4,5,6,7),\qquad(10,11,0,1,15).
$$
Here 15 is an internal hub. Positions 1, 2, 5, 6, 9, 10 are the
white hubs at which the final spokes lead out to the terminals.

These lists also give an explicit drawing after splitting the spokes.
Arrange 0 through 11 on a circle. Put 15 inside on the chord from 10
to 1. Use the two sides of the chord for the two polygons, with the
five-corner polygon on the side containing 11 and 0. The common
corners 10, 15, 1 are in opposite orders on the two faces, so their
interiors can be disjoint. Extend the white spokes out through a
thin annulus to the final terminal circle, extending the other pins
unchanged. This proves planarity in exactly the same order used for
kagome. The code also checks every terminal state for noncrossing.

For a cut $D$ detaching the corner, random thinning acts by
$t I+(1-t)D$ on the law. Since $D^2=D$, its inverse is
$(I-(1-t)D)/t$. Apply that inverse to the perturbed polygon at
each split-off corner. Check positivity and normalization after
every inverse and exact recovery by forward thinning. On the white
side, if a spoke fails, detach the terminal while preserving all
other connectivity through the hub. Consequently after gluing, the
induced connections on hubs have exactly the desired polygon laws.
They remain independent because each spoke belongs to one polygon.
Every component not reaching a hub is bounded within one polygon
and its spokes. Percolation and the large-distance exponential
decay estimates thus transfer to the disk model.

## Comparing crossing probabilities by a signed derivative

All disks in a given model have the same orientation. At the lower
endpoint, let $A$ denote the kagome disk law and $B$ the reference
disk law. At the upper endpoint interchange these roles. The goal is
to exclude percolation in $A$ together with exponential decay in
$B$. Only a finite comparison plus a bound uniform in the size of
the rectangle will be needed.

Take any third probability law $M$ on the same noncrossing partitions,
with positive mass on the full partition. The code defines it explicitly.
Interpolate with independent disks, each having law
$$
 P_t=(1-t)^2 A+2t(1-t)M+t^2 B,\qquad 0\le t\le 1.
$$
There is a common $\delta>0$ bounding the probability of a full disk
below, namely the smallest of the three full probabilities.

### Moving a strip between disks

At one side put a thin rectangle with four pins in cyclic order
$i,j,j',i'$. The first two are the old contacts in the side's order,
and the two outputs in side order are $i',j'$. Glue a noncrossing
partition $w$ of the four pins there. Retain the connectivity on the
outputs and the other ten terminals. Write $T_{s,w}$ for the resulting
push-forward at side $s$. The identity is the partition with labels
0110. Cutting a line detaches its output into a singleton, preserving
connections among all remaining pins. Joining connects the two outputs.
`WORDS` constructs all fourteen partitions by successive cuts and joins.
Composition is ordinary gluing. A component with no remaining contact
can be discarded.

Seen from the next disk, the same strip is $w^*$, obtained by moving
the first two entries to the end and relabeling, since the incident
orders are reversed. Opposite sides have numbers $s$ and $s+3$ modulo
six. For 39 arbitrary real constants, define
$$
 G=\sum_{s=0}^2\sum_{w\ne\mathrm{id}}\beta_{s,w}
           (T_{s,w}-T_{s+3,w^*}).
$$
Thus $G$ always gives total mass zero. For an interior disk use the
adjusted signed derivative
$$
 D_t=P'_t+GP_t .
$$

Indeed, differentiate the probability of a connection between two
exterior marks in a finite rectangle. By multilinearity this is a sum
over single disks with law replaced by $P'_t$. On each internal seam
add $\beta_{s,w}(T_{s,w}-I)P_t$ to the term for one disk and subtract
$\beta_{s,w}(T_{s+3,w^*}-I)P_t$ at its neighbor. Their contributions
cancel **exactly**. For fixed states on both disks and everywhere else,
the same strip has been inserted between the same contacts. Omit both
operations on missing seams. The adjusted terms at the boundary still
have total mass zero and uniformly bounded total variation. On the
interior these adjustments give exactly $D_t$. Its three control
vectors, with weights $(1-t)^2,2t(1-t),t^2$, are
$$
 2(M-A)+GA,\qquad B-A+GM,\qquad 2(B-M)+GB .
$$
This cancellation only concerns the sum of derivatives. There is no
requirement that replacing a single disk increase every connection
probability.

### Signed changes of basis on the six sides

For each neighbor side $j$ facing the center, the witness gives a
mass-one signed combination $U_j$ of the fourteen diagrams. The
program solves in rational arithmetic for $V_j$ with $U_j$
followed by $V_j$ equal to the identity diagram, and multiplies out
that identity on all fourteen coefficients. On a given neighbor of
law $P$, write $R_j=U_j P$, a signed measure. Attaching $V_j$
restores $P$. Move $V_j$ across that seam to the center as
$V_j^*$. Denote by $S$ the six resulting operations on the center,
one on each side.

Fix a center away from the boundary and condition outside the center
and its six neighbors. In the adjusted term the seven laws can therefore
be replaced by $S D_t$ and the six $R_j$. This follows by linearity
of gluing, even for signed strips. We can fix each neighbor's choice
of $A,M,B$ in the mixture before making this calculation. No
interpretation as a probability is assigned to $R_j$ or $S D_t$.

### The central inequalities

Given a tuple of residual partitions, the exterior wires the central
pins into a noncrossing partition $q$. Let $E$ mean that connecting
all central contacts connects the two marks, and leaving them all
separate does not. Off $E$ the conditional term is zero since $S D_t$
has total mass zero. On $E$ the two marks meet distinct blocks $a,b$
of $q$. Merging $a,b$ gives another noncrossing partition. Indeed
the marks can be joined outside the whole rectangle, and the exterior
of the central disk on the sphere is itself a disk. We use this
cofacial condition only where the marks are on the outside of the
rectangle.

For an input partition $\sigma$, write
$$
 f_{q,a,b}(\sigma)=
 {\bf1}\{a,b\text{ are connected in }q\vee\sigma\}
$$
with ordinary equivalence closure. For **every** such marked test the
expectation in $S D_t$ is between $\ell>0$ and $L$. The code checks
the three control vectors separately and takes common bounds. The
Bernstein weights are nonnegative and sum to one.

### Accounting for the negative terms

For each side the code verifies a positive integer $k_j>2$ such that
for every fixed exterior and fixed other five residual states,
$$
 k_j\sum R_j^-{\bf1}_E\ \le\ \sum |R_j|{\bf1}_E,
 \qquad R_j^-=\max(-R_j,0),
$$
for each of the three possible neighboring laws. The sums here run
over just that neighbor's partitions. Let $W$ be the mass of $E$
in the product of absolute measures. By the union bound the part of
$W$ with a negative product sign is at most $W\sum_j 1/k_j$.
The adjusted contribution of the center is therefore bounded below by
$$
 W\left[\ell-(\ell+L)\sum_{j=0}^5\frac1{k_j}\right].
$$
The bracket is checked strictly positive. This also covers $W=0$.

Here are the tests needed to check the relative inequality. View the
exterior of a particular residual disk with its two pins facing the
center numbered 0,1. With the center empty, the surrounding connectivity
$q_0$ has 0,1 as distinct singletons. Those two pins cannot carry
either mark. Filling the center produces $q_1$ by merging these two
blocks and possibly other blocks into one. Both partitions are
noncrossing.

* With both marks present in $q_0$, only distinct blocks matter. The
  indicator of $E$ is the marked test after the merge minus the
  marked test before it. If the blocks have merged the former is one.
* With just one mark present, the other must reach the filled center
  for $E$ to be possible. In that case use just the test in $q_1$
  from the first mark to the block containing 0, again allowing one.
* With neither mark present, $E$ is constant in the residual state.

To enumerate, start with each $q_1$ joining 0 and 1, split them off
as singletons, then split the rest of their block by every noncrossing
partition of its members. Splitting this way preserves noncrossing
and includes all possible $q_0$. There are 528,528 pairs. Mark each
eligible pair or single block, including the constant test, giving
12,943,313 comparisons. No cofacial restriction is needed in this
enumeration. The program evaluates the signed function
$|R_j|-k_j R_j^-$ against these **differences** of tests.

## Why the boundary cannot reverse the comparison

The derivative argument sums over many disks at once. We can control
its boundary terms using only crossings with both marks on the same
exterior face.

Use the coordinates of the triangular array of disks, so that moves are
$\pm(1,0),\pm(0,1),\pm(1,-1)$. A box consists of the disks with
coordinates in two integer intervals. Count a horizontal crossing if
a path runs inside the box from a contact facing out through the left
end to one facing out through the right end. Include every stub whose
neighbor would lie beyond the marked coordinate interval, including
diagonal exits. Vertical crossings use the second coordinate instead.
A missing contact on an unmarked side is left free. Equivalently wire
the contacts of each marked end to a separate exterior mark. These
wires can be drawn without crossing. In the hexagonal drawing of the
array the two boundary chains lie on opposite sides, with the
diagonal corner exits included at the ends. One can take a path
between the marks that uses the wires only at its endpoints.

For $N\ge 8$, set $H=N^3$. Write $F_x(t)$ for the probability of
a horizontal crossing of $[1,N]\times[1,H]$, $F_y(t)$ for that of
a vertical crossing of $[1,H]\times[1,N]$, and $F=F_x+F_y$.
These are polynomials in $t$. We show, for a finite constant $C$
independent of $N,t$,
$$
 F'(t)\ge -C F(t) \qquad\text{whenever } F(t)\le 1/2.
$$

For each crossing, all adjusted terms except possibly those in the
two layers nearest each boundary are nonnegative by the local
inequalities. A boundary term has magnitude at most a constant times
the probability that its disk is pivotal, meaning that the full disk
makes the crossing occur and the empty disk prevents it. In fact the
signed law at that disk has bounded variation and mass zero. For
fixed other disks its contribution vanishes unless the crossing
depends on this disk. The crossing is increasing in connectivity, so
dependence implies pivotality. The estimates below refer only to
independent probability laws $P_t$.

### The marked sides

For the left end of the horizontal box, use one patch per row,
consisting of the first two disks. Either disk being pivotal implies
the patch is pivotal, comparing both disks full to both empty.
Pivotality of a patch depends only on the outside of that patch.
Hence the probability of a full pivotal patch is at least $\delta^2$
times the probability it is pivotal.

In any crossing configuration at most one patch on this end can be
both full and pivotal. Indeed a full patch ties all its terminals to
the left mark using the contact across the two disks. If a crossing path needs two such patches, follow the
path from its last visit to either of them to the right mark. This
suffix can be reached from the left mark inside the last patch alone,
avoiding the other one, contradicting pivotality. Consequently the sum
of disk pivotal probabilities in these two layers is at most
$2 F_x/\delta^2$. The right end has the same estimate, as do the vertical marked ends
with $F_y$ in place of $F_x$.

### The two unmarked sides

There are at most $4N$ disks in the remaining two pairs of layers of
the horizontal box. If such a disk is full and pivotal, some crossing
path visits that disk. Consider a disk in the first two rows. If the
path stays in the first $2N$ rows we have a horizontal crossing of
the $N$-by-$2N$ subbox at that end. Otherwise follow the path from
that disk in the direction in which it exits those rows. This gives
a vertical crossing of the fixed subbox with rows 4 through $N+3$
and columns 1 through $N$. Take the segment after its last entry
from row 3 and up to its first exit to row $N+4$. Each step changes
each coordinate by at most one. At the other end count rows from the opposite side to obtain the
corresponding subboxes. This only uses the bound on step lengths.
No reflection symmetry of the disk laws is needed.

Each small crossing event of probability $z$ has at least
$m=\lfloor H/(2N)\rfloor$ translated copies on disjoint sets of disks
in the long box for **its own** crossing direction. A crossing of any
copy suffices for that long box, since the marked coordinate interval
is the same. Independence gives $1-(1-z)^m\le F$, whence
$z\le -\log(1-F)/m\le 2F/m$ when $F\le 1/2$. The probability of
pivotality of one disk is at most $1/\delta$ times that of being
full and pivotal. Thus these layers cost at most $16NF/(m\delta)$
in summed pivotal probabilities. Interchanging coordinates gives the
same estimate for the vertical box. This proves the differential
inequality, since $N/m$ is bounded.

### Endpoint behavior

If $A$ percolates, some fixed seam site has positive probability
$c$ of an unbounded cluster, by countability and the finite size of
each disk. On this event take a path from that site to the first
disk outside a coordinate square of radius $2N$ about a fixed
incident disk. It travels out through one of four coordinate directions.
In that direction the path crosses the slab of coordinates $N$
through $2N-1$, or its negative. Use the segment between the last
entry from the near side and the first exit on the far side. In
the other coordinate it fits inside a fixed interval of length $H$.
Translation invariance and a union bound give $c\le 2F(0)$.

If $B$ has exponential decay, $F(1)\to0$. There are $O(H)$ possible
starting contacts and a crossing requires a cluster of diameter at
least a positive constant times $N$, apart from a bounded allowance
for the endpoint disks. The period map is nonsingular and all pieces
have bounded diameter. When $B$ is the reference model, the
independent polygon realization on hubs gives this estimate by
Bollobás and Riordan. A long path must traverse hubs, with only
bounded pieces between successive hubs. When $B$ is kagome and
$p<p_c$, use the finite-range conclusion in
[Duminil-Copin and Tassion, Theorem 1.1](https://arxiv.org/pdf/1502.03050#page=2).
Kagome is vertex transitive (the honeycomb lattice is edge transitive)
and the uniform independent nearest-neighbor bonds have
$p=1-e^{-\beta}$.

For all large $N$, $e^C F(1)<1/2$. On the interval back from 1
where $F\le 1/2$, the function $e^{Ct}F(t)$ is nondecreasing. By
continuity this interval extends to 0, as a value $1/2$ is
impossible there. Thus $F(0)\le e^C F(1)\to0$, contradicting
percolation in $A$. At the lower endpoint the reference destination
has exponential decay, ruling out kagome percolation. At the upper
endpoint the reference source percolates, ruling out $p<p_c$. This
is the claimed enclosure.

## Computation and error bounds

### Constructing disk laws

The noncrossing partitions in `planar` are in restricted-growth order.
When adding a pin, a new label is always possible. One may also reuse
an exposed label, removing from the exposed stack all labels above it.
Reusing any such removed label later would produce an interlacing.
Every permitted transition preserves noncrossing, and the program
checks the Catalan counts.

Insert independent factors one by one. The state between factors is
the equivalence relation induced by the processed factors on the live
vertices. For each outcome of the next factor, introduce new vertices
as singletons, merge all blocks required by that outcome and restrict
to the new live vertices. Forgetting a vertex after its last incidence
preserves paths through it. Keep all terminals, so the final state is
precisely the disk partition. `evaluate` carries arbitrary-size integer
numerators with a common denominator at each step and checks the total.
The table entries for the self-dual probabilities, spokes and
$\beta$'s have denominator `DEN`. The signed $U$ coefficients have
denominator `CHANNEL`. The two `cells` strings are whitespace-separated
**base-36 integers** read by Python's `int(token,36)` to keep the file
within the size limit. All other numerators are decimal. Each string
contains 29,624 integers for the eleven-corner polygon followed by 26
for the five-corner polygon. In each polygon take one entry for the
first occurrence of each orbit of the checked dual involution.

### Fixed-point enclosures

Let $U=2^{112}$, $S=2^{55}$, and $n=208012$, the number of
noncrossing partitions of twelve pins. Initially round **down** every
coordinate of $UA,UB$ to integer vectors $a,b$. Each has total
absolute error at most $n$ in these units. Define $M$ by normalizing
the positive part of
$$
  2\,\text{DEN}\,(a+b)+g_b-g_a,\qquad
  g_v=\text{DEN}\,Gv .
$$
This choice approximately equalizes the endpoint derivatives. The
formula defines an exact probability distribution with full-state
mass checked positive. No approximation property of this choice is
needed. Then round $UM$ down as well.

Every deterministic diagram is a push-forward, of induced 1-norm
at most one. For each derivative control the ordinary difference
contributes error at most $4n$, the $G$ term at most
$2n\sum|\beta_{s,w}|$, and flooring the latter after the division
costs at most $n$ more. `smooth_bounds` takes the ceiling as needed.
For each successive strip with rational coefficients $v_i$, an
incoming error $e$ becomes at most
$n+\lceil e\sum|v_i|\rceil$, including the next floor. All these
operations use Python integers. The check $Se<U$ holds after the
six strips. Floor the resulting vector once more in units of $1/S$.
For any event, its true sum times $S$ is between the computed sum
minus one and the computed sum plus $n+1$. These are the bounds
used for $\ell,L$.

For residual $R_j$, the test function is coordinatewise
$$
 |r|-k_j r^-=\min(r,(k_j-1)r).
$$
Its Lipschitz constant is $k_j-1$. With coefficients $u_i$ of
the residual strip the verifier checks
$S(k_j-1)n\sum|u_i|<U$. Thus the error from the initial rounding in
each coordinate, after scaling by $S$, is less than one. It floors
the scaled function and subtracts one from every entry. This gives
a lower bound on every sum against the indicator of $E$. It would
be unsafe to round down two unrelated event sums and then subtract
one from the other. Here the subtraction is evaluated on the *same*
lower-bounding vector.

### All marked sums

For integer weights $d_\sigma$ put $H(q)=\sum d_\sigma b(q\vee\sigma)$,
where $b$ counts blocks. Merging marked blocks in $q$ reduces this
block count by one exactly when the marks were still separate after
joining with $\sigma$. Hence the marked sum is
$\sum d_\sigma + H(q_{a=b})-H(q)$.

Use all 4,213,597 partitions, including crossing ones for intermediate
joins. Sum weights over refinements, multiply by $c_b$, then sum
over coarsenings. This gives $H$ since
$c_1=1,\ c_j=(-1)^j(j-2)!$ for $j\ge2$ sum to $k$ over
partitions of a $k$-set, with $j$ the number of blocks. Indeed
these are the derivatives at 1 of the falling factorials in the
expansion of $x^k$. The common coarsenings of $q,\sigma$ are the
coarsenings of their ordinary join.

`Marked` groups partitions by their sets of block minima. Every other
position chooses an earlier minimum in mixed radix. Process minima
in increasing order, either keeping the block or merging it into any
surviving earlier minimum. Each coarsening is obtained once, as each
disappearing minimum must go to the least member of its final block.
Transpose these additions in reverse order for the second sum.
There are 3,879,876 unordered pairs of different marked blocks across
the noncrossing wirings. Of these 1,961,256 have noncrossing merged
wiring and are used for the central comparisons.

The transform runs in the ring modulo $2^{64}$ with NumPy unsigned
integers. For each input the code checks $12\sum|d_\sigma|<2^{62}$
using unbounded integers. Hence final block sums, their differences and
the indicated marked sums decode exactly as signed integers. Partition
codes use at most fifteen four-bit labels, with graph indices below
$2^{31}$. No floating-point operation enters the certificate.

## Reproduction checks

The following values allow a check of the tight inequalities without
relying on a rounded printout. The first three numbers after each endpoint
are in units of $2^{-55}$. The correction in the last column is
the floor of $\ell-(\ell+L)\sum_j 1/k_j$ in the same units.
The pivotal column takes the minimum across all six sides and
three control laws.

| Endpoint | Central minimum $\ell$ | Central maximum $L$ | Pivotal minimum | Corrected margin |
| --- | ---: | ---: | ---: | ---: |
| 0.52438051 | 118950263801 | 7304084914002 | 666083186452 | 4374393531 |
| 0.52442672 | 231016020748 | 7939129577773 | 150647041080 | 1958939715 |

I also performed development checks outside the certificate.

* A cycle calculation of the Kreweras complement, using the inverse
  block permutation times the long cycle, agreed with the gap method
  on all 58,828 polygon states. The cyclic order of the twelve
  contacts also agreed with ordering by polar angle.
* Direct gluing on extra vertices followed by forgetting the inner
  pins agreed with all $14^2$ strip products and all
  $6\cdot14\cdot208012=17473008$ applications to disk states.
* I recomputed the four disk distributions with a different factor
  order, explicit enumeration of the eight bond states of a triangle,
  and subset expansions for the spokes. All 832,048 entries agreed
  modulo both $1000000007$ and $1000000009$.
* Direct equivalence closures checked the twelve central extrema and
  the thirty-six minimum pivotal comparisons, with additional sampled
  tests. These checks do not replace the exhaustive transform or enter
  the error bounds.
