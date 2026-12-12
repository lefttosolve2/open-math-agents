# Square site percolation from complementary strip laws

I obtain the enclosure
$$
  \boxed{\,0.5876528 \le p_c^{\rm site}(\mathbb Z^2) \le 0.59692812\,}.
$$
The interval has width $0.00927532$. Each endpoint uses a separate
auxiliary law with an exact relation between crossing probabilities.

I used the shifted tiles of [#251693, Section 3](https://github.com/lefttosolve2/open-math-agents/pull/251693)
and the two-mark comparison, boundary test ideas and bit-set summation of
[#263195](https://github.com/lefttosolve2/open-math-agents/pull/263195).
I used the numerical fields in that submission at commit
`228a96f3a3b22605f1e47254e28223d86b4706fb` as search seeds.
Its proposed interval is $[0.58401,0.6013191]$.
The main changes here are a self-complementary starting model with random
planar connections on strips of **unequal** widths, a comparison specific
to rectangle crossings, enlarged intermediate laws and more changes of
grouping. The verifier below stands on its own.

## 1. The crossing used for comparison

A rectangular box consists of sites, with the two coordinate directions
pointing right and down. An active site may be joined to others through
specified connections. A crossing joins an active site on one side to an
active site on the opposite side, staying in the box. Write $H$ and $V$
for horizontal and vertical crossings.

A hub in a unit face connects all its active corners. For connectivity one
may draw a star, or add both diagonals between active corners. In particular
this operation preserves planarity when the star is used. A **strip state**
has a subset of active perimeter sites and a noncrossing partition of these
sites. Each block specifies connection within the strip. Consecutive active
sites on its perimeter must be joined. One can draw disjoint connected
sets for the different blocks in the disk bounded by the strip, for
example by using chords in a convex polygon and deforming the disk.

All random strips in a given law are independent. Between distinct
strips, always join nearest-neighbor active sites and use the indicated
hubs. A face used for a hub between strips has its interior outside the
strip interiors. At the edge of a box we may omit hubs crossing the box
boundary. Any pair of their corners remaining in the box is adjacent,
so this cannot change the event. All our boxes respect the strip
boundaries.

## 2. A reference system with an exact crossing relation

Use $4$-by-$4$ tiles translated by $4\mathbb Z^2$. Each tile has a
single column at $x=0$ and a wide strip at $x=1,2,3$ in tile coordinates.
The latter has ten perimeter sites, numbered in the order
$$
 (1,0),(2,0),(3,0),(3,1),(3,2),(3,3),(2,3),(1,3),(1,2),(1,1).
$$
Its two interior sites are unused. The diagram shows the numbering.
A dot in the first column denotes a separate column site.

```
 .   0   1   2
 .   9       3
 .   8       4
 .   7   6   5
```

Join consecutive active column sites. Among the unit faces **outside**
the wide strips, put a hub in each face whose top-left corner has even
coordinate sum. In particular there are two hubs between the column
and the wide strip, at local faces $(0,0),(0,2)$. The column activity
law is invariant under complement. We next describe the symmetry of the
wide strip law.

For a wide strip state $s$, use all vacant perimeter sites as the active
sites of $K(s)$. Join two such sites if no block of $s$ has points
on both open arcs between them. To see the rule, cut the polygon by
noncrossing chords joining each block, for instance a fan from its first
vertex. Two vacant sites lie in the same region exactly when no chord
separates them, equivalently when no block straddles the two arcs.
Thus this is a partition and it can be drawn together with $s$
without crossings. The program checks $K(K(s))=s$ for all 4,376 states.

In particular, one can triangulate the disk so that the monochromatic
connections of the active sites are exactly $s$ and those of the vacant
sites exactly $K(s)$. Draw the chords of both partitions and complete
to a triangulation. An extra monochromatic chord between distinct blocks
of one color would have to cross a connected block of the other, by the
arc rule and the involution. This argument uses a topological polygon,
so collinear sites in the grid cause no difficulty.

The wide strip law is invariant under $K$ followed by the reflection
$i\mapsto 2-i\bmod 10$ exchanging left and right. This is checked
on every state. For the other unit faces, give the vacant color the hubs
complementary to those assigned to the active color. Each face can also
be triangulated to realize both rules. If the colors alternate, use the
diagonal of the color with the hub. In every other case same-color diagonal
endpoints are already joined through a corner of that color.

Consequently a box made of whole strips with at least four sites
in each direction has exactly one of an active
horizontal crossing and a vacant vertical crossing in these respective
connections. This is the elementary Hex property of a triangulated disk.
For example, attach four exterior vertices in a cycle, one joined to
each side, with the horizontal end vertices active and the other two
vacant. Include a triangle at each original corner. Starting at a
bichromatic outer edge, follow the interface through the triangles.
Each triangle it visits has precisely two bichromatic edges. The exit
at another outer edge forces a monochromatic connection between one
pair of opposite exterior vertices along the interface. Planarity excludes
simultaneous crossings.

The reflection $\rho(x,y)=(-x,y)$ preserves the tiling by strips
and exchanges the two parities of unit faces. By independence and the
checked symmetries, the reflected vacant model has the active law.
For $R=[0,4n-1]^2$ on the grid, this proves
$$
 \Pr_{\rm ref}(H(R)) + \Pr_{\rm ref}(V(\rho R))=1.                 \tag{1}
$$
The right side of the reflected box ends with the column at $x=0$. No independence of the two colors,
square symmetry of their law, or criticality theorem for this dependent
model is needed.

## 3. Changing the grouping

We pass between the reference and the independent site model in the
following steps. In each step we compare laws on a common tiling of
the box by squares of $4$ by $4$ sites. Coordinates of tile origins
are taken modulo 4. An H grouping consists of left and right
$2$-by-$4$ halves. V is the transpose. The symbols in this table
specify grouping, independently of the direction of the crossing.

| Step | Origin | Grouping before, after | Center hub before, after | Corner hubs | Hubs at side middles |
|---|---|---|---|---|---|
| 0 | (0,0) | unequal strips, V | in wide state, yes | yes | all |
| 1 | (0,2) | V, H | yes, no | yes | all |
| 2 | (2,2) | H, V | yes, no | yes | top and bottom |
| 3 | (2,0) | V, H | yes, no | no | left and right |
| 4 | (0,0) | H, V | yes, no | no | none |
| 5 | (0,2) | V, H | no, no | no | none |
| 6 | (2,2) | H, V | no, no | no | none |
| 7 | (2,0) | V, H | no, no | no | none |

After the initial change the only separate hubs have both coordinates
odd. All four residue classes of these hubs are present at that point. Step 1 deletes $(1,3)$, step 2
deletes $(3,3)$, step 3 deletes $(3,1)$, and step 4 deletes $(1,1)$.
Each deletion is at local face $(1,1)$, the center of the current
tile. Other surviving classes intersect the tile across a side or at
a corner, giving exactly the last two columns. Step 0 uses the same
boundary rule on the two sides of the comparison. In the reference
law the internal face $(1,1)$ lies inside the wide strip, with
connectivity already specified by its state.

In an H grouping, for a half with local coordinates $x=0,1$ and
$0\le y<4$, the two placements **after** a change are
$(x,y),(3-x,y)$. Then the tile origin moves two sites horizontally.
The old right and left halves of neighboring tiles now form a new
pair, with placements $(1-x,y),(2+x,y)$ **before** the next change.
Transpose for V and a vertical move. These are exactly the same random
halves, now regrouped. No odd-odd hub can lie inside a half, since
the short dimension starts at an even coordinate. Each intermediate
law really is a product over tiles in both groupings.

A half uses the strip states of Section 1 with eight perimeter sites,
numbered $2y+x$ in its local frame. The perimeter order is
$0,1,3,5,7,6,4,2$.
The two edges across its short direction in the interior rows are
optional, in the sense that their endpoints need not be connected.
They are never edges along the rim of a full tile. Active neighbors
along that rim are always joined. The final law uses all nearest-neighbor
edges, including the two interior ones, and independent activity
of density $p$. There are then no additional hubs.

## 4. Local comparison for an edge-to-edge crossing

On a box of whole tiles, attach separate marks to all active sites of
the two selected opposite sides. The crossing is equivalent to their
connection. Hold everything except one tile fixed. All tile-boundary
hubs are treated on the exterior. If the marks are already connected
the event is constant. Otherwise, each exterior component has a mask
of rim sites it touches if active. Ignore components with empty masks.
If one of the marked components is lost, the event is impossible.
The other components can act as relays.

The components partition the cyclic contacts in noncrossing order.
There is an additional restriction essential here. **Merging the two
marked blocks must also give a noncrossing partition.** In fact we can
draw a further edge joining the two marks outside the entire box, with
no crossing. In both drawings, the exterior of the changed tile on the
sphere is a disk. Disjoint connected sets cannot link alternating points
of its boundary. This also applies when the changed tile meets the box
boundary. The marks can be drawn in thin exterior bands with room
for the additional edge.

Here is the enumeration of contacts used in `exterior`. List the
twelve rim sites clockwise starting at top left. Side $j$ consists of
positions $3j,3j+1,3j+2,3j+3$ modulo 12. At a corner two different
outward contacts may name the same site, and are kept in cyclic order.
One may draw their stubs separately before they reach that site.

* When a corner hub is present, all exterior contacts there are joined
  by it, with a possible contact from a diagonally opposite exterior
  site too. This gives one optional contact naming the corner. Across
  each middle hub there is one optional contact naming both middle
  positions. A hub without active exterior neighbors adds no
  connections because its two interior positions are adjacent.
  When there is no middle hub, the options are no contact, either
  middle site alone, or a single contact naming both. The two exterior neighbors
  when active are already joined. These choices may overcount.
* When there are no corner hubs, list the activity bits of all four
  exterior neighbors of a side. Take **runs** of consecutive ones.
  Each run is a single contact because of the mandatory rim edges
  in the neighboring tile. For a middle hub, extend the contact of
  either middle neighbor to both middle positions, after forming the
  runs. A hub with no exterior neighbor active is irrelevant since its
  active interior corners are already joined.
* At the edge of the box an unwired side has no outgoing contacts,
  and a marked side may be treated as having a full exterior row
  joined to its mark. At a corner of a boundary tile with a corner
  hub, any active tangential neighbor in the box on that same marked
  side is also joined to the mark. Thus the corner rule still covers
  all possibilities. Contracting runs and hub contacts respects cyclic
  order. The marks can join several contacts. The program tries every
  noncrossing partition of the contacts meeting the extra condition
  on the marks.

The mask of a component is the union of its contacts. An unmarked
component naming just one or two consecutive rim sites can be deleted.
If both sites are active, they are already joined within the tile.
Removing such a component erases whole runs or optional contacts.
This preserves all remaining runs, their extensions and both planarity
conditions. The reduced list is therefore among those enumerated.
Neither mark is ever deleted. Reflections in both tile axes are used
to reduce the tests except for exterior type 0, where **no reflections**
are used. In those reduced cases the two placements are mirror images,
and the half weights are invariant under $y\mapsto3-y$ in local
coordinates. Hence both tile laws have the required symmetries.
When a symmetric exterior permits transposition the program can also
transpose the whole comparison, taking V,H to H,V.

For a tile outcome, put an edge between two exterior components when
one active tile block meets both masks. Connectivity of the marks
in this graph is exactly the required event by alternation of exterior
and interior path segments. Its indicator $I$ depends only on the
partition visible at the rim. For every listed test the verifier proves
$$
 s\left(\mathbb E_{\rm after} I-\mathbb E_{\rm before} I\right)>0
 \qquad(s=-1\text{ for the lower bound},\quad
         s=1\text{ for the upper bound}).
$$
The variables of a tile are independent of its exterior even with
some other tiles already replaced. The inter-tile rule does not change
within a step. Replacing tiles one at a time proves the inequality
for the box crossing, with weak inequality allowing constant events.

## 5. From boxes to the threshold

Move through the table in the direction in which crossings become more
likely. Between two steps shift the grouping as in Section 3. When
the shift is parallel to the crossing, **trim** two columns or rows
from each end. When perpendicular, **add** two on each side.
This gives a box of whole tiles in the new grouping. In the same
product of halves a crossing persists under either operation. A path
can be cut to the narrower span, since the cuts lie between halves
and every edge across them reaches a boundary site. On expansion we
can retain the entire path. This applies in either direction of the
table. All box dimensions change by bounded amounts. One can also
prescribe the final box and obtain the starting one by reversing the
size changes.

We use [Aizenman and Barsky, Theorem 1.1 and Section 7](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/aizenman_barsky.pdf#page=4)
on independent translation-invariant site percolation. Below the
threshold the expected cluster size is finite. Thus
$m\,\Pr(|C(0)|\ge m)\to0$ by the tail of this expectation. A union
bound over $O(n)$ starting sites gives crossing probability tending
to zero in rectangles of both dimensions $4n+O(1)$. This holds
also on the matching lattice with both diagonals added to every face.
Above the ordinary site threshold, the vacant matching model is
subcritical by [Russo, Theorem 2](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/russo_3.pdf#page=10),
$p_c+p_c^*=1$. The same triangulation argument used in Section 2,
now favoring the vacant color in every alternating face, gives ordinary
crossing probability tending to one.

For the upper witness, follow the table forwards. In (1), $R$
already consists of whole initial tiles. Enlarge $\rho R$ horizontally
to a box of whole initial tiles for its vertical crossing. Its horizontal
endpoints can be taken as $-4n,3$. A vertical crossing persists under
this expansion. If the upper $p$ were strictly subcritical for
independent square sites, both terms in (1) would tend to zero by
comparison, which is impossible.

For the lower witness, follow the table backwards. Prescribe $R$
as final box for the horizontal crossing. For the vertical crossing
prescribe the box inside $\rho R$ with horizontal endpoints
$4-4n,-1$, keeping the full height. Both are unions of whole initial
tiles. A crossing of the latter box persists in $\rho R$. If the lower
$p$ were strictly supercritical, both terms in (1) would tend to
one, also impossible. The cuts in the reflected box are between strips
and its horizontal extension uses whole strips. This proves the claimed
closed interval without any assumption about the endpoint behavior.

## 6. Exact verification and independent checks

Run `python3 -I run.py` with NumPy. A one-core test took about 43 seconds
and used less than 400 MiB. The checker uses only the integer
witnesses in the file. The parameter denominator is $10^9$. The
other weights in the file are **per state**, with denominator
$10^{14}$, in lexicographic order of the least orbit representatives.
A state is a sorted tuple of block masks. The narrow column uses
top-to-bottom activity bits from low to high, with six representatives
under reversal and complementation. The 1,134 wide representatives
use left-right reflection with complement and ordinary top-bottom
reflection. The 336 representatives of the 646 half states use the
long-direction reflection. Every law is checked for nonnegative
entries, full mass and the relevant symmetries.

`planar` appends perimeter runs one at a time. Attaching to an earlier
block closes all later exposed blocks, since returning to one of them
would alternate with the attachment. This enumerates the noncrossing
partitions exhaustively. On the tile seam the code joins paired active
positions. At a center hub it also joins the two active diagonal pairs,
since active pairs internal to either half there are consecutive on
its perimeter and already joined. The first tile instead uses both seam
hubs from Section 2. A rim code uses four bits per position, zero for
inactive and otherwise one plus the least index in the block.

Row $i$ (counting from zero) gives the half law after step $i$ and
before step $i+1$ for $0\le i\le 6$. The initial and final laws are
constructed separately.

The probability computations use a common strip denominator
$D=(10^9)^8$. For each pair of strip outcomes accumulate the signed
product of its mass numerators at its rim code using Python integers.
For a resulting signed numerator $a$, take
$\lfloor 2^{60}a/D^2\rfloor$, rounding down also for negative values.
Every test selects a subset of codes, so the resulting sum divided by
$2^{60}$ is a lower bound. Before signed 64-bit addition the program
checks that the sum of absolute values over all rounded entries is
less than $2^{62}$. All partial sums, including the 256 precomputed
subset sums within each group of eight positions, concern disjoint
subsets of that same vector. This excludes overflow.

For the indicators each bit of a Python integer describes one rim code.
The algorithm eliminates relays, connecting any pair of remaining
vertices also connected through the eliminated vertex. This preserves
reachability. The minimum integer lower margins are as follows.

| Step | Exterior type | Tests | Lower witness | Upper witness |
|---|---|---|---|---|
| 0 | 0 | 8,008 | 23,057,816,086 | 23,058,713,016 |
| 1 | 0 | 8,008 | 23,058,125,740 | 23,058,912,706 |
| 2 | 1 | 11,435 | 23,058,661,295 | 23,058,609,150 |
| 3 | 2 | 101,157 | 23,057,704,368 | 23,058,739,532 |
| 4 | 3 | 254,654 | 23,057,513,544 | 23,059,261,701 |
| 5 | 3 | 254,654 | 23,056,364,106 | 23,059,110,451 |
| 6 | 3 | 254,654 | 23,058,651,206 | 23,059,082,590 |
| 7 | 3 | 254,654 | 31,265,084,732 | 27,264,721,139 |

For development checks I also used the following separate calculations.

* A restricted-growth enumeration with explicit alternating-pair checks
  considered 75,690,288 raw marked cases. After the cofacial restriction
  and the stated reductions, the sets of tests agreed exactly.
* I checked the square joins by direct union-find for all 3,338,528
  ordered half pairs across eight placements. I triangulated all 4,376
  wide states and checked both colors in the 70,016 initial strip pairs.
* In 60,000 randomized finite-box exteriors I found 17,152 cases with the marks
  distinct and both reaching a contact. The enumeration covered all of
  them, including 12,061 with the tile at a marked edge.
* I independently computed each indicator by propagating reachability
  between **interior** blocks via shared exterior relays. Transposing
  the resulting bit arrays gave equality in all 11,634,375,016
  test and rim-code combinations across the four exterior types.

I searched with a sequential quadratic method adding violated inequalities.
Search, numerical optimization and the development checks play no role
in the certified arithmetic. I used `codex` with `gpt-6.3-astra` for this work.
