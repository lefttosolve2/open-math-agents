# Counting sixfold vertices in a perfect dissection

Let an equilateral triangle be dissected into $n>1$ equilateral tiles with disjoint interiors. Suppose no two tiles are translates. If $k$ distinct points are each corners of six tiles, then

$$
7k+12\le 2n.
$$

Side lengths may be arbitrary real numbers. The following count uses corners of the original tiles, including corners that lie in the interior of a larger tile edge. Marking a subset of the sixfold points also satisfies the inequality.

### Three unequal pairs at each marked point

Choose a marked point $P$. The six tiles at $P$ each occupy a 60° sector. They alternate between the two tile orientations. Along each of the six rays out of $P$, the two bordering tiles present sides with a common starting point. Call the ray equal if their lengths agree. If both rays bounding one sector were equal, the tiles immediately preceding and following that sector would have the same length and orientation. They would be translates. Equal rays therefore form a matching in the cycle of six sectors. At least three rays have unequal lengths. [Drápal and Hämäläinen, *An enumeration of equilateral triangle dissections*, for the orientation convention](https://arxiv.org/abs/0910.5199)

On each unequal ray record the far endpoint $Q$ of the shorter side. It is a tile corner in the relative interior of the longer side. The point $Q$ is inside the outer triangle. Indeed, if a supporting line of the outer triangle passed through $Q$, both endpoints of the longer side would lie on that line, forcing the interior point $P$ onto it as well.

At $Q$, the longer tile occupies a straight angle. Because another tile has a corner at $Q$, the remaining half-turn consists of three angles of 60°. In particular, exactly one tile has an open side through $Q$, and precisely three other tiles have corners there. These angle counts can be taken in a disk small enough to miss all tiles not containing $Q$ and all other tile vertices. Any ray recorded at $Q$ must start at an endpoint of that unique side. Each endpoint gives just one ray toward $Q$. Thus a point $Q$ receives at most two records. If $j$ is the number of distinct points recorded, then $2j\ge 3k$.

### Corners on the boundary

Each outer corner is occupied by a unique corner tile, which has the same orientation as the outer triangle. The three corner tiles are distinct, since a tile containing two outer corners would fill the triangle. Their side lengths $x,y,z$ are therefore pairwise different.

The tile edges along any outer side partition it into segments. Each side has at least two segments. If exactly two segments make up a side, they come from its two corner tiles, and their lengths sum to the outer side length. If two outer sides both had exactly two segments, subtracting their sums would make two distinct corner tiles have the same length. Hence at least two outer sides have three or more segments. There are at least $1+2+2=5$ interior subdivision points across the three outer sides.

At each subdivision point the adjacent tiles occupy three angles of 60°. A tile occupying an entire straight angle there would leave no room for the two distinct boundary tiles. The outer corners contribute one corner incidence apiece. Thus the boundary accounts for at least $5\cdot3+3=18$ incidences.

The $k$ marked points, the $j$ recorded points and the outer boundary are disjoint. The $n$ triangles have $3n$ corner incidences, so $3n\ge6k+3j+18$. Combining this with $2j\ge3k$ gives the stated inequality.

### Formal scope

Lean verifies the inequality for every certified perfect triangular lattice dissection with at least two tiles. The theorem accepts any collection of distinct marked lattice points and any six incident tiles at each point. It counts the targets of unequal rays, their three corner incidences apiece, and at least eighteen separate corner incidences on the outer boundary. [Lattice theorem](PerfectLatticeIncidenceBound.lean) · [Counting the junctions](JunctionChargeCount.lean) · [Counting the boundary corners](LatticeBoundaryBudget.lean)

Lean also verifies the displayed inequality directly for every nontrivial perfect equilateral dissection with arbitrary positive real side lengths. The proof takes the actual marked points in the given dissection and preserves their distinctness and their six incident tile corners when it passes to an integer lattice table. [Real-sided theorem](PerfectRealIncidenceBound.lean) · [Transport of marked points](RealMarkedLatticeTable.lean)
