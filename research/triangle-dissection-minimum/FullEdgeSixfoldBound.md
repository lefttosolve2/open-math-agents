# Full shared edges bound the number of sixfold vertices

If a nontrivial dissection of an equilateral triangle into $n$ equilateral triangles has no two tiles that are translates, and $s$ points are corners of six tiles each, then

$$
6s+12\le n.
$$

The sides may be arbitrary positive real numbers. For example, every such 30-tile dissection has at most three sixfold vertices. Take $s$ to be the total number of these points in the dissection. The same inequality follows for any smaller marked subset.

![A sixfold vertex in a 30-tile perfect dissection, with an enlarged view of its six incident tiles](sixfold-vertex-thirty-tiles.png)

At the marked vertex in this 30-tile dissection, the two tiles along one ray share a full edge of length 12. The five other pairs have unequal side lengths. [Certified layout](ShortSixfoldTables.lean)

### Count both ends of each full shared edge

Let $j$ be the number of interior tile vertices where one tile side continues through the point, and let $b$ be the number of tile vertices in the open sides of the outer triangle. Let $F$ count segments that are a complete side of each of two tiles.

All tiles have one of the two orientations parallel to the outer triangle. At an interior tile vertex the angles partition 360°. Each corner occupies 60° and a tile whose side passes through the point occupies 180°. Thus there are either six corners, or three corners and a single tile whose side passes through. At a tile vertex in an open outer side there are three corners, and each outer corner belongs to one tile. These counts follow by taking a small disk about the vertex that meets only the tiles containing it and no other vertex. [Drápal and Hämäläinen, *An enumeration of equilateral triangle dissections*](https://arxiv.org/abs/0910.5199)

From each vertex count rays separating two adjacent corner angles. A sixfold vertex gives six such rays. At an interior three-corner point the three corner angles fill a half-plane, and there are two rays between them. The same count holds at each boundary subdivision. The total is $6s+2j+2b$.

On each counted ray, the two bordering tiles have sides with a common starting point. If their lengths agree, the sides coincide along a full shared edge. These rays are in bijection with the two ends of the $F$ full shared edges. If their lengths differ, record the far endpoint of the shorter side. This endpoint is in the open side of the longer tile, and is consequently a three-corner point. It is interior to the outer triangle. From an interior source this follows from convexity. At a boundary source the counted ray points between two of the three 60° sectors and enters the interior. Its target lies strictly between its source and the far endpoint of the longer side, so it is still interior.

A recorded point determines the unique tile with a side passing through it and the unique side of that tile that contains it. Only the two endpoints of this side can send a record there, with one ray from each endpoint. Thus at most $2j$ rays have unequal lengths. Subtracting gives

$$
6s+2j+2b\le 2F+2j,\qquad F\ge 3s+b.
$$

### At least two tiles have no full match

A tile cannot share two complete sides with two neighbors. Both neighbors would have its side length and the opposite orientation, making them translates. Two different sides cannot be shared with the same neighbor either, since the three vertices would determine both tiles. The $F$ full shared edges therefore use $2F$ different tiles.

Write $D$ for the outer side. The sum of the side lengths of the upright tiles minus that of the inverted tiles equals $D$. To see this, orient all tile boundaries counterclockwise and sum the directed lengths of their horizontal sides, after rotating the board to put one outer side on the horizontal axis. Interior segments cancel after subdividing at tile vertices. The outer horizontal side contributes $D$ in the positive direction. Every full match pairs equal and oppositely oriented tiles, so it contributes zero to this identity. The unmatched tiles must contribute $D$. Every tile in a nontrivial dissection has side strictly less than $D$, so at least two tiles remain unmatched. This proves $n\ge 2F+2$.

Finally $b\ge5$. Each outer side is the union of at least two tile edges. If two outer sides were each the union of exactly two, their lengths would each be the sum of the widths of their two corner tiles. Removing their shared corner width would equalize the widths of two other upright corner tiles, contrary to perfection. Thus at most one side has a single subdivision and each of the other two has at least two. Combining $n\ge2F+2$, $F\ge3s+b$ and $b\ge5$ proves the result.

### Formal proof

Lean verifies the full inequality for every nontrivial perfect equilateral dissection with arbitrary positive real side lengths. It takes the given marked points to an integral lattice while preserving their six incident tiles. The proof counts the rays at sixfold vertices, interior junctions and boundary subdivisions, then uses the matching of equal-width opposite orientations to bound the number of tiles left unpaired. [Real-sided theorem](PerfectSixfoldVertexCount.lean) · [Ray accounting](FullEdgeIncidenceBound.lean) · [Matched tiles](FullWidthMatching.lean) · [Signed-width lemma](FullEdgeCounting.lean)
