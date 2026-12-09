# How many tiles are needed around a medial triangle?

The **medial triangle** joins the midpoints of the three outer sides. If it appears as a tile in a perfect dissection, **Lean proves that the minimum is either 32 or 33**. Drápal and Hämäläinen’s published enumeration at order 15 resolves the remaining case and gives **33**. Both statements allow arbitrary positive real side lengths. Perfection means that two distinct tiles cannot be translates. [Lean statement](RealMedialMinimum.lean) · [Published enumeration, §3.2 and Figure 8](https://arxiv.org/pdf/0910.5199#page=11)

## Why 31 tiles cannot suffice

Removing the medial tile leaves three congruent upright corner triangles. Every remaining tile belongs to exactly one corner, and the tiles in each corner cover it all the way to its boundary. The lattice proof checks the three separating directions. The passage from real triangles to an integral table preserves the given medial tile and all row indices. [Corner partition](MedialPartition.lean) · [Real-coordinate reduction](RealMarkedLatticeTable.lean)

A corner is either a single upright tile or a perfect dissection with at least 15 tiles. Two uncut corners would be translates, so at most one corner is uncut. Adding back the middle tile gives `1 + 1 + 15 + 15 = 32`. When all three corners are divided, the same argument gives at least 46. At order 32 the three corner counts would have to be exactly 1, 15 and 15. [Corner counts and equality case](MedialMinimum.lean) · [Unrestricted tile-count theorem](TriangleDissectionSpectrum.lean)

Every enclosed inverted tile has side at most half the outer side. Equality forces its three vertices to be the side midpoints. Thus in any perfect dissection with fewer than 32 tiles, **every inverted tile is strictly smaller than half the outer side**. [Half-side theorem](MedialHalfSide.lean)

## A dissection with 33 tiles

Take an outer triangle of side 1248. Leave one corner of side 624 intact and put the 15-tile Figure 8 dissection and the 16-tile Figure 9 dissection in the other two corners. They have original sides 39 and 48, so scale them by 16 and 13 respectively. The resulting signed tile widths are distinct, which Lean verifies together with coverage and disjoint interiors. This gives `1 + 1 + 15 + 16 = 33`. [Certified construction and midpoint coordinates](MedialThirtyThree.lean) · [Original figures](https://arxiv.org/pdf/0910.5199#page=13)

![The blue 15-tile corner and green 16-tile corner surround an inverted medial triangle and a single upright corner tile.](medial-33.png)

## Where the published enumeration enters

Drápal and Hämäläinen list precisely two 15-tile perfect dissections up to isomorphism. Both archived drawings have outer side 39 and an upright tile of side 19 at the origin of the authors’ lattice coordinates. Permuting the vertices of the outer triangle preserves upright orientation. Therefore two equal-sized order-15 corners would both contain an upright tile of relative side `19/39`, contradicting perfection of the whole dissection. The real-to-lattice reduction makes the published integer-sided enumeration applicable. [Order-15 enumeration](https://arxiv.org/pdf/0910.5199#page=11) · [First coordinate drawing](https://github.com/carlohamalainen/triangle_dissections/blob/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/output-dissections-perfect/dissection15_i442079_r7_c4.pdf) · [Second coordinate drawing](https://github.com/carlohamalainen/triangle_dissections/blob/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/output-dissections-perfect/dissection15_i442079_r7_c6.pdf)

Lean isolates the precise use of that classification in `medial_minimum_of_common_fifteen_width`. Its hypothesis says that at each positive integral corner scale every certified 15-tile table contains a common signed width. The unconditional theorems establish the lower bound of 32, the equality pattern and the example at 33. [Formal sharpness criterion](RealMedialMinimum.lean)
