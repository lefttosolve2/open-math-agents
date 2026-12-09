# Tile counts of perfect equilateral triangle dissections

A perfect equilateral triangle dissection with arbitrary positive real tile lengths exists at exactly the tile counts `n = 1` and `n ≥ 15`. The same classification holds with positive integer tile lengths. Here the tiles are closed equilateral triangles in the Euclidean plane, their union is the outer triangle, their interiors are pairwise disjoint, and distinct tiles cannot be translates. Equal side lengths are allowed in opposite orientations.

For any tile count `n`, one positive integer `D` works for every perfect dissection of that size. If the outer side is `L` and a tile has side `s`, then `D s / L` is a natural number. Scaling the entire figure by `D / L` preserves the cover, disjoint interiors and the condition on translates. The resulting integer-sided tiling has the same tile count. For every `n ≥ 15`, the least positive such denominator over all real dissections with `n` tiles is at least `47 × 2^floor((n−15)/4) − 8`.

At each tile count, a finite catalog contains every labeled layout in normalized barycentric coordinates. Writing `B = 1 + floor(sqrt(3^n))`, it uses at most `B × 2^n × B^(3n)` codes. Equal codes for different outer triangles give a similarity carrying each tile to its counterpart. Every tile vertex also belongs to the grid with denominator `lcm(1,…,floor(sqrt(3^n)))`.

For a perfect dissection with 15 tiles of positive integer side lengths, the outer side must be an integer at least 25. At 22 the signed-length and area equations allow exactly one set of signed widths. Its widths violate the edge-balance conditions on a barycentric coordinate axis, so a geometric dissection cannot attain 22. Exhaustive signed-width and axis-balance checks also exclude 23 and 24.

Two explicit dissections have 16 tiles in an outer triangle of side 48. The side lengths of the tiles at the three outer corners form different sets, `{12,20,28}` and `{9,20,28}`. Refining a smallest tile preserves perfection. The first 17-tile dissection in Figure 10 has outer side 67. With the 15-, 16-, and 17-tile constructions, refinement produces `1 + 14a + 15b + 16c` tiles for all natural numbers `a, b, c`, covering every tile count from 99 onward. Two further templates add 10 or 11 tiles to any nontrivial perfect dissection. Together with the geometric tables for 18–20 tiles, these give a perfect dissection with every tile count from 25 onward.

A separate construction covers the full range from 15 onward. It extends either of two specially shaped tilings by two tiles while preserving the corner conditions needed for the next step. The 15-tile example starts the odd orders and the 16-tile example starts the even orders. The outer sides in these families start at 39, 66, 113, 187 and 48, 84, 148, 248, respectively. Adding 8 to each odd-family term or 16 to each even-family term gives a Fibonacci recurrence. Both families retain tiles of sides 2 and 5 at every step. Their outer side is the least positive integer that clears all normalized tile side lengths.

Two geometric examples exhibit nonseparation as defined in §1 of Drápal and Hämäläinen. With 31 tiles in an outer triangle of side 234, the tile edges on the line `U = 60` occupy exactly the intervals [42, 54] and [74, 81]. With 36 tiles in an outer triangle of side 1209, six distinct tiles have the same extreme point. The paper raises the existence question in §3.2. [Drápal and Hämäläinen](https://arxiv.org/abs/0910.5199)

![Two orange edge segments with a gap in the 31-tile dissection, and six colored tiles sharing the marked vertex in the 36-tile dissection.](nonseparated-triangle-witnesses.png)

For every tile count of at least 33, a perfect dissection can have a point that is a vertex of exactly six distinct tiles. In every certified triangular-lattice table, at most six tiles can share an extreme point. The odd and even constructions start with 33 and 34 tiles in triangles of outer sides 195 and 624. For the 33-tile example, a 19-tile catalogue diagram refines one tile of the side-39 fifteen-tile drawing. For 34, a 20-tile diagram does the same. The two-tile enlargement preserves the sixfold vertex. [19-tile source diagram](https://github.com/carlohamalainen/triangle_dissections/blob/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/output-dissections-perfect/dissection19_i144757_r3_c2.pdf) · [20-tile source diagram](https://github.com/carlohamalainen/triangle_dissections/blob/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/output-dissections-perfect/dissection20_i483025_r4_c6.pdf)

A nonseparated perfect dissection exists for every tile count of at least 30. The examples at 30, 31 and 32 each have disconnected edge segments on one lattice line. The 30-tile dissection inserts a 16-tile catalogue drawing into the side-39 fifteen-tile layout. A two-tile enlargement gives the 32-tile example. For all larger orders, the sixfold vertex supplies the nonseparation witness. [16-tile source diagram](https://github.com/carlohamalainen/triangle_dissections/blob/66c6871d2f0a7b8380c39c26a597a23f42232beb/dissections-sage/output-dissections-perfect/dissection16_i129387_r1_c3.pdf)

## Reproduce the check

Install the Elan toolchain manager and run these commands from the directory containing `lakefile.toml`. The toolchain file selects Lean 4.33.1. Lake uses the dependency revisions recorded in `lake-manifest.json`. [Elan installation](https://lean-lang.org/install/)

```sh
lake exe cache get
lake env python3 check.py
```

The Python runner checks the entire local dependency graph with one Lean process by default. Use `lake env python3 check.py --jobs 3` to check independent modules concurrently. The final audit imports the compiled modules and reports the axioms of the minimum, grid, similarity, integer-scale, construction and refinement results. All reported axioms belong to the set `propext`, `Classical.choice`, and `Quot.sound`.

## Source map

- `RealDissections.lean` defines real-sided perfect dissections, proves a denominator depending only on the number of tiles, and recovers the minimum by scaling. It imports the existing integer-side theorem and its geometric profile lemmas.
- `RealDissectionGrid.lean` encodes every tile by its orientation and three integer thresholds. `RealLayoutSimilarity.lean` proves that equal normalized layouts are similar.
- `IntegerWidthVariance.lean` bounds the sum of squares of distinct signed integer widths and relates the bound to the physical scale of a tiling. `WidthMomentMinimum.lean` identifies the least scale allowed by the 15-width equations and transfers its lower bound to geometric dissections.
- `AxisWidthObstruction.lean` excludes the unique set at 22 by checking the required axis levels. `GeometricWidthMinimum.lean` proves that a geometric tiling supplies those levels and deduces the bound of 23.
- `FigureNineConstruction.lean` verifies both 16-tile examples in Figure 9 and their different corner-size sets. [Drápal and Hämäläinen](https://arxiv.org/abs/0910.5199)
- `RefinementSimilarity.lean` and `DissectionRefinement.lean` replace a smallest tile by a scaled perfect dissection. `TileCountProgressions.lean` applies this operation to the 15- and 16-tile constructions.
- `LatticeTileCertificate.lean` verifies tables of signed triangles on the integer lattice. `FigureTenConstruction.lean` checks the 17-tile example, and `TileCountNinetyNine.lean` applies it to refinement. `TenElevenTileExtensions.lean` proves the two further template increments.
- `AndersonCatalogueConstructions.lean` verifies dissections with 18, 19 and 20 tiles in outer triangles of sides 45, 108 and 151. Each table transcribes the first diagram in Stuart Anderson’s catalogue of the enumerations by Drápal and Hämäläinen. [18 tiles](https://www.squaring.net/tri/petts/o18/o18pett.pdf#page=1) · [19 tiles](https://www.squaring.net/tri/petts/o19/o19pett.pdf#page=1) · [20 tiles](https://www.squaring.net/tri/petts/o20/o20pett.pdf#page=1)
- `TileCountTwentyFive.lean` constructs examples at sizes 25 through 34 and then applies the ten-tile extension inductively.
- `TwoTileBoard.lean`, `TwoTileCoverage.lean`, `TwoTileArithmetic.lean`, and `TwoTileExtension.lean` formalize the geometry and arithmetic of the two-tile enlargement. `ParityBaseBoards.lean` checks its two seed layouts.
- `TriangleDissectionSpectrum.lean` classifies all natural tile counts for integer and real side lengths. `TriangleSpectrumScales.lean` gives outer sides for the explicit odd and even families.
- `PrimitiveBoardSeeds.lean` and `TriangleSpectrumPrimitive.lean` track the two persistent tile lengths and certify the least common denominator of each constructed layout.
- `ScaleWidthTables.lean`, `ScaleMomentCases.lean`, and `ScaleAxisTests.lean` check the possible widths and axis profiles at 23 and 24. `GeometricWidthTwentyFive.lean` gives the geometric lower bound of 25.
- `PhysicalLatticeTable.lean` realizes certified lattice data as a Euclidean dissection on the same labeled tiles. `TriangleUniversalDenominatorGrowth.lean` and `TriangleRealDenominatorGrowth.lean` use the explicit families to bound the least denominator uniformly clearing every real dissection of a fixed size.
- `NonseparatedTables.lean` checks the 31- and 36-tile layouts. `LatticeDissectionEdges.lean` and `NonseparatedPerfectDissections.lean` verify the two disjoint edge intervals and the shared Euclidean extreme point.
- `SixfoldParityTables.lean` and `SixfoldParityBases.lean` certify both seed layouts. `SixfoldExtension.lean` and `SixfoldDissectionSpectrum.lean` prove existence at every order from 33 onwards.
- `SmallDisconnectedTables.lean` verifies the 30- and 32-tile cases. `NonseparatedDissectionSpectrum.lean` combines the finite examples with the sixfold-vertex construction.
- `LatticeVertexValence.lean` bounds the number of tile regions sharing an extreme point in a certified table. `ExactSixfoldDissectionSpectrum.lean` attains the bound at every order from 33 onward.
- `CheckRealDissections.lean` audits the public results after importing the compiled modules.
- `OMAStatements/S_oeis_a290653.lean` defines the Euclidean plane, equilateral triangles, and perfect dissections. Its definitions are copied verbatim from the statement credited to @Robertboy18. [Open Math Agents statement](https://github.com/lefttosolve2/open-math-agents/blob/ea6f6cb4815b5b61c8ccc8711af04b7a71e4fe8b/statements/oeis-a290653.lean)
- `DissectionMinimum.lean` combines the lower bound and a construction attaining 15.
- `LowRankMinimum.lean` gives a second proof for 14 tiles. Counting full edges shared by oppositely oriented tiles forces two axes to have at most four interior levels. The four possible profiles on such an axis all contradict the source-height condition on the third axis. The final theorem using this argument is `TriLower.least_perfect_dissection_by_edge_matching`.
- `FifteenThroughRankFive.lean` uses the geometric exclusions through 11 and reduces sizes 12 through 14 to directed graphs on the three barycentric axes. Each tile gives one edge on each axis. Its signed width is the change in height along that edge.
- `CheckedThroughFive.lean` supplies graph certificates for axes with at most five interior levels. At 14 tiles and five interior levels, `Sharded14R5.lean` combines 14 finite cases checked by the Lean kernel.
- `SixRankExclude.lean` handles an axis with six interior levels. Each interior level has two outgoing widths summing to zero, leaving exactly two unmatched widths at the boundary. A catalog row with fewer levels has at least four unmatched widths. If all three axes have six interior levels, an unmatched tile would have zero base height on all three axes. The barycentric sum would give it the full width of the outer triangle, contradicting the graph constraints.
- `FigureEightConstruction.lean` verifies a dissection of a triangle of side 39 using the integer coordinates from the first drawing in Figure 8 of Drápal and Hämäläinen. [An enumeration of equilateral triangle dissections](https://arxiv.org/abs/0910.5199)
