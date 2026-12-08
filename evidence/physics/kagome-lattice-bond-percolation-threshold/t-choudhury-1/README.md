# Tighter rational witnesses for the kagome bond threshold

For the [catalogue problem](https://lefttosolve.com/physics/p/kagome-lattice-bond-percolation-threshold),
the enclosure of the independent bond threshold on the infinite planar
kagome lattice is **[0.523685695, 0.525482830]**, conditional on the planar
cell replacement proof described below and the cited martini threshold
theorem. This is an interval, not an exact value.

Credit: [PhantasticUniverse's PR #226297](https://github.com/lefttosolve2/open-math-agents/pull/226297),
pinned at [1103d49ea4633a466adc728b5745c57fd7015a12](https://github.com/lefttosolve2/open-math-agents/commit/1103d49ea4633a466adc728b5745c57fd7015a12),
supplies the two cell constructions, the two-terminal replacement proof and
the prior witnesses. This follow-up contributes revised rational witnesses
and an independent calculation, not a new cell construction. The pinned
PR's proposed enclosure was [0.523685, 0.525484]. Its two endpoints improve
here by 0.000000695 and 0.000001170 respectively; the width falls from
0.001799 to 0.001797135. The source PR was still open at the duplicate check.
No claim of a world record or project acceptance is made.

## Witnesses

| Side | Honeycomb tile | Kagome p | Martini stars s | Martini triangles t |
| --- | --- | --- | --- | --- |
| lower | single hexagon | 523685695/1000000000 | 807980097581/1000000000000 | 524303879906/1000000000000 |
| upper | two hexagons sharing an edge | 525482830/1000000000 | 807082899527/1000000000000 | 525492397371/1000000000000 |

## Model, replacement and infinite-volume step

Represent the honeycomb vertices as triples (x,y,c) with two classes
c=0,1. Each vertex represents a star or a triangle on its three edge ports;
a honeycomb edge identifies the ports at its two ends. Putting independent
p-triangles at every vertex gives the kagome line graph. A triangle of
probability t at each c=0 site and a star of probability s at each c=1
site gives the inhomogeneous martini graph: every shared port inherits the
single martini spoke at its c=1 end, not two independent spokes.

The tiles contain one representative of every (c, x+2y mod m) with m=3
and m=5 respectively, so translation by the kernel tiles all honeycomb
vertices without multiplicity. The cells are a hexagon and an edge-sharing
pair of hexagons. The verifier checks that the perimeter is one cycle
after dropping the shared edge in the larger tile and that its boundary
port order agrees with integer planar ordering. Under gluing, different
cells share port vertices only, not stochastic edges, so each stochastic
edge is sampled exactly once.

For the two-terminal replacement argument of the pinned PR, select any
tiling-boundary port as the origin. Exhaust the plane by finite unions of
whole cells with a simply connected exterior interface and the origin in
the interior. To compare connection from the origin to the outer boundary,
wire the outer boundary by auxiliary edges in the exterior face; this
does not change the event of reaching it. Now replace the cells one at a
time. For a single replacement, conditional on the entire exterior
configuration, including the wiring, the partition of the cell's cyclic
ports is noncrossing: disjoint exterior paths connecting interlaced port
pairs cannot be embedded without meeting. If the origin and wired outer
boundary have no exterior connection to the cell or already connect
outside it, replacing the cell cannot affect the event. Otherwise each end
touches one exterior block, and the event is exactly that those two blocks
join after adding the interior partition. Thus an inequality for every
external noncrossing partition and every pair of its blocks suffices.
This is a comparison of two-terminal connection events, not a claim of
stochastic ordering for every event on the partition lattice. Iterate this
conditional comparison and pass to an exhaustion to obtain the same
direction for the probability of an infinite cluster. The origin is a
vertex of the kagome lattice; its position at a tiling port makes it a
vertex of every hybrid graph.

For the three-terminal martini generator (a t-triangle with three
s-spokes), compute the probability all terminals join minus the probability
none join. The critical criterion is equality; negative and positive
signs give the two strict sides. See [Wierman, Yu & Huang (2015), Section 2](
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v22i2p52)
and [Ziff (2006)](https://doi.org/10.1103/PhysRevE.73.016134) for the
martini curve and its self-duality basis. The lower witness is subcritical
on martini and has Kagome no more connected, so the kagome probability of
an infinite cluster is zero. The upper witness is supercritical on martini
and has Kagome no less connected, so the kagome probability is positive.

## Exact computation and error analysis

Aggregate each triangle or star into its five possible port partitions:
no connection, any one specific pair connected, and all three connected.
For p=a/b and q=b-a, the triangle weights with denominator b^3 are
q^3, aq^2 (each pair), 3a^2q+a^3; the star weights are q^3+3aq^2,
a^2q (each pair), a^3. A frontier dynamic programme multiplies these
independent factors, joins their indicated port blocks, drops internal
ports whose two incident honeycomb vertices have now been processed, and
combines identical restrictions. It keeps boundary ports throughout and
checks mass conservation after every vertex. Any full configuration
reduces to exactly one boundary-partition state. Enumerating external
partitions as restricted-growth words excludes exactly the crossing
patterns. For each exterior word, the programme joins it with every
supported interior word and compares each distinct block pair by signed
integer sums after cross-multiplication. It checks both partition counts
(132 and 1430), all 630 and 12,012 strict inequalities, and the two martini
critical signs.

The output reports the exact minimum numerator/denominator for both
collections of inequalities and the martini signed numerators. The minima
are approximately 4.2810491512e-8 and 9.3885399519e-8 (downward truncation).
These decimals are explanatory only. All acceptance tests use arbitrary
precision integers and exact rational arithmetic. The source witness
search used a sensitivity calculation to propose the rational numbers;
the checker does not depend on that search or on any numerical error model.

Run `python3.12 -I run.py`. It uses only the standard library, and reads
no files or network resources. The final line is the exact interval;
earlier lines contain the independently replayable diagnostics. The
proof of the infinite-volume implication and the cited critical curve
remain for a human reviewer, as required by the project's contract.

This follow-up used AI assistance.
