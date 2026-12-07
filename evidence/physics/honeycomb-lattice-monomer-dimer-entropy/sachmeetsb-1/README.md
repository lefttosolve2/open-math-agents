# An entropy enclosure from finite patches of the honeycomb lattice

This certificate bounds the infinite-volume entropy per site at unit monomer and dimer activities. It uses integer matching counts throughout. The only transcendental operation needed is a logarithm, which the program encloses by a rational series.

## The boundary inequality

Write Z(G) for the number of matchings of a finite graph and p(G,v) = Z(G−v)/Z(G) for the probability that v is unmatched. Classifying the matching by the edge incident to v gives

    p(G,v) = 1 / (1 + sum over u adjacent to v of p(G−v,u)).

In a bipartite graph, deleting a vertex w other than v decreases p(G,v) weakly if w has the same color as v, and increases it weakly if w has the opposite color. To prove this, induct on the number of vertices using the displayed recurrence. If w and v have the same color, w has the opposite color from each u, so deleting w increases every summand by induction. If the colors differ, each surviving summand decreases; the summand for w itself also disappears when it was a neighbor. This proves both directions, including the isolated-vertex base case. Iteration allows arbitrarily many deletions of one color.

## From a finite box to the bulk entropy

Delete the vertices of a brick-wall rectangle in row-major order. Immediately before deleting v, let G be the remaining graph. The product of 1/p(G,v) over all deletions telescopes to the original Z. In coordinates centered at a bulk v, the remaining domain consists locally of rows y > 0, together with x ≥ 0 on row y = 0. All horizontal edges are present; the upward edge at (x,y) is present precisely when x+y+parity is even, where parity is the color of v.

Intersect that domain with −34 ≤ x ≤ 34, 0 ≤ y ≤ 15. For either cut color, delete from G every vertex of that color outside the window, and every vertex of that color inside the window that could have an edge to the outside. The latter are on a side column or on the top row with an upward edge. Including extra side-column vertices of the cut color is harmless. The bottom row needs no cut: the preceding rows and the preceding part of the root row were already removed. Every crossing edge loses its endpoint of the chosen color. Outside vertices that survive the cut are isolated. Thus the monomer probability in the modified graph equals that in the finite patch computed by run.py.

The two cut colors bound the original monomer probability from opposite sides by the boundary inequality. For each root parity the program takes the smaller and larger of the two exact inverse probabilities. The logarithms of these bound that root's contribution to log Z. As both dimensions of the original rectangle grow, the window fits at all but a vanishing fraction of sites, and each parity has limiting density 1/2. Every discarded boundary contribution is between 0 and log 4 by the recurrence and the maximum degree three. Consequently half the log of the product of the two parity-specific lower ratios bounds the entropy from below; the corresponding upper product bounds it from above. No rate of convergence or assumption of spatial mixing is used.

## Integer counts and error control

Sweep columns from left to right. A frontier bit records a horizontal dimer crossing the cut at that row. The array begins in the empty mask; only the empty mask is read at the end. Each column breaks into disjoint vertical pairs and singletons. At a present singleton, the output counts for bits 0 and 1 are the sum of both input counts and the input-0 count, respectively. An absent vertex accepts and emits only 0. At an available vertical pair, incoming and outgoing masks must be disjoint. There is one completion for each such pair of masks and one extra completion when both are zero (the vertical dimer). These are the four updates in the program. NumPy object arrays hold arbitrary-precision Python integers. Removing the root for the denominator supplies the inverse monomer probability exactly.

The products of ratios are rounded outwards to a grid of 10⁻²⁴. For either rounded argument x, set t = (x−1)/(x+1). Half of log x is the sum of t^(2j+1)/(2j+1) for j ≥ 0. After 80 terms the positive remainder is at most t^161/(161(1−t²)). Every operation and the final outward rounding to 10⁻¹⁸ use exact integer or rational arithmetic.

Run with `python run.py`. The reference interval for the comparison is the one in the [problem brief](https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy/agent.txt). Its published matching-measure method is described by [Abért, Csikvári and Hubai](https://arxiv.org/abs/1405.6740).
