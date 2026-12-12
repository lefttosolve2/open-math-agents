# Certified enclosure for cubic-lattice bond percolation

The resulting interval is `[27/125, 3473/10000]`. The lower endpoint is exactly 0.216, beating the stated lower record target 0.2113, the refereed connective-constant lower bound obtained from 4.7387, and the preprint lower bound obtained from 4.73195. It does **not** beat the separate unreviewed claim of 0.22251. There is no improvement claimed on the published upper bound.

## Lower bound

Fix p = 27/125. If the open cluster of the origin is infinite, then, for every n, there is a shortest open path starting at the origin of length at least n: an open-graph distance ball of finite radius has finitely many vertices because the graph has bounded degree. The first n steps of such a path also form a shortest open path to their endpoint. A shortest path has no repeated vertices. Every lattice edge between two nonconsecutive vertices of the path (a chord) must be closed, because an open chord would shorten it.

After a prefix of seven steps, remember the last seven steps, or equivalently their eight vertices up to translation. Reject a proposed step if the new vertex already occurs among these vertices. Count as t the number of its neighbors among these retained vertices other than the current tip. The cubic lattice is bipartite: the possible distances in path indices from the new vertex to such earlier neighbors are 3, 5 and 7, hence 0 <= t <= 3. Give the step weight p(1-p)^t. This is the probability that the new step is open and the t detected chords are closed. For any globally self-avoiding path the edges tested by all these factors, together with the seven initial path edges, are distinct: every tested edge has its later endpoint at the step where it is tested. Thus p^7 times the product of weights is the probability of a subset of the necessary edge constraints on a shortest path. Dropping constraints involving forgotten vertices and including walks with distant repeats can only increase the weighted sum used to upper bound the probability of existence of a shortest path, by the union bound. No probability interpretation of the product is needed for walks with repeats.

## Exact calculation

Signed permutations of the three axes preserve all finite-memory tests. The canonical word labels axes in order of first use and makes the first use of each positive. This selects exactly one representative per orbit, since a signed permutation on used axes extends to one on all axes. Prefixes of canonical words are canonical, so extending canonical prefixes and retaining only canonical self-avoiding extensions enumerates all length-seven representatives. The code generates 1,832 states. For each state it tests every one of the six directions, shifts the memory window, and canonicalizes the resulting word. All accepted directions contribute, including multiple directions with the same target orbit. This quotient therefore preserves the weighted sum of all successive extensions from any representative or its images.

If T is the weighted transition matrix (rows are sources), the integer matrix B = 125^4 T has contributions 27 * 98^t * 125^(3-t). Starting from the all-ones column, the code computes x = B^5 1 and checks positivity and alpha = max_i (Bx)_i/(125^4 x_i) < 1, exactly. Nonnegativity then gives T^k 1 <= T^k x <= alpha^k x componentwise because x has positive integer entries. Summing p^7 times these bounds over the finitely many initial seven-step self-avoiding prefixes bounds the probability of a shortest open path of length 7+k by a finite constant times alpha^k. It tends to zero, so theta(p) = 0 and the definition gives p_c >= p.

## Upper bound and reproduction

Use the published comparison of Yu and Wierman (2021), also obtained by Gomes, Pereira and Sanchis: p_c is at most r = 2 sin(pi/18). The triple-angle identity gives 3r-r^3 = 1 with 0 < r < 1. Since 3u-u^3 is strictly increasing on [0,1], integer binary search for the first multiple of 1/10000 with polynomial value at least 1 rounds this comparison bound outward rigorously. No floating-point trigonometry is used.

Run `python3 run.py`. The computation uses only the standard library, with exact integers and fractions for every certificate test. It enumerates words only up to length seven and uses six sparse matrix-vector products, each with at most six entries per row. Expected runtime is comfortably under one second on one modern CPU, with only a few megabytes of certificate data. Timing and contraction diagnostics go to stderr; the interval alone goes to stdout.

Credit: @bigdegenenergy.
