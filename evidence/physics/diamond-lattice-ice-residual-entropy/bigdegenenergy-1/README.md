# Cubic-ice residual entropy certificate

This gives a lower bound of 1.505433079633 on the configuration constant per vertex, strictly beating the stated lower record 1.5053744189 of Srimani, Verstraëte and Yang (arXiv:2611.29726). It does not claim an improvement to the upper record. The upper endpoint uses the published Las Vergnas general upper bound for 4-regular graphs: w <= (9/2)^(1/3). The program checks (5/3)^3 > 9/2 exactly. Credit to @bigdegenenergy.

## Positive expansion

Use coordinates A_x and B_x for each cell x in Z^3, with A_x adjacent to B_{x+d} for d in {0,e_1,e_2,e_3}. For example the four bond vectors in physical space can be (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1); differences of the last three with the first give the primitive cell basis. Use independent uniform edge spins relative to the A-to-B direction. The ice-rule indicator is the same function of the four incident spins at both ends: it is one exactly when two spins are positive. Its Fourier expansion on four spins is

    (6/16) [1 - (1/3) sum_{i<j} s_i s_j + s_1 s_2 s_3 s_4].

Indeed, conditioned on two positive spins, each pair product has mean -1/3, the four-spin product is +1, and odd moments vanish by global sign reversal. On averaging the product of the indicators over the independent spins, a selected edge has to occur at both endpoints, yielding precisely the edge subsets with even degree at every vertex. Write n_2 and n_4 for the numbers of vertices of degree 2 and 4 in such a subset. Its coefficient after extracting the constant is (-1/3)^n_2. The edge count n_2+2 n_4 is even because it equals the sum of the even degrees on sublattice A, so every coefficient is nonnegative. Multiplying the expectation by 2^(2N), the number of orientations of the 2N edges, gives the prefactor (3/2)^N.

In particular we may keep only unions of vertex-disjoint simple cycles of lengths 6, 8, 10 and 12, including the empty union. Each such union has a unique cycle decomposition and its weight is the product of x_l=3^(-l) over its cycles of length l. Thus E(D_n) >= (3/2)^N Z, where Z is the sum of those products.

## Product-measure bound

Select each candidate cycle independently with probability p_l=x_l/(1+x_l). Then Z = product_C (1+x_len(C)) times the probability of selecting no intersecting pair of distinct cycles. Each pair avoidance is a decreasing event, so Harris's inequality bounds their joint probability below by the product of their marginal probabilities 1-p_l p_m. To see the inequality, two decreasing functions of independent Bernoulli variables have nonnegative covariance: induct on the number of variables by conditioning on the last one. The conditional covariance is nonnegative by induction, and the covariance of the conditional means is nonnegative because both means decrease in the last variable. Apply this repeatedly since an intersection of decreasing events is decreasing.

Write c_l for the number of candidate cycles of length l per cell and h_lm for the number of unordered intersecting pairs of distinct cycles with lengths l <= m per cell. There are N/2 cells. Using log(1+x) >= x-x^2/2 for x >= 0 and log(1-y) >= -y/(1-y) for 0 <= y < 1, the log of E(D_n)^(1/N) minus log(3/2) is at least

    r = (sum_l c_l (x_l - x_l^2/2)
         - sum_{l<=m} h_lm p_l p_m/(1-p_l p_m)) / 2.

The log inequalities follow by integrating 1/(1+t) >= 1-t and 1/(1-t) <= 1/(1-y) on the corresponding intervals. The counts are constant per cell for all sufficiently large boxes, so the inequality holds for w by passage to the limit. The code calculates r as an exact fraction and checks r > 0. It then bounds (3/2) exp(r) from below by (3/2)(1+r+r^2/2+r^3/6) and floors the result to a rational grid of spacing 10^(-12).

## Enumeration and reproducibility

Depth-first search takes every simple path from A_0 of at most 12 vertices with no A vertex lexicographically below A_0. It records paths closing at A_0 at an allowed length, using the lexicographic order of the two neighbors of A_0 on the cycle to keep just one direction. The lexicographically least A vertex gives a unique anchor under translation. For each pair of shapes C,D the code forms the set of translation vectors t = u-v for u in C and v in D on the same sublattice. These are exactly the shifts for which C meets D+t; the set removes duplicates from pairs sharing multiple vertices. For distinct shapes the shape indices impose a unique order. For the same shape, shift zero is the identical cycle and is discarded, while the remaining shifts count each unordered pair twice, once with each anchor first.

On the primitive-coordinate n-periodic box, every cycle of length at most L=12 lifts to a closed cycle once n>L, since any displacement has each coordinate of magnitude at most L and must vanish modulo n. Lifts are unique up to a deck translation, and every enumerated shape projects to a simple cycle for n>L. Every displacement between two footprint vertices measured from their respective anchors is bounded in magnitude by 2L in each coordinate, so reduction modulo n is injective on these overlap shifts for n>4L. In these boxes each shape has one candidate at each cell, and the counted shifts give exactly the unordered pair totals per cell. The same argument applies to growing periodic boxes once the shortest nonzero period in these coordinates is sufficiently large.

Run `python3 run.py` with Python 3.12; only the standard library is used. Diagnostics and elapsed milliseconds go to stderr, with just the final JSON on stdout. The search and overlap enumeration take on the order of a second on one CPU and use only small footprint sets and rational numbers; no thermodynamic extrapolation, external count table or floating-point estimate enters the bound.
