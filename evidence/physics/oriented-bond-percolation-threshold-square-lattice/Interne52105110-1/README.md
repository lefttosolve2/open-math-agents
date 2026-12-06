# A right-edge certificate at p = 1277/2000

The computation proves the lower bound 0.6385 for two-dimensional oriented bond percolation. The other endpoint is the trivial upper bound 1 requested for a one-sided result. The construction follows the finite-width right-edge domination of [Belitsky and Ritchie](https://arxiv.org/abs/math/0412348). All conditional drift inequalities used for the conclusion are checked with directed integer arithmetic.

## Dominating process and extinction criterion

Index a time layer by integers j, with bonds from j to j and j+1 on the next layer. The symmetry axis is j=t/2. Initially infect the half-line j≤0. At each step perform the independent bond update and, after finding its new right edge R, fill all sites strictly left of R−w, where w=20. In the same bond environment this contains the process from a single seed. Conditional on the old layer, infection indicators for different new sites are independent: they use disjoint incoming bonds.

Write x_i for occupancy at R−i, with x_0=1, x_(−1)=0, and x_i=1 for i>w. Let y_j denote the next occupancy at R+1−j, for j≥0 before filling. Its success probability is 1−(1−p)^(x_(j−1)+x_j). Given the first success k, the centered displacement is 1/2−k and the new state consists of the following w bits y_(k+1),…,y_(k+w). The more distant outputs, from j=w+2 onward, are independent with the common success probability q=1−(1−p)².

For each old profile s the program verifies

    E[1/2 − k + g(new) | s] < g(s).

There are finitely many states, so the negative drift is uniform. Subtract the predictable conditional means from the increments of R_t−t/2+g(s_t) to get a martingale. Its increments have uniformly bounded second moments: the potential is bounded and k beyond w+2 has a geometric tail with fixed positive success probability. Its variance at time t is O(t) by orthogonality of martingale differences. Chebyshev's inequality now implies that the probability that R_t reaches t/2 tends to zero. Reflection j↦t−j gives the same bound for the left edge of the process started from the right half-line. Any surviving single-seed vertex is on one of the two sides of the axis. The union bound, without any independence assumption between the comparisons, gives extinction. Monotonicity then yields p_c ≥ p.

## Applying the transition operator without a dense matrix

First tabulate displacement plus expected future potential conditional on the w+2 low-index output bits. A bit string with least set bit k is stored at indices congruent to 2^k modulo 2^(k+1). Unknown suffix bits are integrated one at a time from the high end of the potential table. If the string is all zero, the mean k is w+2+(1−q)/q and the entire new profile has independent q bits.

The next loop integrates y_j from j=w+1 down to 1. Its lower array indices retain y_0,…,y_(j−1); the higher ones encode old bits starting at x_j. For each value of the newly retained x_(j−1), the slice is mixed with success probability 0, p, or q according to the two parent bits. At the first step x_(w+1) is fixed to 1. Finally take x_0=1 and integrate y_0 with probability p. As a cross-check, direct independent enumeration of the output prefixes and geometric tails at widths 1 through 4 agreed with all 30 conditional expectations up to floating-point precision, and the integer operator rounded every value upwards.

## Rounding and range

The floating-point iteration proposes g; it is used only to choose a candidate. The final pass works on a grid of 10^−6 with signed 64-bit integers. All probability weights have denominator 2000². Every convex mix rounds up, and the geometric mean retreat is rounded down before subtraction. Monotonicity of the operator makes the resulting value an upper bound state by state. The half-step is exactly representable. The candidate is explicitly bounded by 1000 in absolute value. During marginalization a convex mix with upward rounding of integer inputs never exceeds their maximum. Adding the displacement and geometric correction keeps all magnitude bounds below 1025 grid units of 10^6. Thus even the sums of weighted terms plus a rounding offset stay below 4.2×10^15, safely within signed 64-bit range. The script prints the interval only after strict negativity is verified for all 1,048,576 profiles.
