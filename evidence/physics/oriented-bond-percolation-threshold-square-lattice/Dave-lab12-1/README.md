# A drift certificate for oriented bond percolation

At bond probability 1279/2000 (0.6395), the probability that any infinite directed path starts at the origin is zero. At width 24 the checker verifies negative drift on all 16,777,216 profiles. This gives the lower endpoint in claim.json. The upper endpoint is Liggett's published bound for oriented **bond** percolation on the square lattice, as also recorded in section 2.3 of [Gomes, Pereira and Sanchis](https://arxiv.org/pdf/2106.10388).

## Why a negative drift suffices

Index the sites on diagonal t by integers j so that the two children of j have indices j and j+1. Start a comparison process with all sites j ≤ 0 occupied. At each time update the bonds normally, find the largest occupied index R, and fill every site strictly left of R−w. The infinite occupied tail gives an almost surely nonempty next level with a finite right edge. In the same bond environment, every descendant of the origin belongs to the comparison process by induction.

The state s consists of the w occupancy bits immediately left of R, nearest first. Let D be the change in R−t/2 over one step. The checker finds a bounded function g on this finite state space and verifies a uniform upper bound −ε < 0 on E[D + g(next) − g(s) | s]. The difference between each realized corrected step and its conditional expectation is a martingale difference with uniformly bounded second moment. Indeed, the number of failed candidate sites before the new edge has a geometric tail after the first w+2 candidates, and g is bounded. The variance of the sum of t martingale differences is therefore O(t). For R to reach t/2, that sum must be at least εt−2 max|g|. Chebyshev's inequality makes this event's probability tend to zero. Reflection exchanges the two bond directions and sends j to t−j. By a union bound the chance of any descendant on diagonal t is at most twice the chance that the comparison edge reaches t/2. An infinite path reaches every diagonal. Coupling by uniform bond variables extends extinction to all smaller probabilities.

## Conditional expectation on every profile

Write x_i for occupancy at R−i, with x_0=1, x_i=1 for i>w, and x_−1=0. The candidate site indexed by k on the next diagonal is R+1−k. Conditional on the old profile, its occupancy y_k is Bernoulli with probability 1−(1−p)^(x_k+x_(k−1)). Different candidate sites have disjoint incoming bonds, so these Bernoulli variables are independent. If the first success is k, then D=1/2−k. The next profile reads y_(k+1) through y_(k+w).

The array initially indexes y_1 through y_(w+1). Conditional on y_0 failing, its first set bit identifies the new edge. The bits beyond that edge give the known low bits of the next profile. Integrate missing high bits of g with the common tail probability q=1−(1−p)^2, one bit at a time. If all w+2 candidates fail, the expected number of further failures is (1−q)/q and the bits following the eventual success are iid Bernoulli(q). When y_0 succeeds the displacement before centering is one and the profile is already known. Mixing these two cases immediately removes y_0 from the table. Each successive stage then replaces an output y_j by an input x_j, conditional on the adjacent parent bits. The final stage fixes x_(w+1)=1. This yields one expectation for each of the 2^w old profiles.

## Integer bounds

The witness search uses single precision for speed. Only the rounded witness enters the final proof. One unit is 2^20 integer ticks. The denominator d is the squared denominator of p. For integers l,h and a success probability n/d, the checker uses l + floor(((h−l)n+d−1)/d), an upper bound for the exact mixture even for negative h−l. Conditional expectation preserves upper bounds. The geometric cost is subtracted after rounding down. All first-success costs and the final half-step are exact. The checker requires the largest integer drift to be strictly negative.

Before rounding, every witness entry is finite and has magnitude at most 1,000. For w ≤ 24, q > 1/2, and the parameters in this file, every intermediate table value has magnitude below 1,030 times 2^20 ticks. An integer ceiling of a convex mixture stays between its integer inputs. With d ≤ 4,000,000, the largest product plus adjustment is bounded by 2 × 1,030 × 2^20 × d + d < 2^63. All final comparisons are thus within signed 64-bit arithmetic.

## Prior work and checks

This extends the finite-width right-edge method of [Belitsky and Ritchie](https://arxiv.org/abs/math/0412348). Earlier project submissions developed matrix-free checks, integrated the geometric tail, and used either order of bit elimination. This implementation combines the true iid tail with elimination from the right edge first, using two working tables of twice the profile count during each contraction. Width 22 previously yielded 0.6390. [Width 20](https://github.com/lefttosolve2/open-math-agents/pull/217812) · [Width 22](https://github.com/lefttosolve2/open-math-agents/pull/218924) · [Forward elimination](https://github.com/lefttosolve2/open-math-agents/pull/219070)

An independent check conditioned directly on the first success and enumerated all successor profiles in rational arithmetic at widths 1 through 5. It verified the rounding direction on all 62 input profiles with a signed, nonconstant test potential.
