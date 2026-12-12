# Honeycomb monomer-dimer entropy at unit activity

The computed enclosure is [0.581700366251025, 0.581700366507942] in natural logarithms per vertex. Both endpoints improve the interval in the problem brief. The program generates its moments from the lattice and uses only integer and rational operations.

## From matchings to walks

Use the matching measure identity of Abért, Csikvári and Hubai, *Matching measure, Benjamini–Schramm convergence and the monomer–dimer free energy*, [arXiv:1405.6740](https://arxiv.org/abs/1405.6740). The entropy at unit activity equals one half the integral of log(1+x²) against the probability measure at the root of the self-avoiding walk tree. Equivalently, on a finite graph the matching polynomial evaluated at i has absolute value equal to the number of matchings. The normalized root measure converges along the brick-wall rectangles since their boundary-to-volume ratio vanishes. The matching roots for maximum degree three lie in [−2√2,2√2]. Thus y=x² ranges over [0,8].

The moment of y of degree k counts closed tree walks of length 2k from the root. Such a walk can reach at most depth k. At a tree vertex let R(t) count closed walks restricted to its descendant subtree, in half-length units. Cutting at successive returns gives R(t)=1/(1−t Σ R_child(t)). A child extends the current lattice path to a neighbor it has never visited. The code uses the two horizontal moves and the one vertical move determined by parity. It retains past vertices within the remaining Manhattan radius because no admissible extension can reach a more distant site. Recentring the bit mask is exact within the padded square. These operations compute every required coefficient through degree 28.

## Polynomial approximation with a uniform remainder

Set u=y/4−1=cos θ. Then 1+y=5+4 cos θ=4|1+exp(iθ)/2|². Expanding the complex logarithm at zero and taking the real part gives

    log(1+y)/2 = log 2 + Σ_{k≥1} (−1)^(k+1) T_k(u)/(k 2^k).

Integrate each polynomial using the integer moments and the recurrence T_(k+1)=2uT_k−T_(k−1). Since |T_k|≤1 on this support, after order N the absolute error is at most 1/((N+1)2^N). The independent series for log 2 is twice the atanh series at 1/3. Its omitted positive tail is bounded by the first omitted term times 9/8. The program rounds both final endpoints outward to a grid of 10^−15.
