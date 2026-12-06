# A finite noisy-repetition certificate for one-way BB84

At a symmetric bit-error probability of 0.13115101070766, a specified finite inner protocol gives a strictly positive rate for every admissible Bell-diagonal distribution. The rate bound is extremely small. The upper endpoint 1/2 is the endpoint of the problem's parameter domain. This contribution concerns the lower endpoint.

| Error probability | Preprocessing bias t | Raw bits per block | Guaranteed rate, bits per raw bit |
|---:|---:|---:|---:|
| 0.131 | 0.11 | 3,000,000 | at least 2⁻³⁹⁵⁸⁶ |
| 0.13115 | 0.009 | 60,000,000,000 | at least 2⁻⁵²⁸⁹⁷⁰⁹ |
| 0.13115101070766 | 0.0000001 | 3.3 × 10³⁰ | at least 2 raised to −35,917,088,302,123,122 |

Smith, Renes and Smolin introduced the noisy repetition protocol. Denis Titov previously compared its two affinities, derived the limiting one-layer threshold, and gave finite witnesses at 0.131 and 0.13115 using 16,777,216 and 549,755,813,888 raw bits, respectively. We use a concentration bound on the eigenvalue tie event and a bound on Bob's conditional entropy with a matching prefactor. This gives a shorter sufficient block at both comparison points and an integer-arithmetic witness close to the same one-layer limit. Titov also reports a higher threshold with *correlated* preprocessing. The present certificate uses independent flips and leaves the unrestricted threshold open. [Smith, Renes and Smolin](https://arxiv.org/abs/quant-ph/0607018) · [Titov's one-layer proof](https://github.com/DTitovAI/physics-commons-research/blob/eddb17f86b533c148f4f4b064a7ece5c68953871/pc-250/proof.md) · [Correlated-preprocessing report](https://github.com/OpenRSI-Foundation/physics-commons/issues/231)

## Explicit protocol and uniformity

Write p for the observed error probability, a = 1 − 2p, b = 2√(p(1−p)). Alice flips each raw bit independently with probability (1−t)/2. She keeps the first resulting bit V and announces the XOR of each remaining resulting bit with V. Given any public parity string, V is uniform. Bob can undo the known bit offsets. His n observations, conditional on V, are independent binary symmetric channel outputs with crossover (1−at)/2.

For Eve, consider first the binary pure states with columns (√(1−p), ±√p), of overlap a. These dominate every allowed Bell-diagonal raw-bit ensemble by an explicit channel. Label the Bell weights qᵤ𝓏 by the bit- and phase-error masks u,z in {0,1}. After Alice's Z measurement and tracing out Bob, Eve's state for raw bit x is block diagonal in u. Its unnormalized conditional vector has coordinates √qᵤ₀ and (−1)ˣ√qᵤ₁ in that block, up to an x-independent basis change. Coherently concatenate the two blocks. The two concatenated unit vectors have inner product Σᵤ(qᵤ₀−qᵤ₁) = a, so an isometry maps the original pair of pure states to this pair. Dephasing the block label reproduces the allowed ensemble, including zero-weight blocks. The tensor power of this channel also applies after Alice's classical randomization and public communication. Data processing bounds Eve's conditional entropy from below by that of the dominating ensemble. Bob's marginal uses just the measured bit-error probability p.

For that dominating ensemble, undoing the public offsets by phase flips leaves two equiprobable product states ρ₊⊗ⁿ and ρ₋⊗ⁿ, with ρ± = (I + aZ ± btX)/2. The entropy difference below is an achievable number of bits per block in the rate expression in the brief. Repeating independent blocks divides that difference by n to give an asymptotic rate per raw bit. [Kern and Renes, BB84 reduction](https://arxiv.org/abs/0712.1494)

## The two affinities

Set B = √(1−a²t²), the classical Bhattacharyya coefficient, and Q = Tr(√ρ₊ √ρ₋). The trace-one qubit identity √ρ = (ρ + √det(ρ) I)/√(1+2√det(ρ)) gives

    Q = 1 − b²t² / (1 + b√(1−t²)).

Below n is even, t√n ≥ 1, Q ≥ 1/2, b² ≤ a² and a ≥ 1/2. The checker verifies these hypotheses.

## Eve's conditional entropy

Let λᵢ be the two eigenvalues, in the same order for either state, and uᵢ,vⱼ their orthonormal eigenbases. Choose each eigenbasis pair with probability √(λᵢλⱼ)|⟨uᵢ,vⱼ⟩|²/Q and take n independent pairs. With index 1 denoting the larger eigenvalue, let D be the first index indicator minus the second. Its distribution is symmetric on {−1,0,1}. Indeed ρ₋ = Zρ₊Z, and the change-of-basis matrix can be chosen Hermitian. Its off-diagonal squared overlap is b²t²/(a²+b²t²), from the two Bloch directions (±bt,0,a). Consequently

    Var(D) = 2√det(ρ₊) b²t² / [Q(a²+b²t²)] ≤ 2t².

For m=n/2 the sum of m increments has variance at most nt². Chebyshev gives probability at least 3/4 to the integer interval [−2t√n,2t√n], which has at most 5t√n integers. By symmetry and Cauchy–Schwarz the probability that two independent halves sum to zero is at least (3/4)²/(5t√n). At a tie the two product eigenvalues are equal.

For completeness, write M for the sum over all product eigenbasis pairs of their squared overlap times the minimum of their two product eigenvalues. Inserting the optimal binary test T and its complement in the overlap, then using |s+t|² ≤ 2(|s|²+|t|²), gives M ≤ 4Perr, where Perr is the equiprobable optimal guessing error. In the T term, use the eigenvalue of the minus state and sum out the plus basis. In the complementary term, reverse the roles. The tie terms give M ≥ Qⁿ Pr(tie), as the minimum then equals the geometric mean. Since conditional von Neumann entropy is at least conditional min-entropy, H(V|E) ≥ −log₂(1−Perr) ≥ Perr. We have proved H(V|E) ≥ 9Qⁿ/(320t√n). All these entropies are conditional on the public parities. [König, Renner and Schaffner](https://arxiv.org/abs/0807.1338)

## Bob's conditional entropy

For binary output likelihoods u,w with equal priors, put x = |ln(u/w)|. Their contribution to conditional entropy divided by √(uw) is

    g(x) = [exp(x/2) ln(1+exp(−x)) + exp(−x/2) ln(1+exp(x))]/(2 ln 2).

Using ln(1+s) ≤ s, ln 2 ≥ 1/2 and 2+x ≤ 4 exp(x/4) gives g(x) ≤ 4 exp(−x/4). Under the normalized geometric-mean likelihood for Bob, the n observed bits are independent and unbiased. For n/2+j successes, x = 2|j| ln((1+at)/(1−at)) ≥ 4at|j|. The largest binomial probability is at the center and at most 1/√(n+1), by induction on even n using the successive ratio (n+1)/(n+2). Summing the geometric series over all integer j gives

    H(V|Y) ≤ 4 Bⁿ (1+2/(exp(at)−1))/√(n+1) ≤ 12 Bⁿ/(at√n).

## Exact positivity check

If (Q/B)ⁿ > 1024, subtracting Bob's upper bound from Eve's lower bound gives more than Bⁿ/(t√n) bits per block, since 9·1024/320 − 12/a ≥ 4.8. The rate per raw bit thus exceeds Bⁿ/n² for all the tested parameters.

The checker encloses each square root between dyadic rationals of denominator 2²⁵⁶ by integer square root. With a lower endpoint for Q and an upper endpoint for B, it forms a positive rational lower bound z on Q/B − 1. The first 33 terms of (1+z)ⁿ already exceed 1024 in exact rational arithmetic. Keeping only positive terms avoids both underflow and construction of an n-qubit matrix.

Finally x = a²t² ≤ 1/2 implies −log₂ B ≤ 2x, since −ln(1−x) ≤ 2x and ln 2 ≥ 1/2. The integer exponent printed by the program rounds the rate down using n² ≤ 2 to the power 2·bit_length(n). Numerical tolerances and floating-point logarithms play no role.
