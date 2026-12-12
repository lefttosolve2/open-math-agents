# A lower bound for the classical Lorenz attractor

For the Lorenz equations at parameters (10, 28, 8/3), the Hausdorff dimension of Tucker's attractor lies in **[2.03512, 2.401313]** (dimensionless). The new estimate is the lower endpoint. It comes from prescribing past returns on each of an interval of parallel slices. The upper endpoint rounds up the published global Lyapunov-dimension bound. The exact Hausdorff dimension remains open.

## Section and published input

Write P for Tucker's first return to the section at z = 27. In the coordinates (u,v) used for the grid, the physical coordinates are x = u+v and y = [9(u+v)+√1201 (u−v)]/20. We use Tucker's rigorous forward trapping and identification of the maximal section invariant set with the section attractor. In particular any point admitting arbitrarily long past orbits in the trapping region N belongs to the attractor. The section data are part of Tucker's published computer-assisted proof. [Paper, code and data](https://pi.math.cornell.edu/~warwick/main/rodes.html) · [Immler's account of the grid conventions](https://pmc.ncbi.nlm.nih.gov/articles/PMC6044317/)

The program embeds a projection of the 7,259 rows of Tucker's ResultFile. To reproduce it, take the integer columns 1, 2, 10, 11, 13 and 14 (one-based), sort the six-tuples lexicographically, then pack each as six big-endian signed 16-bit integers. The source file has SHA-256 `1761265eb566d74cf1118af426538d57c5389011ca73b635f956d13ceea50046`. The checker verifies the packed digest before adding the reflected cells by symmetry. A source cell has half-width 1/256 in each grid coordinate. Its return is enclosed using the four target indices padded outward by 3 grid units, covering even whole cells intersecting the target box padded by 1 grid unit. [Original ResultFile](https://pi.math.cornell.edu/~warwick/main/rodes/ResultFile)

## Which return sequences occur

Put s = (120u−43v)/50. Intersect N with the closed strips 0.2 ≤ s ≤ a for a = 4.125, 3.15 and 1.86. Call these strips A+, B+ and C+ respectively. Their negatives are A−, B− and C−. A crossing is a path in a strip joining its two s boundaries, in either direction. A chain of edge-adjacent source cells supplies an initial crossing of A+ by joining their centers and trimming the resulting path. All coordinates in this argument are dimensionless.

For each indicated boundary the table gives the outward enclosure of 12800 s(Pp), over every source cell intersecting s(p) at that boundary.

| s(p) | Minimum | Maximum |
| --- | ---: | ---: |
| 0.2 | −70092 | −52984 |
| 4.125 | 40572 | 43642 |
| 3.15 | 23948 | 27412 |
| 1.86 | −2358 | 2306 |

P is continuous throughout the strips. The time bound below verifies return throughout their compact union and the returns are regular by Tucker's section construction. P maps a crossing continuously into N. Its endpoint values in the table imply that its image contains a crossing of A of the opposite sign, from any of A, B and C. For a visit of the same sign it contains a crossing of B from A, or C from B. Each crossing subpath can be restricted in the original path parameter, preserving its entire specified finite itinerary. Reflection gives both signs. The checker also verifies that all cells meeting 0.2 ≤ s ≤ 1.85 return below 0.2, so every retained same-sign transition starts with |s| > 1.85.

Use a block of 1,000 alternating runs, starting in A+ and ending on entry to A+ after its last sign change. Prescribe 493 runs of length one, 311 of length two, and 196 of length three. Each ordering gives 1,703 return steps with 1,000 sign changes and 703 same-sign transitions. There are W = binom(1000,493) binom(507,311) distinct orderings, distinguished by their sign sequences. Any finite string of blocks can be concatenated and ends with a full A+ crossing.

Fix any s₀ between 0.2 and 4.125 and any infinite sequence of past blocks. For each finite suffix the final crossing contains a point with s = s₀ and all those prescribed past visits. Take a diagonal convergent subsequence of the visits in the compact strips. Continuity of P gives the required full past. Let E be the compact set of all such endpoints over the closed range of s₀ and all past sequences (compactness follows by the same argument). The unique past of a first-return orbit gives each point of E a single code. Every point of E belongs to the section attractor. The closure of its saturation by the full flow is therefore a compact invariant subset of Tucker's attractor.

## Inverse expansion over a block

Use the Euclidean norm in physical coordinates. For the Lorenz vector field F, write μ(M) for the largest eigenvalue of (M+Mᵀ)/2. Over each coded flight the checker bounds the integral of μ(−DF) by 20, and by 13 if |s| ≥ 1.85 at the start. Both bounds are dimensionless. It encloses trajectories over at most 3/2 Lorenz time units. The corresponding bounds on reverse-time flow derivatives follow from the logarithmic-norm differential inequality. The cost over one block is at most 1000·20 + 703·13 = 29139.

At all coded visits |x|, |y| < 6 and the normal velocity xy−72 is strictly below −36 in Lorenz units. The projection onto the section along F has norm √[1+101(x−y)²/(72−xy)²] < 4. Regard the whole inverse block Q as one hitting-time map. Differentiating it gives the reverse-time flow derivative followed by this *single* projection at its final point. Thus the derivative of Q at every coded endpoint has norm at most 4 exp(29139).

Q has local smooth extensions at the endpoints by transverse return and the inverse function theorem. For clarity about uniformity, consider the compact space of complete pasts ending in A+. Projection to the endpoint is a continuous bijection onto E, by uniqueness of the past, hence a homeomorphism. Consequently nearby endpoints in E have the same most recent block and their preimages track the same local inverse. Continuity of the derivative gives neighborhoods on which that extension has Lipschitz constant at most 8 exp(29139). A finite subcover by smaller balls gives a single distance δ > 0 below which endpoints have the same most recent block and obey this bound. Set L = exp(29142), which exceeds that Lipschitz constant.

## From codes to Hausdorff dimension

Give past sequences distance L^(−m) when they agree on their m most recent blocks before differing. Endpoints closer than δ L^(−m) have matching recent blocks for at least m iterations of Q. Thus the map sending endpoints to codes is Lipschitz with a fixed constant. On each slice s = s₀ this map is onto the full sequence space. Uniform Bernoulli measure on the sequence space assigns mass W^(−m) to a cylinder of diameter L^(−m), so its Hausdorff dimension is log(W)/log(L). This lower bounds the dimension of each slice. The Hausdorff slicing inequality applied to E and the interval of slice values gives dim_H E ≥ 1 + log(W)/29142. Transverse smooth flow boxes are locally bi-Lipschitz and add a time interval. The flow saturation therefore has dimension at least 2 + log(W)/29142. These arguments use neither an invariant probability measure for the Lorenz flow nor numerical Lyapunov exponents.

## Integration and arithmetic

The verifier propagates a ball about a quartic polynomial on each step of 1/128 Lorenz time units. All polynomial coefficients and ball radii are integer multiples of 2^(−22). With θ in [0,1] denoting time within one step, the polynomial p follows the Taylor recurrence for dp/dθ = F(p)/128, rounding each new coefficient. The residual is bounded coefficient by coefficient. Rounding contributes at most 3(j+1) grid units for each of the first four derivative coefficients. All coefficients of degrees four through eight in the quadratic vector field are bounded with exact convolutions and outward division.

For an error e, the quadratic term (0,−eₓe𝓏,eₓeᵧ) has zero dot product with e. Thus the Euclidean error grows at most at rate μ(DF(p)) times its radius, plus the polynomial defect. Replacing the lower diagonal block of the symmetric Jacobian by −I gives μ(DF(p)) ≤ k whenever (38−p𝓏)²+pᵧ² ≤ (2k+11)²−81 and k ≥ 0. The polynomial coefficient sums bound the coordinates throughout the step. Multiplying the sum of incoming radius and integrated defect by 128/(128−k) ≥ exp(k/128) bounds the error throughout the step, including its endpoint.

On the resulting true trajectory tube, a Schur-complement bound gives μ(−DF) ≤ b if b ≥ 10 and (38−z)²+y² ≤ 4(b−10)(b−8/3). The checker sums nonnegative upper bounds b/128 through a certified downward section crossing. Any earlier first return costs at most this sum. The crossing test requires a tube known to be above z = 27 followed by one known to be below, with any intervening possible crossings strictly downward inside |u|,|v| < 6. Failed coarse cells are split into four dyadic subcells and retried. The initial ball encloses the physical image of each grid subcell, using an integer square root for √1201 and outward rounding. NumPy object arrays carry the integer interval calculations.

Finally, exact binomial coefficients and a rational lower partial sum for log 2 give log(W)/29142 > 0.03512. The upper endpoint uses 3 − (82/3)/(11+√1201) < 2.401313 from the Leonov global Lyapunov-dimension bound, with an outward rational square root. Run `python3 run.py` with NumPy and Python 3.12. The project’s single-core Docker check completed in 12 seconds on the submission machine. It prints refinement counts followed by the rational interval as JSON. [Global Lyapunov-dimension formula](https://arxiv.org/abs/1508.07498)
