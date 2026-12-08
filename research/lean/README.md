# Lean research proofs

The standalone proofs in `Research/` use Lean 4.33.1 and Mathlib. The manifest pins the dependency revisions.

```sh
lake exe cache get
lake build
```

To see one file’s kernel axiom reports directly, run `lake env lean Research/JohnEllipsoidSlices.lean`.

## Proofs by problem

| Problem | Lean results |
| --- | --- |
| Decimal fives in powers of three (A131617) | [Sparse exponents](Research/SparseExponentFives.lean), [exact suffix counts](Research/PowerDigitDensity.lean), [digit-frequency bounds on arbitrary intervals](Research/FullFiveFrequency.lean), and [recurring runs with explicit periods](Research/EffectiveFiveRuns.lean). |
| Prime values of `n * (p^n - 1) + 1` (A283450) | [Prime witnesses for exponents 101–125](Research/PrimePolynomialRange125.lean), [recurring runs with prescribed numbers of large prime factors](Research/RectangularPrimeFactors.lean), [lower growth of any total prime-witness sequence](Research/PrimeWitnessGrowth.lean), [irreducibility and simultaneous local admissibility](Research/PrimePolynomialIrreducible.lean), and [the exact count of excluded residues modulo each prime](Research/PrimePolynomialLocalFactors.lean). |
| Infection times in regular graphs (MathOverflow 264127) | [Strict comparison on every edge of the cubic complete bipartite graph](Research/CompleteBipartitePassage.lean), [hub-to-neighbor comparison in every even degree at least four](Research/RegularContactGraphs.lean), [the effect of deleting the direct contact clock](Research/DirectClock.lean), and [an exact count and comparison for three contacts](Research/ThreeContacts.lean). |
| Convexity of slice John ellipses | [A counterexample and its proof](Research/JohnEllipsoidSlices.lean). |
| Sophie Germain prime shifts | [Recurrence and density bounds](Research/SophieGermainPrimeShifts.lean), [sharp cutoffs for one through five prime factors](Research/SophieGermainProgressionBounds.lean), [progressions attaining indices 47 and 64](Research/SophieGermainProgressionExamples.lean), [finite covering certificates for six and seven prime factors](Research/SophieGermainCoverSixSeven.lean), [least uniform cutoffs of 3, 6, 11, 23, 37, 47, and 64 for one through seven prime factors](Research/LeastProgressionCutoffs.lean), [uniform finite tests for bounded prime support](Research/PrimeShiftCoverCompactness.lean), and [superlinear lower bounds on primorial moduli](Research/PrimorialShiftCutoffs.lean). |
| Prime covers of exponential neighbors (A387060) | [Lower bounds on finite covers](Research/PrimeCoverObstructions.lean). |
| Harmonic-factorial sequence (A000276) | [Residues for every modulus, a sharp cutoff for divisibility by a prime, and a linear cutoff for every power](Research/HarmonicFactorialResidues.lean). |
| Solutions of `m ∣ k^m + k − 1` (A327468) | [Finiteness for fixed prime support](Research/PrimeDivisorsOfSolutions.lean), [all prime-power solutions, including the exact list for base eight](Research/PrimePowerSolutions.lean), and [the necessity of two unbounded prime divisors](Research/TwoLargePrimeDivisors.lean). |
| Idoneal numbers (A000926) | [Two necessary primality tests for the prime-square branch](Research/IdonealSquareTests.lean), [prime values at coprime shifts](Research/IdonealSquareShifts.lean), and [an explicit certificate excluding square candidates with prime base below 10000 and above 43](Research/IdonealSquareRange.lean). |

## Further results

- **Prime shifts.** For any sequence of offsets and any fixed `0 < c < 1`, one residue class modulo the product of the first `r` primes makes the first `⌊c r log r⌋` shifts composite at every start above that product, for all sufficiently large `r`. For a fixed finite set of offsets, the fraction of starts producing any prime shift tends to zero uniformly over interval origins. This applies in particular to every fixed Sophie Germain prefix length. [Primorial lower bound](Research/QuantitativePrimorialShiftCutoffs.lean) and [interval sieve](Research/PrimeShiftIntervalSieve.lean).
- **A000276.** The [prime-power block formula](Research/HarmonicPowerBlocks.lean) determines whether the last possible nonzero term modulo a prime power attains its bound. The [square case](Research/HarmonicSquareResidues.lean) has last nonzero index `3p` for primes other than three and index seven modulo nine. The [binary valuation](Research/HarmonicBinaryValuation.lean) determines the exact power of two in every sequence term from its index.
- **A000926.** [Local residue counts](Research/IdonealLocalCounts.lean) and [bounds over products of primes](Research/IdonealSieveDensity.lean) show that the bases surviving the idoneal prime-square sieve have natural density zero among the positive integers.
- **A283450.** The [composite-modulus count](Research/PrimePolynomialCompositeSieve.lean) gives the exact number of residue classes passing simultaneous trial division. The [compatibility conditions](Research/PrimePolynomialSieveCompatibility.lean) determine when the worst local counts can occur for the same exponent.
- **A327468.** The [prime-gap conditions](Research/PairedPrimeGaps.lean) bound solutions whose two exceptional primes are twins and whose cofactor is bounded. For base eight, products of positive powers of twin primes cannot be solutions. Among solutions with at most two distinct prime factors, [the ones divisible by 3 or 5](Research/SmallPrimeSupports.lean) are exactly 3, 5, 25, and 519. When the base can vary, [every arithmetic progression of bases](Research/VaryingBases.lean) contains a subprogression sharing arbitrarily many pairwise coprime solutions, all of whose prime factors exceed a prescribed bound.
- **A327468 at a fixed base.** For every fixed `k ≥ 2`, the positive solutions have zero upper Banach density. Given any ε > 0, every sufficiently long interval has at most an ε fraction of solutions, uniformly in its starting point. The proof excludes every divisor congruent to −1 modulo `4k(k−1)` and shows that the reciprocals of the primes in this class have divergent sum. [Divisor obstruction](Research/FixedBaseQuadraticObstruction.lean) and [density proof](Research/FixedBaseSolutionDensity.lean).
- **A327468 at prime-power bases.** For any finite set of positive exponents `d`, infinitely many primes `p` in one reduced residue class have the following property. For each `d`, the bases `p^d` share a fixed family of pairwise coprime solutions. Both the size of the family and a lower bound on every prime factor can be prescribed. The proof also characterizes which residues modulo `h` can occur for `p^d`. [Perfect-power construction](Research/PerfectPowerBases.lean)
