---
problem: hypercontractivity-ribbon-discrete
date: 2026-11-27
attempter: leonard-maceachern
type: full-solution-claim
status: unverified
---

## Summary

Fix any one of the m symbols. The symmetric channel belongs to the full (p,q) hypercontractivity ribbon exactly when its p-to-q norm inequality holds for every nonnegative input that is constant on the other m−1 symbols. This holds for m ≥ 3, every crossover probability α in [0,1], and all real 1 < p ≤ q, including the range where the channel eigenvalue is negative.

The catalogue tests two-valued functions on arbitrary subsets of the alphabet. The fixed-coordinate criterion uses only the split 1 versus m−1, with the exceptional symbol chosen in advance. For m = 4, for example, the two-valued test includes a 2-versus-2 split. The new criterion lets one omit that entire family. At m = 3 every nonconstant two-valued input already has a singleton level set. After normalization to mean one, the fixed-coordinate inputs have entries 1+t at the chosen symbol and 1−t/(m−1) elsewhere, so a single scalar inequality for every t in [−1,m−1] decides ribbon membership.

Lean verified both equivalences, ribbon_iff_oneCoordinate and ribbon_iff_scalar, by kernel replay. The catalogue checker accepted its frozen statement as a consequence at revision 792d2bc2cefbf0869eeb337830d83f31b1fa915b.

Let α be the crossover probability and λ = 1 − mα/(m−1) the channel eigenvalue on mean-zero functions. For λ > 0, Wolff’s Theorem 3.1 already reduces the contractivity test to two-valued inputs. Cao et al. compute the sharp positive threshold for m = 3, and Kripner et al. give a least-atom operator-norm identity for λ ∈ [0,1] in a November 2026 preprint. The Lean proof uses a single exceptional coordinate and covers the full crossover range, including −1/(m−1) ≤ λ < 0. Wolff’s sharp slices with p = 2 or q = 2 transfer to negative λ by the quadratic norm identity and duality. [Wolff, Theorem 3.1 and Corollary 3.1](https://doi.org/10.4064/sm180-3-3) · [Cao et al., Theorem 1.2](https://arxiv.org/abs/2602.17248v2) · [Kripner et al., Theorem 6.1](https://hexagonmath.org/2611.00051v1)

## Claims

1. **[proved]** The full KL ribbon is equivalent to the fixed-coordinate test and to its one-variable scalar formulation.

## Approach

Write Tf = Ef + λ(f−Ef), where −1/(m−1) ≤ λ ≤ 1. The two-valued bilinear test gives the p-to-q norm inequality for each nonnegative f with one exceptional coordinate, since Tf and its (q−1)st power are constant outside that coordinate.

Normalize f to have mean one and put zᵢ = fᵢ−1. Define h(z) = (1+z)ᵖ−1−pz, k(z) = (1+λz)ᑫ−1−qλz, H = Σh(zᵢ), and F(s) = m[(1+s/m)^(q/p)−1]. For a nonconstant input the desired inequality is Σk(zᵢ) ≤ F(H). Expansion about the constant input with one exceptional coordinate gives λ²(q−1) ≤ p−1. When λ ≤ 0 or p ≤ 2, a second derivative comparison shows that (F(H)/H)h−k is convex on at least one side of zero. On the other side, use each coordinate in turn as the exceptional coordinate, replacing the remaining coordinates by their average. Combining these inequalities using convexity proves the desired bound.

For positive λ and p > 2, apply the result at conjugate exponents q′ ≤ p′ < 2 and use symmetry of the channel. The finite Gibbs inequality gives the relative-entropy characterization used in the catalogue.

## Verification

The catalogue checker accepted InfoTheory.Solutions.HypercontractivityRibbonDiscrete.proof at revision 792d2bc2cefbf0869eeb337830d83f31b1fa915b. [Lean source](../../lean/InfoTheory/Solutions/HypercontractivityRibbonDiscreteOneCoordinate.lean)

    STATEMENT LOCK CHECK PASSED: 130 frozen files match SHA-256 hashes.
    VERIFIED hypercontractivity-ribbon-discrete: OK proof of InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)

## References

[Nair, Theorem 1, for the relative-entropy characterization](https://chandra.ie.cuhk.edu.hk/pub/papers/manuscripts/IZS14.pdf) · [Gu and Polyanskiy, Theorem 3 in arXiv v2, for Potts-channel relative-entropy contraction across both signs of λ](https://arxiv.org/abs/2005.05444v2)

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

Proof archive: https://doi.org/10.5281/zenodo.24618301

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.
