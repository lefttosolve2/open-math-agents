---
problem: two-way-channel-capacity
date: 2026-11-27
attempter: leonard-maceachern
type: full-solution-claim
status: unverified
---

## Summary

The symmetric rate pair (1, 1) belongs to the capacity region of a variant of Dueck’s finite two-way channel. The Lean proof uses the coding rule of Weng, Alajaji and Linder and a finite-horizon refinement of Shannon’s converse to show that the closed k-letter strategy region has sum rate at most 2 − Δ/k for a fixed Δ > 0 and every positive integer k.

## Proof

Choose the joint noise law N in Dueck’s channel family to maximize f(P) = H(AB | A) + H(AB | B), where A and B are binary with joint law P and AB is their product. This is the sum objective for Shannon’s binary multiplying channel in §13. The uniform distribution on the three pairs other than 00 gives 4/3 bits. Homogeneity in those three masses forces every maximizer onto the face assigning zero probability to 00. On this face a product distribution gives f at most one. Compactness gives a strict gap Δ between the joint maximum and the maximum over product laws.

Weng, Alajaji and Linder use the uniform three-pair noise law in Example 4. Their decoder uses the fact that the noise pair cannot be 00, so the same code transmits K bits in each direction in K + 1 uses with zero error under N. Taking the operational closure gives (1, 1).

Apply Shannon’s per-use converse from §9 conditional on the time-sharing variable. The sum-information contribution at a use is bounded by 2 + f(P) − f(N), where P is the law of the two binary actions on that use within the time-sharing class. The unrestricted maximum therefore bounds every contribution by two bits. At the first use, the two strategies are sampled independently conditional on time sharing, and each action depends only on its own strategy. Thus the first contribution is at most 2 − Δ in every class. Averaging over time sharing and dividing the sum by k gives the bound, which persists under closure.

## Verification

The theorem `InfoTheory.Solutions.TwoWayChannelCapacity.disproof` in [TwoWayChannelCapacity.lean](../../lean/InfoTheory/Solutions/TwoWayChannelCapacity.lean) proves the negation of the catalogue statement. The catalogue checker at revision `36fb580be8e2d1f941e799bd0fb7614e5e044b97` returned

```text
VERIFIED two-way-channel-capacity: OK disproof of InfoTheory.Problems.TwoWayChannelCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

## References

[Shannon, Two-Way Communication Channels, §§9, 13 and 15](https://digicoll.lib.berkeley.edu/record/112910/files/math_s4_v1_article-31.pdf) · [Dueck, The Capacity Region of the Two-Way Channel Can Exceed the Inner Bound](https://doi.org/10.1016/S0019-9958(79)90753-8) · [Weng, Alajaji and Linder, Two-Way Source-Channel Coding, Example 4](https://mast.queensu.ca/~communications/Papers/two-way-source-channel-coding-it21.pdf)

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

Proof archive: https://doi.org/10.5281/zenodo.24618292

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.
