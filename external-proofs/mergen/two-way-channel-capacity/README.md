# Finite-horizon bounds for a discrete memoryless two-way channel

This Lean formalization gives a variant of Dueck’s discrete memoryless two-way channel whose capacity region contains (1, 1). For every finite strategy length k, the corresponding closed inner bound has sum rate at most 2 − Δ/k for a fixed Δ > 0.

[Proof and references](attempts/two-way-channel-capacity/2026-11-27-leonard-maceachern.md) · [Lean theorem](lean/InfoTheory/Solutions/TwoWayChannelCapacity.lean) · [Catalogue statement](https://github.com/gokhanmergen/information-theory-problems/blob/36fb580be8e2d1f941e799bd0fb7614e5e044b97/lean/InfoTheory/Problems/TwoWayChannelCapacity.lean)

## First-use bound

Shannon’s per-use converse in §9 bounds the contribution of each use by a single-letter mutual information. At the first use, the strategies are independent conditional on time sharing, so the first contribution is bounded by the product-input maximum. The proof selects a noise law that makes the unrestricted sum bound equal to two bits, with a fixed gap Δ to the product-input bound. Summing over k uses and dividing by k gives the stated half-space bound, which also holds after closure. Shannon’s §15, Theorem 5, gives the limiting strategy-region characterization. [Shannon’s converse and strategy regions](https://digicoll.lib.berkeley.edu/record/112910/files/math_s4_v1_article-31.pdf)

Dueck introduced the channel construction to show that adaptive coding can exceed Shannon’s one-letter inner bound. Example 4 of Weng, Alajaji and Linder uses a noise law supported on the three pairs other than 00 and sends K bits in each direction in K+1 uses with zero error. The same decoding rule works for the selected noise law because it assigns zero mass to 00. Taking the operational closure gives (1, 1). [Dueck (1979)](https://doi.org/10.1016/S0019-9958(79)90753-8) · [Weng, Alajaji and Linder (2021), Example 4](https://mast.queensu.ca/~communications/Papers/two-way-source-channel-coding-it21.pdf)

## Reproduction

Copy the contents of `lean/InfoTheory/Solutions/` into the corresponding directory in catalogue revision `36fb580be8e2d1f941e799bd0fb7614e5e044b97`. The checkout pins Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From its root run

```sh
python3 scripts/verify_proof.py --check-lock
python3 scripts/verify_proof.py --verify two-way-channel-capacity
```

Recorded verifier output for this source follows.

```text
VERIFIED two-way-channel-capacity: OK disproof of InfoTheory.Problems.TwoWayChannelCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

## License and citation

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.

Proof archive: https://doi.org/10.5281/zenodo.24618292
