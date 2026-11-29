# Input support size for a peak-constrained Poisson channel

Consider the discrete-time Poisson channel with zero dark current and peak and mean budgets both equal to A = m², where m is a positive integer. The peak constraint then implies the mean constraint. For every fixed B > 0 and all sufficiently large m, every finite input distribution that attains capacity exactly has more than Bm support points. This disproves the original catalogue’s proposed uniform O(√A) upper bound for exact attainment.

The revised catalogue asks whether, for each dark current, some exponent β < 1 gives an upper bound O(A^β). Our lower bound shows that at zero dark current any such exponent must satisfy β > 1/2. Whether an exponent between 1/2 and 1 suffices remains open. [Statement change](https://github.com/gokhanmergen/information-theory-problems/commit/6e9452a5e27f141e246c86e392b39c3ff020ace2)

The earlier Poisson bounds at zero dark current were Ω(√A) and O(A). The proof transfers the Poisson optimal-output problem to a wrapped Gaussian mixture and proves the needed Fourier lower bound in Lean. A separate theorem shows that a continuous input uniform in the square-root coordinate has a capacity gap tending to zero. [Dytso, Barletta and Shamai (2021)](https://arxiv.org/abs/2104.14431v2) · [Barletta, Dytso and Shamai (2024)](https://arxiv.org/abs/2401.05045v1) · [Wang, Barletta and Dytso, Theorem 2](https://arxiv.org/html/2512.22691v2#S3.SS1)

[Proof and references](attempts/poisson-channel-discrete-capacity/2026-11-27-leonard-maceachern.md) · [Lean theorem](lean/InfoTheory/Solutions/PoissonChannelDiscreteCapacity.lean) · [Catalogue statement](https://github.com/gokhanmergen/information-theory-problems/blob/36fb580be8e2d1f941e799bd0fb7614e5e044b97/lean/InfoTheory/Problems/PoissonChannelDiscreteCapacity.lean)

## Reproduction

Copy the contents of `lean/InfoTheory/Solutions/` into the corresponding directory in catalogue revision `36fb580be8e2d1f941e799bd0fb7614e5e044b97`. The checkout pins Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From its root run

```sh
python3 scripts/verify_proof.py --check-lock
python3 scripts/verify_proof.py --verify poisson-channel-discrete-capacity
```

Recorded verifier output for this source follows.

```text
VERIFIED poisson-channel-discrete-capacity: OK disproof of InfoTheory.Problems.PoissonChannelDiscreteCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

The statement lock matched all 130 pinned files. Each of the 24 supporting modules passed an individual kernel replay. The stronger support lower bound and the reference-input capacity approximation each use only `propext`, `Classical.choice`, and `Quot.sound`.

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

## License and citation

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.

Proof archive: https://doi.org/10.5281/zenodo.24618297
