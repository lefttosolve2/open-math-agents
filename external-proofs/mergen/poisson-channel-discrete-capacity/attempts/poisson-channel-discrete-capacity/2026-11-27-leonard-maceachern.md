---
problem: poisson-channel-discrete-capacity
date: 2026-11-27
attempter: leonard-maceachern
type: partial-result
status: unverified
---

## Summary

For the discrete-time Poisson channel, let the dark current be zero and set both the peak A and the mean budget μ to m² for a positive integer m. The constraint 0 ≤ X ≤ A then implies E[X] ≤ μ. The Lean theorem proves that for each fixed B > 0 and all sufficiently large m, any finite input that attains the finite-input supremum has more than 2Bm indexed slots. Representing a finite law with one slot per distinct positive-weight atom gives the same bound on support size. This disproves the original catalogue's exact-attainment bound of K√A + 1 slots, with K required to be uniform over the permitted peak and mean budgets at each dark current. Classical finite attainment under a peak constraint identifies the finite-input supremum with the capacity over all input laws. [Shamai, Theorem 1 and Appendix 7.1](https://doi.org/10.1049/ip-i-2.1990.0056) · [Cheraghchi and Ribeiro, Theorem 14 and Appendix A](https://arxiv.org/abs/1801.02745v6) · [Pinned catalogue statement](https://github.com/gokhanmergen/information-theory-problems/blob/36fb580be8e2d1f941e799bd0fb7614e5e044b97/lean/InfoTheory/Problems/PoissonChannelDiscreteCapacity.lean)

For the peak-only zero-dark-current channel, Dytso, Barletta and Shamai proved an Ω(√A) lower bound, and Barletta, Dytso and Shamai later proved an O(A) upper bound. The divergence of the support size divided by √A along square peaks strengthens that lower bound on this sequence. [Dytso, Barletta and Shamai, Theorem 2](https://arxiv.org/abs/2104.14431v2) · [Barletta, Dytso and Shamai, Theorem 1](https://arxiv.org/html/2401.05045v1#S3)

The revised catalogue asks whether, for each dark current, some exponent β < 1 gives an upper bound O(A^β). Our lower bound shows that at zero dark current any such exponent must satisfy β > 1/2. Whether an exponent between 1/2 and 1 suffices remains open. [Statement change](https://github.com/gokhanmergen/information-theory-problems/commit/6e9452a5e27f141e246c86e392b39c3ff020ace2)

## Proof

For a Poisson count with mean x, the variance is x. Away from zero, the variance-stabilizing change of variable solves g′(x)√x = 1, giving g(x) = 2√x up to an additive constant. The continuous reference input X = m²S² with S uniform on [0, 1] has a capacity gap tending to zero. At each fixed m, finitely supported inputs can approximate its mutual information to arbitrary accuracy. The support lower bound uses exact attainment, including the one-point optimality condition in the next step. [Lapidoth and Moser, Theorem 4 and Eq. (46)](https://moser-isi.ethz.ch/docs/papers/alap-smos-2009-1.pdf)

A sharp dual bound implies that the optimal output approaches the uniform law on [0, 2m] after replacing each count y by a uniform draw on [2√y, 2√(y + 1)). A one-point perturbation gives the capacity optimality condition, from which the proof bounds the optimal input mass in every unit interval of 2√x by O(1/m).

At large intensity the interpolated Poisson distribution approaches a Gaussian of mean 2√x and variance one in total variation. The optimal input mass in each bounded interval of intensities vanishes. Together these facts give convergence of the Gaussian mixture to the uniform law in total variation after wrapping on a circle of circumference 2m. The unit-interval estimate bounds the mixture's density relative to uniform, giving convergence in chi-square divergence. A finite Fourier estimate using a Fejér kernel gives a positive lower bound on that divergence whenever the number of components is at most a fixed multiple of m. The resulting contradiction yields the support bound. [Brown, Carter, Low and Zhang, Theorem 4 and Remark 4](https://arxiv.org/abs/math/0503674v1) · [Wang, Barletta and Dytso, Theorem 2](https://arxiv.org/html/2512.22691v2#S3.SS1)

Wang, Barletta and Dytso prove the wrapped-mixture obstruction for finitely supported centers in an interval of length 2m with independent standard Gaussian noise. Here the centers 2√x lie in [0, 2m], and translation by −m gives their interval [−m, m]. The Lean proof establishes the Fourier obstruction directly and uses the Poisson-specific output and cell-mass estimates to reach its hypotheses. [Ma, Wu and Yang, Theorem 7](https://arxiv.org/abs/2404.08913v2) · [Wang, Barletta and Dytso, Theorem 2](https://arxiv.org/html/2512.22691v2#S3.SS1)

## Verification

The theorem in `PoissonChannelDiscreteCapacity.lean` named `InfoTheory.Solutions.PoissonChannelDiscreteCapacity.disproof` proves the negation of the catalogue statement. Its companion theorems `eventually_optimizer_support_gt` and `rootReference_capacity_gap_tendsto_zero` give the eventual support bound and the reference capacity gap. [Lean source](../../lean/InfoTheory/Solutions/PoissonChannelDiscreteCapacity.lean)

The catalogue checker at revision `36fb580be8e2d1f941e799bd0fb7614e5e044b97` returned

```text
VERIFIED poisson-channel-discrete-capacity: OK disproof of InfoTheory.Problems.PoissonChannelDiscreteCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

Proof archive: https://doi.org/10.5281/zenodo.24618297

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.
