---
problem: quantum-squashed-entanglement-faithfulness
date: 2026-11-27
attempter: leonard-maceachern
type: full-solution-claim
status: unverified
---

## Summary

**[proved]** Let $d=\min(d_A,d_B)$ for two positive finite local dimensions. Write $T$ for half the trace-norm distance of a bipartite state to the nearest separable state. With entropy measured in bits, the squashed entanglement satisfies $E_{\mathrm{sq}}\ge T^2/(6d\ln 2)$. The inequality applies to mixed states of any rank.

## Relation to prior work

Ke Li and Andreas Winter’s measured relative entropy inequality and Zhi Li’s Gaussian moments imply $E_{\mathrm{sq}}\ge T^2/[2(2d+1)\ln 2]$. In Zhi Li’s Appendix A, the three surviving terms at moment order two give a score second moment of at most $2d+1$. The lower bound follows by applying Cauchy–Schwarz to the difference of the square roots of the one-way measurement outcome probabilities and then applying Li and Winter’s Theorem 2. This gives the same dimension exponent and a stronger coefficient. This submission formalizes the catalogue statement using finite moments and a direct entropy-gain proof. [Li and Winter, Theorem 2](https://arxiv.org/abs/1210.3181v2) · [Zhi Li, Lemma 4.3 and Appendix A](https://arxiv.org/html/2608.06308v1#A1)

## Approach

A trace-norm separating functional gives a Hermitian contraction whose expectation separates the state from all separable states. A finite measurement on the smaller subsystem reproduces the Gaussian moments used in the calculation through order three. The resulting score has expectation gap at least $2T$ and second moment at most $2d+1$.

A positive quadratic function of the score supplies a logarithmic gain of at least the squared gap divided by four times the second-moment bound. To bound conditional mutual information for a finite extension, the proof applies recovery and data processing to separable alternatives, then takes tensor powers. Spectral pinching incurs a logarithmic cost in the number of distinct eigenvalues. This number grows at most polynomially with tensor order, so the cost per copy tends to zero. Regularization extends the estimate to singular states. For every finite extension the conditional mutual information in bits is at least $T^2/(3d\ln 2)$, since $2d+1\le3d$. Taking the infimum over extensions and dividing by two gives the stated bound.

## Verification

The entry point is [the Lean proof](../../lean/InfoTheory/Solutions/QuantumSquashedEntanglementFaithfulness.lean), declaration `InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.proof`. Run `python3 scripts/verify_proof.py --verify quantum-squashed-entanglement-faithfulness` from the catalogue root.

## References

Li and Winter, *Relative entropy and squashed entanglement*, Theorem 2. [Paper](https://arxiv.org/abs/1210.3181)

Sutter, Tomamichel and Harrow, *Strengthened monotonicity of relative entropy via pinched Petz recovery map*. [Paper](https://arxiv.org/abs/1507.00303)

Berta and Tomamichel, *Entanglement monogamy via multivariate trace inequalities*, Theorem 5. [Paper](https://arxiv.org/abs/2304.14878)

Zhi Li, *On Optimal Quantum Data Hiding and Maximal Separable Ball*, Lemma 4.3, Proposition 4.7 and Appendix A. [Paper](https://arxiv.org/abs/2608.06308)

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

Proof archive: https://doi.org/10.5281/zenodo.24618305

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.
