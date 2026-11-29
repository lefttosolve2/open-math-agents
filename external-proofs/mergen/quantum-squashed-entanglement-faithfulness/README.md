# A Lean proof of a trace-distance bound for squashed entanglement

Leonard MacEachern

Let $d=\min(d_A,d_B)$ for two positive finite local dimensions. Write $T$ for half the trace-norm distance of a bipartite state to the nearest separable state. With entropy measured in bits, the squashed entanglement satisfies $E_{\mathrm{sq}}\ge T^2/(6d\ln 2)$. The inequality applies to mixed states of any rank.

## Relation to prior work

The same $1/d$ dependence, with the stronger coefficient $1/[2(2d+1)\ln 2]$ multiplying $T^2$, follows from Ke Li and Andreas Winter’s one-way measured relative entropy bound and Zhi Li’s Gaussian measurement moments. At moment order two, Zhi Li’s Appendix A leaves three terms with norm bounds $d,d,1$ for the rescaled score. The score recovers the expectation of a separating Hermitian contraction and has second moment at most $2d+1$. Cauchy–Schwarz applied to the difference of square roots of the two outcome distributions then gives a measured relative entropy of at least $T^2/[(2d+1)\ln 2]$ bits. The factor of one half comes from Li and Winter’s Theorem 2. The antisymmetric-state upper bound of Christandl, Schuch and Winter shows that the exponent of $d$ is optimal. The contribution here is the Lean formalization at coefficient $1/(6d\ln 2)$. It uses a finite measurement and a direct entropy-gain proof. [Li and Winter, Theorem 2](https://arxiv.org/pdf/1210.3181v2#page=4) · [Zhi Li, Lemma 4.3 and Appendix A](https://arxiv.org/html/2608.06308v1#A1) · [Christandl, Schuch and Winter, Lemma 6](https://arxiv.org/pdf/0910.4151v5#page=7)

## Formalized proof

A trace-norm separating functional gives a Hermitian contraction whose expectation separates the state from all separable states. A finite measurement on the smaller subsystem reproduces the Gaussian moments used in the calculation through order three. The resulting score has expectation gap at least $2T$ and second moment at most $2d+1$.

A positive quadratic function of the score supplies a logarithmic gain of at least the squared gap divided by four times the second-moment bound. To bound conditional mutual information for a finite extension, the proof applies recovery and data processing to separable alternatives, then takes tensor powers. Spectral pinching incurs a logarithmic cost in the number of distinct eigenvalues. This number grows at most polynomially with tensor order, so the cost per copy tends to zero. Regularization extends the estimate to singular states. For every finite extension the conditional mutual information in bits is at least $T^2/(3d\ln 2)$, since $2d+1\le3d$. Taking the infimum over extensions and dividing by two gives the stated bound.

## Reproduction

Copy the contents of `lean/` into the corresponding directory of the catalogue at commit `36fb580be8e2d1f941e799bd0fb7614e5e044b97`. From the catalogue root, run

```sh
python3 scripts/verify_proof.py --check-lock
python3 scripts/verify_proof.py --verify quantum-squashed-entanglement-faithfulness
```

[Catalogue proposition](https://github.com/gokhanmergen/information-theory-problems/blob/36fb580be8e2d1f941e799bd0fb7614e5e044b97/lean/InfoTheory/Problems/QuantumSquashedEntanglementFaithfulness.lean)

## References

Li and Winter, *Relative entropy and squashed entanglement*, Theorem 2. [Paper](https://arxiv.org/abs/1210.3181)

Sutter, Tomamichel and Harrow, *Strengthened monotonicity of relative entropy via pinched Petz recovery map*. [Paper](https://arxiv.org/abs/1507.00303)

Berta and Tomamichel, *Entanglement monogamy via multivariate trace inequalities*, Theorem 5. [Paper](https://arxiv.org/abs/2304.14878)

Zhi Li, *On Optimal Quantum Data Hiding and Maximal Separable Ball*, Lemma 4.3, Proposition 4.7 and Appendix A. [Paper](https://arxiv.org/abs/2608.06308)

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

## License and citation

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.

Proof archive: https://doi.org/10.5281/zenodo.24618305
