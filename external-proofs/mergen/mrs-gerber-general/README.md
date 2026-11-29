# A counterexample to convexity of minimum sum entropy on the ternary cyclic group

Leonard MacEachern

Adding two independent draws from (2/3, 1/6, 1/6) modulo three gives (1/2, 1/4, 1/4). This pair supplies one endpoint of a strict Jensen violation at weight 10⁻⁶ for minimum sum entropy with both laws optimized. The violation holds with exact input entropies and with entropy lower bounds.

The catalogue’s counterexample modulo 6 uses subgroups of orders 2 and 3 and leaves the odd-prime case open. Our counterexample modulo 3 settles the smallest odd prime and disproves the assertion that convexity holds for every odd prime. The individual cases for primes p ≥ 5 remain open in the catalogue. [Catalogue discussion](https://github.com/gokhanmergen/information-theory-problems/blob/e10f9ee4985e9f655d01ab2ebb50f43495ca91d7/problems/mrs-gerber-general.md)

Jog and Anantharam proposed separate convexity for every finite abelian group. Goldin and Burshtein reported numerical evidence of ternary nonconcavity for the equivalent entropy-deficit optimization and derived its near-uniform spectral bound. The proof below gives a finite ternary witness and its Lean formalization. [Jog and Anantharam, equation (3) and Conjecture 1](https://arxiv.org/pdf/1207.6355v1#page=3) · [Goldin and Burshtein, 2015, §III](https://arxiv.org/abs/1502.02925v1) · [Goldin and Burshtein, 2018, equation (13) and Figure 7](https://doi.org/10.1109/TIT.2018.2865742)

## Proof

Write F(u,v) for the minimum entropy of the sum of two independent ternary inputs under the chosen entropy constraints. In bits, set L = log₂ 3, v = L − 1/3 and λ = 1/1,000,000. The law (2/3, 1/6, 1/6) has entropy v. Its convolution square is (1/2, 1/4, 1/4), of entropy 3/2. A uniform input at the other endpoint has uniform output.

Every ternary law of entropy at least v has collision probability at most 1/2. This follows by bounding the entropy on the collision-probability boundary by quadratic interpolation of x log x and also follows from Harremoës and Topsøe’s sharp entropy bound. The ternary convolution formula then bounds the squared deviation from uniform after convolution by one quarter of the first input's squared deviation. When the first input has entropy at least L − λ/3, each of its probabilities satisfies |3pᵢ−1| ≤ 0.003. Local quadratic estimates for relative entropy give F(L−λ/3,v) ≥ L−cλ/3, with c = 1003/(4·997). [Harremoës and Topsøe, Theorem 2.5(i)](https://doi.org/10.1109/18.959272)

The endpoint distributions give λF(v,v)+(1−λ)F(L,v) ≤ L−(λ/2)log₂(9/8). This is strictly smaller than L−cλ/3, by the integer inequality 9⁵³ > 2⁹·8⁵³. Thus the chord joining the two endpoints lies below the interior value.

## Verification

Place the included Lean files at their given paths in the [catalogue checkout](https://github.com/gokhanmergen/information-theory-problems/tree/36fb580be8e2d1f941e799bd0fb7614e5e044b97). From the checkout root run

    python3 scripts/verify_proof.py --check-lock
    python3 scripts/verify_proof.py --verify mrs-gerber-general

[Catalogue statement](https://github.com/gokhanmergen/information-theory-problems/blob/36fb580be8e2d1f941e799bd0fb7614e5e044b97/lean/InfoTheory/Problems/MrsGerberGeneral.lean) · [Recorded output](VERIFICATION.txt)

## Related results

Gu and Polyanskiy proved nonconcavity of the entropy-deficit curve with a fixed Potts channel. Their ternary channel at parameter 1/2 has additive noise (2/3, 1/6, 1/6). The finite Jensen bound above applies to the optimization over both ternary input laws. [Gu and Polyanskiy, Propositions 18 and 26(ii)](https://doi.org/10.1007/s00220-023-04851-1)

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

## License and citation

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.

Proof archive: https://doi.org/10.5281/zenodo.24618281
