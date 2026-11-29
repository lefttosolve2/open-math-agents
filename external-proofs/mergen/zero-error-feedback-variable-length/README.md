# Zero-error feedback codes with bounded expected overhead

Leonard MacEachern

Let $W$ be a known finite discrete memoryless channel with Shannon capacity $C>0$ in bits per channel use and noiseless causal output feedback. Suppose $W(y_*\mid x_+)=p>0$ and $W(y_*\mid x_0)=0$ for some inputs $x_+,x_0$ and output $y_*$. For every $M\ge 2$, there is a deterministic code for $M$ equiprobable messages with a decoder stopping time $\tau$ based only on the received symbols and
$\mathbb E[\tau]\le (\log_2 M+B)/C+4/p$.
Here $B$ is a finite nonnegative upper bound in bits on the one-use information density on the joint support of a capacity-achieving input and its channel output. The expectation includes all data and confirmation uses. Each reachable stopping transcript decodes correctly.

## Proof

Draw independent columns for the encoder from a capacity-achieving input law. The decoder accumulates a likelihood ratio for each message. The logarithm for the transmitted message increases by $C$ bits on average per data use. The overshoot at the first crossing of $\log_2 M$ is at most $B$. Applying the drift identity at the first crossing truncated at a deterministic horizon and then increasing that horizon bounds the expected number of data uses by $(\log_2 M+B)/C$. For each other message the likelihood ratio on the data stream before rejection is a nonnegative martingale starting at one, so its chance of crossing $M$ is at most $1/M$.

Let Q be the capacity-achieving input law and let P be its output law. During a data use the likelihood factor for an incorrect message is W(Y|X′)/P(Y), where X′ is its independent random input symbol. Given Y=y with P(y)>0, averaging over X′ gives Σₓ Q(x)W(y|x)/P(y)=1. Multiplication over data uses therefore gives the likelihood martingale. For the transmitted message the expected logarithm of the factor is the mutual information I(X;Y)=C. The decoder can omit confirmation uses from both calculations because it resumes the same data streams afterward.

Whenever an eligible likelihood ratio is at least $M$, the decoder chooses the first such candidate in a fixed order. A rejected candidate is removed, and the decoder resumes from the saved likelihood ratios. Confirmation uses the two distinguished channel inputs in opposite orders according to whether the candidate is correct. The encoder repeats the ordered pair until $y_*$ occurs, and the parity of that occurrence identifies acceptance or rejection. Each confirmation costs at most $2/p$ channel uses in expectation. There is at most one true candidate to confirm. The expected number of false candidates is at most $(M-1)/M$, which gives the additive confirmation cost $4/p$. The Lean proof combines the data and confirmation bounds in a nonnegative potential that decreases by at least one in conditional expectation per active channel use. A finite-horizon averaging argument and compactness give a single deterministic codebook satisfying the length bound for every truncation. Monotone convergence gives the stated mean stopping time.

## Reproduction

Copy the contents of `lean/` into the corresponding directory of the catalogue at commit `36fb580be8e2d1f941e799bd0fb7614e5e044b97`. From the catalogue root, run

```sh
python3 scripts/verify_proof.py --check-lock
python3 scripts/verify_proof.py --verify zero-error-feedback-variable-length
```

[Catalogue proposition](https://github.com/gokhanmergen/information-theory-problems/blob/36fb580be8e2d1f941e799bd0fb7614e5e044b97/lean/InfoTheory/Problems/ZeroErrorFeedbackVariableLength.lean)

## Relation to prior work

Polyanskiy, Poor and Verdú analyze likelihood-threshold coding at positive error in Theorem 3, zero-error variable-length feedback (VLF) for the binary erasure channel in Theorem 8, and impossibility under identical output supports in Theorem 9. Their general constant-overhead result in Theorems 10–11 uses variable-length feedback with termination (VLFT), which allows a forward termination signal and message-dependent stopping. [Polyanskiy, Poor and Verdú (2011), author manuscript](https://www.mit.edu/~6.454/papers/vbf_journal.pdf)

Kovačević, Wang and Tan characterize first-order zero-error VLF capacity in Theorem 2, including the single-state specialization to the same unequal-support condition. Guo and Kostina give asymptotic zero-error streaming achievability with common randomness and block confirmation in Theorem 3, Section VIII and Appendix J. [Kovačević, Wang and Tan (2019), arXiv v3](https://arxiv.org/abs/1712.07756v3) · [Guo and Kostina (2023), arXiv v4](https://arxiv.org/abs/2202.05770v4)

Yavas and Tan's second-order achievability theorem assumes a fixed positive target error and finite maximum pairwise output divergence. For the binary erasure channel, Devassy et al. give the exact zero-error expected length, and Yavas gives the exact expected length across the admissible error range. [Yavas and Tan (2025), arXiv v2, Theorem 2](https://arxiv.org/abs/2401.16726v2) · [Devassy et al. (2016), arXiv v1, Corollary 6](https://arxiv.org/abs/1607.06837v1) · [Yavas (2026), arXiv v1, Theorem 3](https://arxiv.org/abs/2609.11368v1)

Vitali's Zenodo preprint states a constant-overhead claim for universal coding with one-bit stop/continue feedback in Theorem 4.2. Its channel hypothesis is positive fixed-length zero-error capacity as defined in Section 3. The unequal-support hypothesis here also includes channels with zero fixed-length zero-error capacity, such as the binary Z-channel with a nontrivial crossover probability. [Vitali (2025), Theorem 4.2](https://doi.org/10.5281/zenodo.16939643)

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

## License and citation

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.

Proof archive: https://doi.org/10.5281/zenodo.24618303
