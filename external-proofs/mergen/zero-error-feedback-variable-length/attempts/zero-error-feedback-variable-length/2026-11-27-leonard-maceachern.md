---
problem: zero-error-feedback-variable-length
date: 2026-11-27
attempter: leonard-maceachern
type: full-solution-claim
status: unverified
---

## Summary

**[proved]** Let $W$ be a known finite discrete memoryless channel with Shannon capacity $C>0$ in bits per channel use and noiseless causal output feedback. Suppose $W(y_*\mid x_+)=p>0$ and $W(y_*\mid x_0)=0$ for some inputs $x_+,x_0$ and output $y_*$. For every $M\ge 2$, there is a deterministic code for $M$ equiprobable messages with a decoder stopping time $\tau$ based only on the received symbols and
$\mathbb E[\tau]\le (\log_2 M+B)/C+4/p$.
Here $B$ is a finite nonnegative upper bound in bits on the one-use information density on the joint support of a capacity-achieving input and its channel output. The expectation includes all data and confirmation uses. Each reachable stopping transcript decodes correctly.

## Approach

Draw independent columns for the encoder from a capacity-achieving input law. The decoder accumulates a likelihood ratio for each message. The logarithm for the transmitted message increases by $C$ bits on average per data use. The overshoot at the first crossing of $\log_2 M$ is at most $B$. For each other message the likelihood ratio is a nonnegative martingale starting at one, so its chance of crossing $M$ is at most $1/M$.

The decoder tests candidates in a fixed order and tests each at most once. Confirmation uses the two distinguished channel inputs in opposite orders according to whether the candidate is correct. The position of the first occurrence of the designated output identifies the answer without error. Each confirmation costs at most $2/p$ channel uses in expectation. There is at most one true candidate to confirm. The expected number of false candidates is at most $(M-1)/M$, which gives the additive confirmation cost $4/p$. A finite-horizon averaging argument and compactness give a single deterministic codebook satisfying the length bound for every truncation. Monotone convergence gives the stated mean stopping time.

## Verification

The entry point is [the Lean proof](../../lean/InfoTheory/Solutions/ZeroErrorFeedbackVariableLength.lean), declaration `InfoTheory.Solutions.ZeroErrorFeedbackVariableLength.proof`. Run `python3 scripts/verify_proof.py --verify zero-error-feedback-variable-length` from the catalogue root.

## Relation to prior work

Polyanskiy, Poor and Verdú analyze likelihood-threshold coding at positive error in Theorem 3, zero-error variable-length feedback (VLF) for the binary erasure channel in Theorem 8, and impossibility under identical output supports in Theorem 9. Their general constant-overhead result in Theorems 10–11 uses variable-length feedback with termination (VLFT), which allows a forward termination signal and message-dependent stopping. [Polyanskiy, Poor and Verdú (2011), author manuscript](https://www.mit.edu/~6.454/papers/vbf_journal.pdf)

Kovačević, Wang and Tan characterize first-order zero-error VLF capacity in Theorem 2, including the single-state specialization to the same unequal-support condition. Guo and Kostina give asymptotic zero-error streaming achievability with common randomness and block confirmation in Theorem 3, Section VIII and Appendix J. [Kovačević, Wang and Tan (2019), arXiv v3](https://arxiv.org/abs/1712.07756v3) · [Guo and Kostina (2023), arXiv v4](https://arxiv.org/abs/2202.05770v4)

Yavas and Tan's second-order achievability theorem assumes a fixed positive target error and finite maximum pairwise output divergence. For the binary erasure channel, Devassy et al. give the exact zero-error expected length, and Yavas gives the exact expected length across the admissible error range. [Yavas and Tan (2025), arXiv v2, Theorem 2](https://arxiv.org/abs/2401.16726v2) · [Devassy et al. (2016), arXiv v1, Corollary 6](https://arxiv.org/abs/1607.06837v1) · [Yavas (2026), arXiv v1, Theorem 3](https://arxiv.org/abs/2609.11368v1)

Vitali's Zenodo preprint states a constant-overhead claim for universal coding with one-bit stop/continue feedback in Theorem 4.2. Its channel hypothesis is positive fixed-length zero-error capacity as defined in Section 3. The unequal-support hypothesis here also includes channels with zero fixed-length zero-error capacity, such as the binary Z-channel with a nontrivial crossover probability. [Vitali (2025), Theorem 4.2](https://doi.org/10.5281/zenodo.16939643)

Contact: Leonard MacEachern · Department of Electronics, Carleton University, Ottawa, Canada · [Leonard.Maceachern@carleton.ca](mailto:Leonard.Maceachern@carleton.ca) · [@DrMacEachern](https://x.com/DrMacEachern) · ORCID <https://orcid.org/0009-0006-4396-520X>

Proof archive: https://doi.org/10.5281/zenodo.24618303

Original Lean source files (.lean) in this contribution are licensed under the MIT License. The accompanying original proof notes, README, and other original documentation are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). Copyright 2026 Leonard MacEachern. External dependencies and cited works retain their respective terms.
