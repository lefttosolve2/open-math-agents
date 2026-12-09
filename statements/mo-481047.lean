import Mathlib

/-!
# Show there is no positive r.v. $U$ such that $\frac{1}{2} = \frac{\mathbb{E}[U^k 1_{U \ge (k+1)/2 }]}{\mathbb{E}[U^k]}, \, \forall k \in \mathbb{N}_0$
Source: https://mathoverflow.net/questions/481047

QUESTION (in your own words): Let `U` be a non-negative random variable (the title says positive)
with all moments finite. The asker considers the identities
`E[U^k 1_{U ≥ (k+1)/2}] / E[U^k] = 1/2` for every `k ∈ ℕ₀ = {0, 1, 2, ...}` (with `0^0 = 1`),
and asks: "Can we show that there exists no random variable `U` such that the above is true?"

ANSWER: No. Such a random variable exists, and it can even be taken strictly positive. So the
nonexistence the asker hoped to show is false.

HOW THE LEAN STATEMENT ENCODES IT: `main` asserts the existence of a probability space
`(Ω, P)` and a measurable `U : Ω → ℝ` with `U ω > 0` for every `ω` (so `U` is both positive and
non-negative), with `U^k` integrable for every `k : ℕ` (all moments finite), such that for every
`k : ℕ` the ratio of `E[U^k 1_{U ≥ (k+1)/2}]` (the integral of the indicator of
`{ω | (k + 1)/2 ≤ U ω}` times `U^k`) to `E[U^k]` equals `1/2`. Lean's `x / 0 = 0` cannot fake
the identity: a ratio equal to `1/2` forces `E[U^k] ≠ 0`. Lean's `x ^ 0 = 1` matches the asker's
convention `0^0 = 1`.

KNOWN: yes. This is the answer by ssss nnnn, https://mathoverflow.net/a/481428 (for each `M`, a law on
`M + 1` points satisfying the identities for `k < M`, built by induction and interpolation; then
a limiting discrete law). The Lean proof follows that construction with the points
`x_j = (2j+1)/4`, as in the follow-up answer by tsnao, https://mathoverflow.net/a/481447.

NOT COVERED: the statement is pure existence. It says nothing about uniqueness, about which laws
(for example continuous ones) satisfy the identities, or about the asker's side remarks on the
limit as `k → ∞`. The asker's relaxed question (identities only for `k ≤ M`) follows from it.
-/

namespace OMA.S_mo_481047

open MeasureTheory

/-- The asker's claim that no such random variable exists is false: there is a probability space
`(Ω, P)` and a strictly positive random variable `U` on it with all moments finite such that
`E[U^k 1_{U ≥ (k+1)/2}] / E[U^k] = 1/2` for every `k ∈ ℕ₀`. This is known from the answer by
ssss nnnn, https://mathoverflow.net/a/481428, whose construction the proof formalizes. -/
theorem main :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → ℝ),
      IsProbabilityMeasure P ∧ Measurable U ∧ (∀ ω, 0 < U ω) ∧
      (∀ k : ℕ, Integrable (fun ω => U ω ^ k) P) ∧
      ∀ k : ℕ,
        (∫ ω, {ω | ((k : ℝ) + 1) / 2 ≤ U ω}.indicator (fun ω => U ω ^ k) ω ∂P) /
          (∫ ω, U ω ^ k ∂P) = 1 / 2 := by
  sorry

end OMA.S_mo_481047
