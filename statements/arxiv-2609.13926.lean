import Mathlib

/-!
# Can one regularizer reproduce posterior means at two noise levels?

Source: https://arxiv.org/abs/2609.13926
Author: Kang Liu.

Claim (Theorem 2 of the paper, "No common regularizer at two variances", the main result announced in the abstract):
let `μ` be a probability measure on `ℝ^d` with compact support which is not a point mass, and for a noise variance
`t > 0` let `D_t` be the posterior mean (Gaussian denoiser) `D_t(y) = ∫ x exp(-‖x-y‖²/(2t)) dμ / ∫ exp(-‖x-y‖²/(2t)) dμ`.
Then for all `0 < s < t` there is no proper lower semicontinuous `R : ℝ^d → ℝ ∪ {+∞}` such that
`D_s(y) ∈ Prox_{sR}(y)` and `D_t(y) ∈ Prox_{tR}(y)` for every `y`, where
`Prox_{uR}(y)` is the set of global minimizers of `x ↦ R x + ‖x - y‖² / (2u)`.

Conventions: `R` takes values in `EReal` with `R x ≠ ⊥` (so it is `ℝ ∪ {+∞}`-valued); proper means finite somewhere;
"compact support" is `∃ K compact, μ Kᶜ = 0`.
-/

namespace OMA.S_arxiv_2609_13926

open MeasureTheory

/-- The posterior mean `D_t(y)` of `X ~ μ` given `Y = X + √t Z`, `Z` standard Gaussian. -/
noncomputable def posteriorMean {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂μ)⁻¹ •
    ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) • x ∂μ

/-- `z ∈ Prox_{uR}(y)`: `z` is a global minimizer of `x ↦ R x + ‖x - y‖² / (2u)`. -/
def IsProx {d : ℕ} (R : EuclideanSpace ℝ (Fin d) → EReal) (u : ℝ) (y z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x, R z + ((‖z - y‖ ^ 2 / (2 * u) : ℝ) : EReal) ≤ R x + ((‖x - y‖ ^ 2 / (2 * u) : ℝ) : EReal)

/-- Theorem 2 (Liu): no common regularizer reproduces the posterior mean at two distinct positive variances. -/
theorem main : ∀ (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (_ : ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ μ Kᶜ = 0)
    (_ : ∀ a, μ ≠ Measure.dirac a) (s t : ℝ) (_ : 0 < s) (_ : s < t),
    ¬ ∃ R : EuclideanSpace ℝ (Fin d) → EReal, (∀ x, R x ≠ ⊥) ∧ (∃ x, R x ≠ ⊤) ∧ LowerSemicontinuous R ∧
      (∀ y, IsProx R s y (posteriorMean μ s y)) ∧ (∀ y, IsProx R t y (posteriorMean μ t y)) := by
  sorry

end OMA.S_arxiv_2609_13926
