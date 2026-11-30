import Mathlib

/-!
# A tail bound for the RKHS norm of the noisy Gaussian posterior mean

https://mathoverflow.net/questions/218535
The posterior mean minimizes the penalized least-squares objective
from the question. The continuous linear maps are evaluations at the
observed sites. The observation variances v are the diagonal kernel
values plus the positive noise variance τ. The bound allows correlated
Gaussian observations and is explicit in their marginal variances.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_218535

noncomputable def objective {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n : ℕ} (τ : ℝ) (ev : Fin n → H →L[ℝ] ℝ) (y : Fin n → ℝ) (u : H) : ℝ :=
  τ * ‖u‖ ^ 2 + ∑ i, (y i - ev i u) ^ 2

theorem main : ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (τ : ℝ) (ev : Fin n → H →L[ℝ] ℝ)
    (Y : Fin n → Ω → ℝ) (v : Fin n → ℝ≥0) (m : Ω → H) (t : ℝ),
    0 < τ → 0 < t → (∀ i, HasLaw (Y i) (gaussianReal 0 (v i)) P) →
    AEMeasurable m P →
    (∀ᵐ ω ∂P, ∀ u, objective τ ev (fun i => Y i ω) (m ω) ≤
      objective τ ev (fun i => Y i ω) u) →
    P {ω | t ≤ ‖m ω‖} ≤ (∑ i, (v i : ℝ≥0∞)) / ENNReal.ofReal (τ * t ^ 2) := by
  sorry

end OMA.S_mo_218535
