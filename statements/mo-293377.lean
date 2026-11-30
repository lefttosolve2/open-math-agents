import Mathlib

/-!
# The cost identity for a backward martingale map

https://mathoverflow.net/questions/293377
The answer at https://mathoverflow.net/a/300145 reduces the objective for
a one-step square-integrable martingale to a difference of mixed moments.
The moments below are written as integrals against the two marginal laws.
-/

namespace OMA.S_mo_293377

open MeasureTheory

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ × ℝ} (hY : Measurable Y) {T : ℝ × ℝ → ℝ × ℝ} (hT : Measurable T)
    (hY₁ : MemLp (fun ω => (Y ω).1) 2 μ)
    (hY₂ : MemLp (fun ω => (Y ω).2) 2 μ)
    (h₁ : μ[(fun ω => (Y ω).1) | (inferInstance : MeasurableSpace (ℝ × ℝ)).comap (T ∘ Y)]
      =ᵐ[μ] fun ω => (T (Y ω)).1)
    (h₂ : μ[(fun ω => (Y ω).2) | (inferInstance : MeasurableSpace (ℝ × ℝ)).comap (T ∘ Y)]
      =ᵐ[μ] fun ω => (T (Y ω)).2),
    (∫ ω, ((T (Y ω)).1 - (Y ω).1) * ((T (Y ω)).2 - (Y ω).2) ∂μ) =
      (∫ y : ℝ × ℝ, y.1 * y.2 ∂Measure.map Y μ) -
        (∫ x : ℝ × ℝ, x.1 * x.2 ∂Measure.map (T ∘ Y) μ) := by
  sorry

end OMA.S_mo_293377
