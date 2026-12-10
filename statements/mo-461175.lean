import Mathlib

namespace OMA.S_mo_461175

/-- Lebesgue Dominated Convergence Theorem: if a sequence of `AEStronglyMeasurable` functions
`F : ℕ → α → E` is dominated a.e. by an integrable real-valued function `bound` and converges
a.e. to `f`, then `∫ a, F n a ∂μ → ∫ a, f a ∂μ`. -/
theorem main :
    ∀ {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (μ : MeasureTheory.Measure α) (F : ℕ → α → E) (f : α → E) (bound : α → ℝ),
      (∀ n, MeasureTheory.AEStronglyMeasurable (F n) μ) →
      MeasureTheory.Integrable bound μ →
      (∀ n, ∀ᵐ a ∂μ, ‖F n a‖ ≤ bound a) →
      (∀ᵐ a ∂μ, Filter.Tendsto (fun n => F n a) Filter.atTop (nhds (f a))) →
      Filter.Tendsto (fun n => ∫ a, F n a ∂μ) Filter.atTop (nhds (∫ a, f a ∂μ)) := by
  sorry

end OMA.S_mo_461175
