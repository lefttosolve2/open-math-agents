import Mathlib

namespace OMA.S_mo_296312

/-- Monotone Convergence Theorem: for a monotone sequence of measurable functions
`f : ℕ → α → ENNReal`, `∫⁻ a, ⨆ n, f n a ∂μ = ⨆ n, ∫⁻ a, f n a ∂μ`. -/
theorem main :
    ∀ {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : ℕ → α → ENNReal),
      (∀ n, Measurable (f n)) → Monotone f →
        ∫⁻ a, ⨆ n, f n a ∂μ = ⨆ n, ∫⁻ a, f n a ∂μ := by
  sorry

end OMA.S_mo_296312
