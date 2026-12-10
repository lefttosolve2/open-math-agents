import Mathlib

namespace OMA.S_mo_410498

/-- Fatou's Lemma: for any sequence of measurable functions `f : ℕ → α → ENNReal`,
`∫⁻ a, liminf (f · a) ∂μ ≤ liminf (∫⁻ a, f · a ∂μ)`. -/
theorem main :
    ∀ {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : ℕ → α → ENNReal),
      (∀ n, Measurable (f n)) →
        ∫⁻ a, Filter.liminf (fun n => f n a) Filter.atTop ∂μ ≤
          Filter.liminf (fun n => ∫⁻ a, f n a ∂μ) Filter.atTop := by
  sorry

end OMA.S_mo_410498
