import Mathlib

namespace OMA.S_mo_32149

/-- Fatou's Lemma: for a sequence of measurable functions `f : ℕ → α → ENNReal` on a measure
space `(α, μ)`, the integral of `liminf f_n` is at most `liminf` of the integrals of `f_n`. -/
theorem main :
    ∀ {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : ℕ → α → ENNReal),
      (∀ n : ℕ, Measurable (f n)) →
      ∫⁻ a : α, Filter.liminf (fun n => f n a) Filter.atTop ∂μ ≤
        Filter.liminf (fun n => ∫⁻ a : α, f n a ∂μ) Filter.atTop := by
  sorry

end OMA.S_mo_32149
