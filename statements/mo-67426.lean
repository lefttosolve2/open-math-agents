import Mathlib

namespace OMA.S_mo_67426

/-- Tonelli's Theorem: for an a.e.-measurable nonnegative function `f : α × β → ENNReal`
and an `SFinite` measure `ν`, the product Lebesgue integral equals the iterated integral. -/
theorem main :
    ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β) [MeasureTheory.SFinite ν]
      (f : α × β → ENNReal), AEMeasurable f (μ.prod ν) →
      ∫⁻ z : α × β, f z ∂μ.prod ν = ∫⁻ x : α, ∫⁻ y : β, f (x, y) ∂ν ∂μ := by
  sorry

end OMA.S_mo_67426
