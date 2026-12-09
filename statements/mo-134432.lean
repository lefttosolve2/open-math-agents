import Mathlib

open MeasureTheory

theorem main {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Set (Lp ℝ 1 μ))
    (hD : IsCompact (toWeakSpace ℝ (Lp ℝ 1 μ) '' D)) : Bornology.IsBounded D := by
  sorry