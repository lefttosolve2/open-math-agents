import Mathlib

/-! Source: https://mathoverflow.net/questions/303603 -/

namespace OMA.S_mo_303603

open MeasureTheory
open scoped BoundedContinuousFunction

noncomputable def productDistance {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  sSup {r | ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧
    r = ∫ z : X × X, f z.1 - f z.2 ∂μ.prod ν}

/-- The product-expectation supremum over differences of bounded continuous unit-ball functions is a finite metric on Borel probability measures. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] (μ ν σ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ],
    (0 ≤ productDistance μ ν ∧ productDistance μ ν ≤ 2) ∧
    (productDistance μ ν = 0 ↔ μ = ν) ∧
    productDistance μ ν = productDistance ν μ ∧
    productDistance μ σ ≤ productDistance μ ν + productDistance ν σ := by sorry

end OMA.S_mo_303603
