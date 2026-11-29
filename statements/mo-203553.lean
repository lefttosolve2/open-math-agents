import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_203553

/-- A regular conditional kernel acting on the first coordinate gives a jointly
measurable version of the conditional expectation onto the product σ-field. -/
theorem main :
    ∀ (X Y : Type) [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (f : X × Y → ℝ), Measurable f → Integrable f (μ.prod ν) →
    ∀ (m₀ : MeasurableSpace X), m₀ ≤ mX →
    letI : MeasurableSpace X := mX
    ∀ (κ : @Kernel X X m₀ mX) [IsMarkovKernel κ],
      (∀ g : X → ℝ, Integrable g μ →
        (fun x => ∫ z, g z ∂κ x) =ᵐ[μ] μ[g | m₀]) →
      let G := fun xy : X × Y => ∫ z, f (z, xy.2) ∂κ xy.1
      @Measurable (X × Y) ℝ (m₀.prod mY) _ G ∧
        G =ᵐ[μ.prod ν] (μ.prod ν)[f | m₀.prod mY] := by
  sorry

end OMA.S_mo_203553
