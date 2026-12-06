import OMAStatements.S_mo_307957

-- Reduction mo-307957.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_307957_R1

open OMA.S_mo_307957

def H1 : Prop := ∀ [MeasurableSpace Space] (μ : Measure Space) [IsProbabilityMeasure μ], (∀ r : G, MeasurePreserving (right r) μ μ) →
      (∀ (m : ℤ) (f : ModularForm 𝒮ℒ m), AEStronglyMeasurable (lift m f) μ) →
      HaarNormCoordinates μ →
      (∀ f : ModularForm 𝒮ℒ 0, (∫ q, lift 0 f q ∂μ) = f UpperHalfPlane.I)

def H2 : Prop := ∀ [MeasurableSpace Space] (μ : Measure Space) [IsProbabilityMeasure μ], (∀ (m : ℤ), m ≠ 0 → ∀ f : ModularForm 𝒮ℒ m,
        Integrable (lift m f) μ → (∫ q, lift m f q ∂μ) = 0)

def H3 : Prop := ∀ [MeasurableSpace Space] (μ : Measure Space) [IsProbabilityMeasure μ], (∀ (k : ℕ), 0 < k → ∀ f : ModularForm 𝒮ℒ (2 * (k : ℤ)),
        Integrable (lift (2 * (k : ℤ)) f) μ ↔ IsZeroAtImInfty f)

def H4 : Prop := ∀ [MeasurableSpace Space] (μ : Measure Space) [IsProbabilityMeasure μ], (∀ (k : ℕ) (f : ModularForm 𝒮ℒ (2 * (k : ℤ))) (z : ℍ) (u : ℂ) (hu : ‖u‖ = 1),
        ‖liftOnGroup (2 * (k : ℤ)) f (z.toSL2R * rot u hu)‖ = ‖f z‖ * z.im ^ k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_307957.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_307957_R1
