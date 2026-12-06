import OMAStatements.S_mo_389573

-- Reduction mo-389573.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_389573_R1

open OMA.S_mo_389573

def H1 : Prop := ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (Z : Type*) [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
 (μ : Measure Z) (v : Z → H), ((∀ ℓ : H →L[ℂ] ℂ, Measurable (fun z => ℓ (v z))) ↔
   (∀ f : H, Measurable (fun z => inner ℂ f (v z))))

def H2 : Prop := ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (Z : Type*) [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
 (μ : Measure Z) (v : Z → H), (Continuous v → (∀ ℓ : H →L[ℂ] ℂ, Measurable (fun z => ℓ (v z))))

def H3 : Prop := ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (Z : Type*) [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
 (μ : Measure Z) (v : Z → H), ((∀ f : H, Measurable (fun z => inner ℂ f (v z))) →
   ∀ f : H, Measurable (fun z => ‖inner ℂ f (v z)‖ ^ 2))

def H4 : Prop := ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (Z : Type*) [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
 (μ : Measure Z) (v : Z → H), (∀ f : H, Integrable (fun z => (inner ℂ (v z) f) • v z) μ →
   inner ℂ f (∫ z, (inner ℂ (v z) f) • v z ∂μ) =
   ∫ z, ((‖inner ℂ f (v z)‖ ^ 2 : ℝ) : ℂ) ∂μ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_389573.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_389573_R1
