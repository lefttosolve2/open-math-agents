import OMAStatements.S_mo_330563

-- Reduction mo-330563.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_330563_R1

open OMA.S_mo_330563

def H1 : Prop := ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), AnalyticAt ℂ f 0 →
    FiniteDimensional ℂ (milnorAlgebra ℂ _ f) →
    FiniteDimensional ℝ (milnorAlgebra ℝ _ (Complex.re ∘ f))

def H2 : Prop := ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), FiniteDimensional ℝ (milnorAlgebra ℝ _ (Complex.im ∘ f))

def H3 : Prop := ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), Module.finrank ℝ (milnorAlgebra ℝ _ (Complex.re ∘ f)) =
      (Module.finrank ℂ (milnorAlgebra ℂ _ f)) ^ 2

def H4 : Prop := ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), Module.finrank ℝ (milnorAlgebra ℝ _ (Complex.im ∘ f)) =
      (Module.finrank ℂ (milnorAlgebra ℂ _ f)) ^ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_330563.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_330563_R1
