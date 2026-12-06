import OMAStatements.S_mo_391329

-- Reduction mo-391329.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_391329_R1

open OMA.S_mo_391329

def H1 : Prop := ∀ f : ℤ → ℂ, Summable (fun j => ‖f j‖) →
    (∀ θ, transform f θ = evenPart f θ + oddPart f θ)

def H2 : Prop := ∀ f : ℤ → ℂ, Function.Periodic (transform f) (4 * Real.pi)

def H3 : Prop := ∀ f : ℤ → ℂ, Function.Periodic (evenPart f) (2 * Real.pi)

def H4 : Prop := ∀ f : ℤ → ℂ, (∀ θ, oddPart f (θ + 2 * Real.pi) = -oddPart f θ) ∧ (∀ m : ℤ, ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in 0..(4 * Real.pi), phase ((m : ℝ) / 2 * θ) * transform f θ) = f m)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_391329.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_391329_R1
