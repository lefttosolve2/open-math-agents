import OMAStatements.S_mo_424892

-- Reduction mo-424892.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_424892_R1

open OMA.S_mo_424892

def H1 : Prop := ∀ b : ℂ, (∀ X Z w, fiber 0 b X Z w ↔ (X = 0 ∧ w^2 = Z+b) ∨ (Z = 0 ∧ w^2 = X+b))

def H2 : Prop := ∀ b : ℂ, (∀ s v : ℂ, s ≠ 0 → ((2*s*v)^2 = s+b ↔ v^2 = (s+b)/(4*s^2)))

def H3 : Prop := ∀ b : ℂ, ∀ t : ℂ, t ≠ 0 →
    (∀ x y : ℂ, x ≠ 0 → (fiber t b (t*x) (t/x) (x*y) ↔ y^2 = t/x^3 + b/x^2 + t/x))

def H4 : Prop := ∀ b : ℂ, (∀ X Z w, fiber t b X Z w → ∃ x y : ℂ, x ≠ 0 ∧ X = t*x ∧ Z = t/x ∧ w = x*y) ∧ (∀ x y : ℂ, x ≠ 0 → (y^2 = t/x^3 + b/x^2 + t/x ↔ (model t b).toAffine.Equation (t/x) (t*y))) ∧ ((model t b).IsElliptic ↔ b^2 ≠ 4*t^2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_424892.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_424892_R1
