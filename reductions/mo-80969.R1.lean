import OMAStatements.S_mo_80969

-- Reduction mo-80969.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_80969_R1

open OMA.S_mo_80969

def H1 : Prop := (∀ d : ℕ, ∃ e : Representation ℂ D (Fin d → ℂ) ≃ Representation ℂ Q (Fin d → ℂ),
      (∀ ρ g, (e ρ).character (elementEquiv g) = ρ.character g) ∧
      (∀ ρ, Representation.IsIrreducible (e ρ) ↔ Representation.IsIrreducible ρ))

def H2 : Prop := (∀ g : D, quaternionChar (elementEquiv g) = reflectionChar g)

def H3 : Prop := permChar D reflectionChar

def H4 : Prop := ¬ permChar Q quaternionChar

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_80969.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_80969_R1
