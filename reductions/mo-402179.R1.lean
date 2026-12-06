import OMAStatements.S_mo_402179

-- Reduction mo-402179.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_402179_R1

open OMA.S_mo_402179

def H1 : Prop := Module.finrank (K f) L = 3

def H2 : Prop := Module.finrank (K g) L = 3

def H3 : Prop := Algebra.IsSeparable (K f) L

def H4 : Prop := Algebra.IsSeparable (K g) L ∧ K f ⊔ K g = ⊤ ∧ ∀ (E : Type*) [Field E] [Algebra L E] [FiniteDimensional L E],
      ¬ (IsGalois (K f) E ∧ IsGalois (K g) E)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_402179.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_402179_R1
