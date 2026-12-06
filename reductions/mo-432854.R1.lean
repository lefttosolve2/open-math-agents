import OMAStatements.S_mo_432854

-- Reduction mo-432854.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_432854_R1

open OMA.S_mo_432854

def H1 : Prop := Function.Injective plane

def H2 : Prop := Function.Injective line

def H3 : Prop := ∀ a b, plane a = line b → a = 0

def H4 : Prop := b = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_432854.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_432854_R1
