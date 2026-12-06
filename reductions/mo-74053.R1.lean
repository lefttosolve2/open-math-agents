import OMAStatements.S_mo_74053

-- Reduction mo-74053.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_74053_R1

open OMA.S_mo_74053

def H1 : Prop := (∀ x y, 0 ≤ D x y)

def H2 : Prop := (∀ x y, D x y = D y x)

def H3 : Prop := (∀ x y, D x y = 0 ↔ x = y)

def H4 : Prop := (∀ x y z, D x z ≤ D x y + D y z)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_74053.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_74053_R1
