import OMAStatements.S_mo_291080

-- Reduction mo-291080.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_291080_R1

open OMA.S_mo_291080

def H1 : Prop := r 2 = 1

def H2 : Prop := r 3 = 2

def H3 : Prop := r 6 = 5

def H4 : Prop := Nat.Coprime 2 3 ∧ r (2*3) ≠ r 2 * r 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_291080.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_291080_R1
