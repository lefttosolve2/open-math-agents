import OMAStatements.S_mo_250892

-- Reduction mo-250892.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_250892_R1

open OMA.S_mo_250892

def H1 : Prop := Q * Q.transpose = 1

def H2 : Prop := Q * A * Q.transpose = A

def H3 : Prop := Q.trace = 0

def H4 : Prop := A + A = D ∧ (4 + 4 + 1 + 1 : ℝ) < 8 + 6

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_250892.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_250892_R1
