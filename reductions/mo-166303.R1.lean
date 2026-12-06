import OMAStatements.S_mo_166303

-- Reduction mo-166303.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_166303_R1

open OMA.S_mo_166303

def H1 : Prop := cov 2 2 2 = 1 / 4

def H2 : Prop := cov 3 2 2 = 8 / 16

def H3 : Prop := cov 3 2 3 = 4 / 16

def H4 : Prop := cov 3 3 2 = 4 / 16 ∧ cov 3 3 3 = 3 / 16 ∧ cov 4 2 2 = 60 / 64 ∧ cov 4 2 3 = 40 / 64 ∧ cov 4 2 4 = 18 / 64 ∧ cov 4 3 2 = 40 / 64 ∧ cov 4 3 3 = 32 / 64 ∧ cov 4 3 4 = 12 / 64 ∧ cov 4 4 2 = 18 / 64 ∧ cov 4 4 3 = 12 / 64 ∧ cov 4 4 4 = 7 / 64

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_166303.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_166303_R1
