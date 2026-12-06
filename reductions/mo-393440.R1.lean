import OMAStatements.S_mo_393440

-- Reduction mo-393440.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_393440_R1

open OMA.S_mo_393440

def H1 : Prop := (best 1 1 = 2 ∧ best 1 2 = 2 ∧ best 1 3 = 2 ∧ best 1 4 = 2)

def H2 : Prop := (best 2 2 = 4 ∧ best 2 3 = 4 ∧ best 2 4 = 4)

def H3 : Prop := (best 3 3 = 7 ∧ best 3 4 = 8)

def H4 : Prop := best 4 4 = 11

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_393440.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_393440_R1
