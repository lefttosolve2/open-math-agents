import OMAStatements.S_mo_448967

-- Reduction mo-448967.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_448967_R1

open OMA.S_mo_448967

def H1 : Prop := (∀ k : ℕ, k ≤ 4 → (P 2 k).card = k + 1)

def H2 : Prop := (P 3 1).card = 6

def H3 : Prop := (P 3 2).card = 19

def H4 : Prop := (P 3 3).card = 37 ∧ (P 3 4).card = 61 ∧ (P 4 1).card = 24 ∧ (P 4 2).card = 201

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_448967.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_448967_R1
