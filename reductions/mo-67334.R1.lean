import OMAStatements.S_mo_67334

-- Reduction mo-67334.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_67334_R1

open OMA.S_mo_67334

def H1 : Prop := (∀ b ∈ ({{1, 2, 3, 4, 5}, {1, 2, 6, 7, 8}, {1, 3, 4, 5, 8}, {3, 4, 5, 6, 7}} :
        Finset (Finset ℕ)), b.card = 5 ∧ b ⊆ V)

def H2 : Prop := CoversPairs {{1, 2, 3, 4, 5}, {1, 2, 6, 7, 8}, {1, 3, 4, 5, 8}, {3, 4, 5, 6, 7}}

def H3 : Prop := (∀ F : Finset (Finset ℕ), (∀ b ∈ F, b.card = 5 ∧ b ⊆ V) → CoversPairs F → 4 ≤ F.card)

def H4 : Prop := CoversPairs {{2, 3, 4, 5}, {1, 2, 6, 7, 8}, {1, 3, 4, 5, 8}, {3, 4, 5, 6, 7}}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_67334.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_67334_R1
