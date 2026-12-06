import OMAStatements.S_mo_488704

-- Reduction mo-488704.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_488704_R1

open OMA.S_mo_488704

def H1 : Prop := (∀ b : ℕ, HasSol 1 b)

def H2 : Prop := (∀ b : ℕ, HasSol 2 b ↔ b % 6 ∈ ({0, 1, 2, 4, 5} : Finset ℕ))

def H3 : Prop := (∀ b : ℕ, HasSol 3 b ↔ b % 2 = 1)

def H4 : Prop := (∀ b : ℕ, HasSol 4 b ↔ b % 6 ∈ ({2, 4} : Finset ℕ)) ∧ (∀ b : ℕ, HasSol 5 b ↔ b % 30 ∈ ({5, 25} : Finset ℕ)) ∧ (∀ a b : ℕ, 6 ≤ a → ¬ HasSol a b)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_488704.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_488704_R1
