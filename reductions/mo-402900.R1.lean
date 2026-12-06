import OMAStatements.S_mo_402900

-- Reduction mo-402900.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_402900_R1

open OMA.S_mo_402900

def H1 : Prop := ∀ m : ℕ, 7 ≤ m → (∀ s ∈ offsets, Nat.Prime (m + s)) →
      m % 2 = 0

def H2 : Prop := ∀ m : ℕ, m % 3 = 1

def H3 : Prop := ∀ m : ℕ, m % 5 = 3

def H4 : Prop := ∀ m : ℕ, m % 7 = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_402900.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_402900_R1
