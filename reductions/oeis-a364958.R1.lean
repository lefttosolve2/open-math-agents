import OMAStatements.S_oeis_a364958
import Mathlib

/-!
Reduction of oeis-a364958: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a364958_R1

open OMA.S_oeis_a364958

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → a n = n → ∃ k ∈ ({1, 2, 8, 91} : Finset ℕ), ∃ m : ℕ, n = k * 3 ^ m

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → a n = n → ∃ k ∈ ({1, 2, 8, 91} : Finset ℕ), ∃ m : ℕ, n = k * 3 ^ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364958.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a364958_R1
