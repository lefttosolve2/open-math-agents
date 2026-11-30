import OMAStatements.S_oeis_a273826
import Mathlib

/-!
Reduction of oeis-a273826: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a273826_R1

open OMA.S_oeis_a273826

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → (∃ k m : ℕ, m ∈ ({1, 14, 56, 91, 184, 329, 355, 1016} : Finset ℕ) ∧
      n = 16 ^ k * m)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → (∃ k m : ℕ, m ∈ ({1, 14, 56, 91, 184, 329, 355, 1016} : Finset ℕ) ∧
      n = 16 ^ k * m)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273826.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a273826_R1
