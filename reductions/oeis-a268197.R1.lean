import OMAStatements.S_oeis_a268197
import Mathlib

/-!
Reduction of oeis-a268197: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a268197_R1

open OMA.S_oeis_a268197

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268197.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a268197_R1
