import OMAStatements.S_oeis_a272332
import Mathlib

/-!
Reduction of oeis-a272332: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a272332_R1

open OMA.S_oeis_a272332

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → (∃ k m : ℕ, m ∈ ({1, 79, 591, 599, 1752, 1839, 10264} : Finset ℕ) ∧
      n = 16 ^ k * m)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → (∃ k m : ℕ, m ∈ ({1, 79, 591, 599, 1752, 1839, 10264} : Finset ℕ) ∧
      n = 16 ^ k * m)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272332.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a272332_R1
