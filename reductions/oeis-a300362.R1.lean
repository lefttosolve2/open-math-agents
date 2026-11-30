import OMAStatements.S_oeis_a300362
import Mathlib

/-!
Reduction of oeis-a300362: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a300362_R1

open OMA.S_oeis_a300362

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) ∧ n = 4 ^ k * m))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) ∧ n = 4 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300362.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a300362_R1
