import OMAStatements.S_oeis_a271510
import Mathlib

/-!
Reduction of oeis-a271510: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a271510_R1

open OMA.S_oeis_a271510

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 7, 23, 71, 77, 105, 191, 215, 311, 335, 2903} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({6, 15, 47, 138} : Finset ℕ) ∧ n = 4 ^ k * m))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 7, 23, 71, 77, 105, 191, 215, 311, 335, 2903} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({6, 15, 47, 138} : Finset ℕ) ∧ n = 4 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271510.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a271510_R1
