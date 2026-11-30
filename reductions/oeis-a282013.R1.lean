import OMAStatements.S_oeis_a282013
import Mathlib

/-!
Reduction of oeis-a282013: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a282013_R1

open OMA.S_oeis_a282013

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n = 0 ∨
      (∃ k m : ℕ, m ∈ ({5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039} : Finset ℕ) ∧ n = 16 ^ k * m))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n = 0 ∨
      (∃ k m : ℕ, m ∈ ({5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039} : Finset ℕ) ∧ n = 16 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282013.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a282013_R1
