import OMAStatements.S_oeis_a282463
import Mathlib

/-!
Reduction of oeis-a282463: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a282463_R1

open OMA.S_oeis_a282463

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 1, 3, 43, 723, 1723, 3571, 3911} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({7, 23, 31, 71, 79, 143, 303, 1591} : Finset ℕ) ∧
      n = 16 ^ k * m))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 1, 3, 43, 723, 1723, 3571, 3911} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({7, 23, 31, 71, 79, 143, 303, 1591} : Finset ℕ) ∧
      n = 16 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282463.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a282463_R1
