import OMAStatements.S_oeis_a273404
import Mathlib

/-!
Reduction of oeis-a273404: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a273404_R1

open OMA.S_oeis_a273404

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n = 0 ∨
      (∃ k m : ℕ, m ∈ ({8, 12, 23, 24, 47, 71, 168, 344, 632} : Finset ℕ) ∧
      n = 16 ^ k * m))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n = 0 ∨
      (∃ k m : ℕ, m ∈ ({8, 12, 23, 24, 47, 71, 168, 344, 632} : Finset ℕ) ∧
      n = 16 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273404.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a273404_R1
