import OMAStatements.S_oeis_a273134
import Mathlib

/-!
Reduction of oeis-a273134: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a273134_R1

open OMA.S_oeis_a273134

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 11, 15, 21, 23, 35, 39, 71, 95} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 2, 5, 6, 10, 14, 29, 30, 46, 62, 94, 110, 142, 190, 238, 334, 446} : Finset ℕ) ∧ n = 4 ^ k * m)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 11, 15, 21, 23, 35, 39, 71, 95} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 2, 5, 6, 10, 14, 29, 30, 46, 62, 94, 110, 142, 190, 238, 334, 446} : Finset ℕ) ∧ n = 4 ^ k * m)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273134.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a273134_R1
