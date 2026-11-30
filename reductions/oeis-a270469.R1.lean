import OMAStatements.S_oeis_a270469
import Mathlib

/-!
Reduction of oeis-a270469: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a270469_R1

open OMA.S_oeis_a270469

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → 0 < a n ∧ (a n = 1 → n ∈ ({1, 2, 3, 4, 5, 6, 10, 12, 20, 27, 56, 101} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({1, 2, 3, 4, 5, 6, 10, 12, 20, 27, 56, 101} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270469.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a270469_R1
