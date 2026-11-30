import OMAStatements.S_oeis_a238577
import Mathlib

/-!
Reduction of oeis-a238577: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a238577_R1

open OMA.S_oeis_a238577

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → 0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20)

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → 0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238577.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a238577_R1
