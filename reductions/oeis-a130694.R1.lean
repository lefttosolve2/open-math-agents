import OMAStatements.S_oeis_a130694
import Mathlib

/-!
Reduction of oeis-a130694: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a130694_R1

open OMA.S_oeis_a130694

def H1 : Prop := ∀ n : ℕ, 78 ≤ n → Even n → a n = n + 91

def H2 : Prop := ∀ n : ℕ, 78 ≤ n → Odd n → a n = n + 91

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130694.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a130694_R1
