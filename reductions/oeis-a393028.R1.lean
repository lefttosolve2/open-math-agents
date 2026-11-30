import OMAStatements.S_oeis_a393028
import Mathlib

/-!
Reduction of oeis-a393028: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a393028_R1

open OMA.S_oeis_a393028

def H1 : Prop := ∀ n : ℕ, 1543 < n → Even n → InSeq n

def H2 : Prop := ∀ n : ℕ, 1543 < n → Odd n → InSeq n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393028.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a393028_R1
