import OMAStatements.S_oeis_a393024
import Mathlib

/-!
Reduction of oeis-a393024: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a393024_R1

open OMA.S_oeis_a393024

def H1 : Prop := ∀ n : ℕ, 1190 < n → Even n → IsTerm n

def H2 : Prop := ∀ n : ℕ, 1190 < n → Odd n → IsTerm n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393024.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a393024_R1
