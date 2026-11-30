import OMAStatements.S_oeis_a201828
import Mathlib

/-!
Reduction of oeis-a201828: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a201828_R1

open OMA.S_oeis_a201828

def H1 : Prop := ∀ n : ℕ, 13 ≤ n → Even n → (a n).Prime ∧ (a n + 4).Prime

def H2 : Prop := ∀ n : ℕ, 13 ≤ n → Odd n → (a n).Prime ∧ (a n + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201828.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a201828_R1
