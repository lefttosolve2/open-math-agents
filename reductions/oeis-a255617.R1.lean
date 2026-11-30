import OMAStatements.S_oeis_a255617
import Mathlib

/-!
Reduction of oeis-a255617: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a255617_R1

open OMA.S_oeis_a255617

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → Even n → 0 < a n → prime n < a n

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → Odd n → 0 < a n → prime n < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255617.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a255617_R1
