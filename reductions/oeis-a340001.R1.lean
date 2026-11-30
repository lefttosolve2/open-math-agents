import OMAStatements.S_oeis_a340001
import Mathlib

/-!
Reduction of oeis-a340001: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a340001_R1

open OMA.S_oeis_a340001

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → 43 ≤ prime n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → 43 ≤ prime n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340001.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a340001_R1
