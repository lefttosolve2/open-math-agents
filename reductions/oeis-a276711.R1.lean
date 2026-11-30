import OMAStatements.S_oeis_a276711
import Mathlib

/-!
Reduction of oeis-a276711: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a276711_R1

open OMA.S_oeis_a276711

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≠ 11 ^ 6 → Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 1 < n → n ≠ 11 ^ 6 → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276711.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a276711_R1
