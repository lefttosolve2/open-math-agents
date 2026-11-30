import OMAStatements.S_oeis_a329931
import Mathlib

/-!
Reduction of oeis-a329931: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a329931_R1

open OMA.S_oeis_a329931

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → a n < P n

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n → a n < P n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329931.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a329931_R1
