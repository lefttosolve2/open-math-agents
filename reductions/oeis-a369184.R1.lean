import OMAStatements.S_oeis_a369184
import Mathlib

/-!
Reduction of oeis-a369184: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a369184_R1

open OMA.S_oeis_a369184

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369184.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a369184_R1
