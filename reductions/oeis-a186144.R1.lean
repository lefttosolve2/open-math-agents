import OMAStatements.S_oeis_a186144
import Mathlib

/-!
Reduction of oeis-a186144: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a186144_R1

open OMA.S_oeis_a186144

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → a n = if Even n then 1 else 2

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → a n = if Even n then 1 else 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186144.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a186144_R1
