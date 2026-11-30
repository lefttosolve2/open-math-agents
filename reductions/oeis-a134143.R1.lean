import OMAStatements.S_oeis_a134143
import Mathlib

/-!
Reduction of oeis-a134143: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a134143_R1

open OMA.S_oeis_a134143

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Even n → 0 < countRepresentations n

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → 0 < countRepresentations n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134143.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a134143_R1
