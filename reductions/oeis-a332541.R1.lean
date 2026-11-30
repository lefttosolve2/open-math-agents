import OMAStatements.S_oeis_a332541
import Mathlib

/-!
Reduction of oeis-a332541: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a332541_R1

open OMA.S_oeis_a332541

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → IsZumkeller (a n)

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → IsZumkeller (a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332541.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a332541_R1
