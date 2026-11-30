import OMAStatements.S_oeis_a274721
import Mathlib

/-!
Reduction of oeis-a274721: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a274721_R1

open OMA.S_oeis_a274721

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274721.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a274721_R1
