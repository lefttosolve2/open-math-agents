import OMAStatements.S_oeis_a272817
import Mathlib

/-!
Reduction of oeis-a272817: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a272817_R1

open OMA.S_oeis_a272817

def H1 : Prop := ∀ n : ℕ, 7 < n → Even n → a n = 1 ∨ (a n).Prime

def H2 : Prop := ∀ n : ℕ, 7 < n → Odd n → a n = 1 ∨ (a n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272817.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a272817_R1
