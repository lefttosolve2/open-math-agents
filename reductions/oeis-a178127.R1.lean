import OMAStatements.S_oeis_a178127
import Mathlib

/-!
Reduction of oeis-a178127: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a178127_R1

open OMA.S_oeis_a178127

def H1 : Prop := ∀ n : ℕ, 570 < n → Even n → twins n < 4 * ramTwins n

def H2 : Prop := ∀ n : ℕ, 570 < n → Odd n → twins n < 4 * ramTwins n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178127.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a178127_R1
