import OMAStatements.S_oeis_a214294
import Mathlib

/-!
Reduction of oeis-a214294: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a214294_R1

open OMA.S_oeis_a214294

def H1 : Prop := ∀ n : ℕ, 17 ≤ n → Even n → a n = (n ^ 2 - 12) / 5

def H2 : Prop := ∀ n : ℕ, 17 ≤ n → Odd n → a n = (n ^ 2 - 12) / 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214294.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a214294_R1
