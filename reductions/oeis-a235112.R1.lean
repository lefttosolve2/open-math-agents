import OMAStatements.S_oeis_a235112
import Mathlib

/-!
Reduction of oeis-a235112: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a235112_R1

open OMA.S_oeis_a235112

def H1 : Prop := ∀ n : ℕ, 7 ≤ n → Even n → a n = A235120 (n - 6)

def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n → a n = A235120 (n - 6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235112.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a235112_R1
