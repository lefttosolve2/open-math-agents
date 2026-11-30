import OMAStatements.S_oeis_a337366
import Mathlib

/-!
Reduction of oeis-a337366: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a337366_R1

open OMA.S_oeis_a337366

def H1 : Prop := ∀ n : ℕ, n ≠ 1 → Even n → ∃ x y z : ℕ, cp n = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop := ∀ n : ℕ, n ≠ 1 → Odd n → ∃ x y z : ℕ, cp n = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337366.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a337366_R1
