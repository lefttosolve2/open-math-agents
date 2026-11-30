import OMAStatements.S_oeis_a266004
import Mathlib

/-!
Reduction of oeis-a266004: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a266004_R1

open OMA.S_oeis_a266004

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ x y z : ℕ, y ^ 3 = x ^ 4 + z ^ 2 + n

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ x y z : ℕ, y ^ 3 = x ^ 4 + z ^ 2 + n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266004.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a266004_R1
