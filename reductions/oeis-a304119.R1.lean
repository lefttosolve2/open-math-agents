import OMAStatements.S_oeis_a304119
import Mathlib

/-!
Reduction of oeis-a304119: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a304119_R1

open OMA.S_oeis_a304119

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (1840049047529878113 / 2305843009213693952 : ℚ) ≤ ratio n ∧ ratio n ≤ 1

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (1840049047529878113 / 2305843009213693952 : ℚ) ≤ ratio n ∧ ratio n ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304119.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a304119_R1
